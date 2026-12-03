"""Replay the signer's initial digest slice and follow both indices to row zero."""
import angr
import claripy as c
from cell_drop import prove,walk
from image import require
from output_randomizer import track_word


def check_digest(project,code,edges,predecessors,start,fp_offset,diverging,width,cap,push,tree_reg,leaf_reg):
    # FIPS 205 Table 2 in (h, d, hp, a, k) order, for both hash families.
    geometries = {
        16: ((63,7,9,12,14),(66,22,3,6,33)),
        24: ((63,7,9,14,17),(66,22,3,8,33)),
        32: ((64,8,8,14,22),(68,17,4,9,35)),
    }
    leaf = next(code[p] for p in range(start,cap,4) if code[p].mnemonic=='bic')
    tree, = [code[p] for p in range(start,leaf.address,4) if code[p].mnemonic=='lsr'
             and code[p].op_str.startswith('x')]
    def output(ins):
        return ins.reg_name(ins.operands[0].reg)
    for ins,target,size in ((tree,tree_reg,8),(leaf,leaf_reg,4)):
        places = track_word(code,edges,predecessors,ins.address+4,'x'+output(ins)[1:],
                            fp_offset,{cap},diverging,size,cut=push)
        require('x'+target[1:] in places[cap],'digest index lost before initial layer')
    for h,d,hp,a,k in geometries[width]:
        md = (k*a+7)//8
        tb,lb = (h-hp+7)//8,(hp+7)//8
        m = md+tb+lb
        st = project.factory.blank_state(addr=start,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        stack,params,digest = [c.BVS(name,64) for name in ('caller_stack','params','digest')]
        st.regs.sp,st.regs.x0,st.regs.x4 = stack,params,digest
        length = c.BVS('digest_length',64)
        st.regs.x5 = length
        st.solver.add(c.UGE(length,m))
        for off,val in enumerate((h,d,hp,a,k)):
            st.memory.store(0x60000010+4*off,c.BVV(val,32),endness='Iend_LE')
        data = c.BVS('digest_bytes',m*8)
        st.memory.store(0x61000000,data,endness='Iend_BE')
        # The input slices and the private stack frame are disjoint and live.
        # Translate offsets only after checking the symbolic address and range.
        bounds = [(stack,0x70000000,-4096,32),(params,0x60000000,16,36),(digest,0x61000000,0,m)]
        def relocate(s,event):
            addr = getattr(s.inspect,event+'_address')
            size = getattr(s.inspect,event+'_length')
            size = size if isinstance(size,int) else size.concrete_value
            for base,scratch,lo,hi in (bounds[:1] if event=='mem_write' else bounds):
                diff = c.simplify(addr-base)
                if diff.concrete:
                    off = diff.concrete_value
                    if off>=1<<63:
                        off -= 1<<64
                    require(lo<=off and off+size<=hi,'out-of-range access in linked digest decoder')
                    setattr(s.inspect,event+'_address',c.BVV(scratch+off,64))
                    return
            raise ValueError('unresolved access in linked digest decoder')
        for event in ('mem_read','mem_write'):
            st.inspect.b(event,when=angr.BP_BEFORE,action=lambda s,e=event:relocate(s,e))
        def expected(offset,count,bits,out):
            raw = data.get_bytes(offset,count)
            return c.ZeroExt(out-bits,raw[bits-1:0])
        def decoded_tree(s):
            prove(s,getattr(s.regs,output(tree))==expected(md,tb,h-hp,64),'incorrect decoded layer tree')
            def decoded_leaf(t):
                prove(t,getattr(t.regs,output(leaf))==expected(md+tb,lb,hp,32),'incorrect decoded layer leaf')
            walk(project,s,{leaf.address+4:decoded_leaf},80)
        walk(project,st,{tree.address+4:decoded_tree},140)
