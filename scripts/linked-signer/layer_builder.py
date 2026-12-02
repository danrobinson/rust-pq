"""Check initialization and a symbolic iteration of the cached signer's layer-table producer."""
import angr
import claripy as c

from cell_drop import prove,walk
from image import require
from layer_digest import check_digest
from output_randomizer import argument_locations,track_word


def check_builder(project,code,edges,predecessors,start,frame,fp_offset,diverging,consumer,slot,malloc,names,height_facts,width):
    def at_slot(ins,where):
        mem = ins.operands[-1].mem
        return ins.reg_name(mem.base)=='sp' and mem.disp==where and not mem.index and not ins.writeback
    def reg(ins,i):
        return ins.reg_name(ins.operands[i].reg)
    commit, = [p for p in range(start,consumer,4) if code[p].mnemonic=='str' and at_slot(code[p],slot)
               and reg(code[p],0)!='xzr']
    push = max(p for p in range(commit-64,commit,4) if code[p].mnemonic=='ldr' and at_slot(code[p],slot-8))
    loop, = [code[p] for p in range(commit+4,commit+60,4) if code[p].mnemonic=='b.ne'
             and code[p].operands[0].imm==push]
    cap = loop.address-8
    exit_branch = code[cap-4]
    require(exit_branch.mnemonic=='b.eq','unexpected layer-builder exit')
    finished = exit_branch.operands[0].imm
    cmp = code[cap-8]
    idxreg = reg(code[commit],0)
    depthreg, = [reg(cmp,i) for i in (0,1) if reg(cmp,i)!=idxreg]
    depth_load = code[cmp.address-4]
    shift, = [code[p] for p in range(commit,cmp.address,4) if code[p].mnemonic=='lsr']
    bic, = [code[p] for p in range(push,commit,4) if code[p].mnemonic=='bic']
    offsetreg = reg(code[push+4],2)
    tree_reg,leaf_reg = reg(shift,0),reg(bic,0)
    require(reg(shift,1)==tree_reg and 'x'+reg(bic,1)[1:]==tree_reg,'layer builder split its tree source')
    sp = 0x70000000
    def state(pc):
        s = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        s.regs.sp = sp
        return s
    base,depth,index,tree,shift_count = [c.BVS(n,64) for n in ('layer_base','depth','index','tree','height')]
    leaf = c.BVS('leaf',32)
    st = state(cap)
    st.solver.add(c.ULT(index,depth),c.ULE(depth,22),c.ULE(shift_count,9),base!=0)
    for j,val in enumerate((depth,base,index)):
        st.memory.store(sp+slot-16+j*8,val,endness='Iend_LE')
    persistent = []
    def input_value(s,operand,producer,value):
        if producer.mnemonic=='ldr' and reg(producer,0)==operand:
            require(at_slot(producer,producer.operands[-1].mem.disp),'expected direct layer parameter spill')
            address = sp+producer.operands[-1].mem.disp
            s.memory.store(address,value,endness='Iend_LE')
            persistent.append(lambda t:t.memory.load(address,8,endness='Iend_LE')==value)
            return address-sp
        else:
            setattr(s.regs,operand,value)
            persistent.append(lambda t:getattr(t.regs,operand)==value)
            return operand
    depth_home = input_value(st,depthreg,depth_load,depth)
    mask_reg = 'x'+reg(bic,2)[1:]
    mask_load = code[bic.address-4]
    mask_home = input_value(st,mask_reg,mask_load,c.BVV(-1,64)<<shift_count)
    source = reg(shift,2)
    maybe_mask = code[shift.address-4]
    if maybe_mask.mnemonic=='and' and reg(maybe_mask,0)==source:
        source = reg(maybe_mask,1)
    setattr(st.regs,source,shift_count)
    setattr(st.regs,idxreg,index)
    setattr(st.regs,offsetreg,32+40*index)
    setattr(st.regs,tree_reg,tree)
    setattr(st.regs,leaf_reg,leaf)
    st.globals['fields'] = frozenset()
    expected = {0:(8,tree),8:(4,index[31:0]),12:(8,c.BVV(0,64)),20:(8,c.BVV(0,64)),32:(4,leaf)}
    def write(s):
        addr,size,value = s.inspect.mem_write_address,s.inspect.mem_write_length,s.inspect.mem_write_expr
        if s.addr==commit:
            prove(s,c.And(addr==sp+slot,value==index+1),'incorrect layer vector length commit')
            require(size==8 and s.globals['fields']==frozenset(expected),'layer committed before all fields')
            return
        delta = c.simplify(addr-(base+index*40))
        require(delta.concrete and delta.concrete_value in expected,'write outside the current layer fields')
        off = delta.concrete_value
        n,answer = expected[off]
        require(n==size and off not in s.globals['fields'],'incorrect layer field width or duplicate')
        prove(s,value==answer,'incorrect layer record value')
        s.globals['fields'] |= {off}
        s.inspect.mem_write_address = c.BVV(0x71000000+off,64)
    st.inspect.b('mem_write',when=angr.BP_BEFORE,action=write)
    def advanced(s,last):
        fields = [s.memory.load(sp+slot-16+j*8,8,endness='Iend_LE') for j in range(3)]
        prove(s,c.And(fields[0]==depth,fields[1]==base,fields[2]==index+1,
                      getattr(s.regs,idxreg)==index+1,getattr(s.regs,offsetreg)==32+40*(index+1),
                      getattr(s.regs,tree_reg)==c.LShR(tree,shift_count),
                      getattr(s.regs,leaf_reg)==(tree & ~(c.BVV(-1,64)<<shift_count))[31:0],
                      getattr(s.regs,source)==shift_count,*[ok(s) for ok in persistent],(index+1==depth)==last),'layer builder lost its cursor, tree, leaf or depth')
    walk(project,st,{cap:lambda s:advanced(s,False),finished:lambda s:advanced(s,True)},32)
    # Successful allocation installs d slots and starts the row count at zero.
    alloc = max(p for p in range(push-100,push,4) if code[p].mnemonic=='bl')
    depReg = reg(code[alloc-24],0)
    require(code[alloc-24].mnemonic=='cbz' and depReg.startswith('w'),'invalid layer depth bypass')
    begin = alloc-24
    allocating = state(begin)
    allocating.solver.add(c.ULE(depth,22))
    setattr(allocating.regs,'x'+depReg[1:],depth)
    require(names[code[alloc].operands[0].imm].endswith(b'___rust_alloc'),'layer allocation callee changed')
    def request(t):
        prove(t,c.And(depth!=0,t.regs.x0==40*depth,t.regs.x1==8,
                      getattr(t.regs,'x'+depReg[1:])==depth),'layer allocation size, alignment or depth changed')
        walk(project,t.copy(),{malloc:lambda u:prove(u,c.And(u.regs.x0==40*depth,u.regs.x30==alloc+4),
                                                     'layer allocation did not reach malloc')},16)
    def empty(t):
        hdr = [t.memory.load(sp+slot-16+j*8,8,endness='Iend_LE') for j in range(3)]
        prove(t,c.And(depth==0,hdr[0]==0,hdr[1]==8,hdr[2]==0),'invalid empty layer vector')
    walk(project,allocating,{alloc:request,finished:empty},20)
    init = state(alloc+4)
    init.regs.x0 = base
    init.solver.add(base!=0,c.UGT(depth,0),c.ULE(depth,22))
    setattr(init.regs,'x'+depReg[1:],depth)
    def initialized(s):
        hdr = [s.memory.load(sp+slot-16+j*8,8,endness='Iend_LE') for j in range(3)]
        prove(s,c.And(hdr[0]==depth,hdr[1]==base,hdr[2]==0,getattr(s.regs,idxreg)==0,
                      getattr(s.regs,offsetreg)==32),'incorrect initial layer vector')
    walk(project,init,{cap:initialized},16)
    for pc in range(push+4,cap,4):
        require(set(predecessors[pc])=={pc-4},'unchecked entry into layer construction')
    # Identify the logical parameter field that supplies both the reservation
    # and the end comparison. The compiler reads Params.d as a zero-extended U32.
    field, = [code[p] for p in range(start,begin,4) if code[p].mnemonic=='ldr'
              and code[p].op_str.startswith('w') and code[p].op_str.endswith(', #0x14]')]
    ptr = field.reg_name(field.operands[1].mem.base)
    actual = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,{field.address},diverging,'x0')
    require(ptr in actual[field.address],'layer builder lost the Params pointer')
    depth_places = track_word(code,edges,predecessors,field.address+4,'x'+reg(field,0)[1:],
                              fp_offset,{begin,cap},diverging,8,zero_extended=True)
    require('x'+depReg[1:] in depth_places[begin] and depth_home in depth_places[cap],
            'layer allocation or termination count differs from Params.d')
    known = height_facts[cap]
    heights = tuple(range(1,10))
    require(known.get(source)==heights,'layer tree shift differs from Params.hp')
    if isinstance(mask_home,int):
        octets = [known.get(mask_home+k) for k in range(8)]
        require(all(val is not None for val in octets),'lost layer mask spill')
        mask = tuple(sum(v[h]<<(8*k) for k,v in enumerate(octets)) for h in range(9))
    else:
        mask = known.get(mask_home)
    require(mask==tuple(((-1)<<h) & ((1<<64)-1) for h in heights),'layer leaf mask differs from Params.hp')
    for off in (slot-8,slot):
        carried = track_word(code,edges,predecessors,finished,off,fp_offset,{consumer},diverging,8)
        require(off in carried[consumer],'layer table pointer or length changed before readback')
    check_digest(project,code,edges,predecessors,start,fp_offset,diverging,width,cap,push,tree_reg,leaf_reg)
