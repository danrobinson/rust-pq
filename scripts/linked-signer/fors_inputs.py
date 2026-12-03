"""Follow the borrowed digest, seed and parameter row to the cached FORS recovery."""
import claripy as c
from cell_drop import prove,walk
from image import require
from output_randomizer import argument_locations,track_word
from cache_seed import check_seed_use
import angr


def verify(project,code,edges,preds,start,frame,fp,diverging,rec,seed_origin):
    address_slot = verify_address(project,code,edges,preds,start,fp,diverging,rec)
    call = rec.call
    decode = next(iter(rec.decode)) if rec.shake else call
    require(not rec.shake or len(rec.decode)==1,'missing unique FORS digit decoder')
    def borrow(arg,pc,target):
        known = argument_locations(project,code,edges,preds,start,frame,fp,{pc},diverging,arg)
        require(target in known[pc],f'FORS call lost incoming {arg} at {pc:x}')
    borrow('x0',call,'x0')
    borrow('x4',decode,'x0' if rec.shake else 'x3')
    if rec.shake:
        borrow('x2',call,'x5')
    else:
        check_seed_use(code,edges,preds,start,fp,diverging,rec.width,seed_origin,call)
        ins, = [i for pc,i in code.items() if call-36<=pc<call and i.op_str.startswith('x5, sp, #')
                and i.mnemonic=='add']
        require(ins.operands[2].imm==seed_origin[1],'FORS seed pointer differs from initialized SHA-2 context')
        for pc in range(ins.address+4,call,4):
            require(set(preds[pc])=={pc-4} and 'x5' not in [code[pc].reg_name(r) for r in code[pc].regs_access()[1]],
                    'unverified change of SHA-2 FORS context')
        require(set(preds[call])=={call-4},'unchecked SHA-2 FORS seed use')
    row, = [i for pc,i in code.items() if start<=pc<start+100 and i.mnemonic=='ldp'
            and i.op_str.endswith('[x0, #0x1c]')]
    md = next(code[pc] for pc in range(row.address+4,row.address+44,4) if code[pc].mnemonic=='lsr')
    borrow('x0',row.address,'x0')
    height,count,length = ['x'+i.reg_name(i.operands[j].reg)[1:] for i,j in ((row,0),(row,1),(md,0))]
    for ins,source,target,sz in ([(row,height,'x2',4),(row,count,'x3',4)] if rec.shake else [])+[
            (md,length,'x1' if rec.shake else 'x4',8)]:
        live = track_word(code,edges,preds,ins.address+4,source,fp,{decode},diverging,sz,zero_extended=sz==4)
        require(target in live[decode],'FORS recovery lost digest length or geometry')
    s = project.factory.blank_state(addr=row.address,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    p = 0x60000000
    s.regs.x0 = p
    for h,k in {16:((6,33),(12,14)),24:((8,33),(14,17)),32:((9,35),(14,22))}[rec.width]:
        t = s.copy()
        for j,v in enumerate((h,k)):
            t.memory.store(p+28+4*j,c.BVV(v,32),endness='Iend_LE')
        def result(st):
            prove(st,c.And(getattr(st.regs,height)==h,getattr(st.regs,count)==k,getattr(st.regs,length)==(h*k+7)//8),
                  'incorrect FORS geometry or message digest extent')
        walk(project,t,{md.address+4:result},12)

    return address_slot


def verify_address(project,code,edges,preds,start,fp,diverging,rec):
    from output_reserve import volatile_return
    # Instruction cuts for the three copies in each measured signer. The
    # executor checks all data transfers, including computed stack addresses.
    cuts = {(False,16):(0x198,68,118,121,0x170,676),
            (False,24):(0x198,68,71,77,0x170,622),
            (False,32):(0x198,65,68,71,0x170,616),
            (True,16):(0x138,67,67,72,0x110,593),
            (True,24):(0x120,66,66,68,0x100,585),
            (True,32):(0x130,67,67,69,0x110,594)}
    original,end,copy,after,saved,last = cuts[rec.shake,rec.width]
    end,copy,after,last = [start+4*k for k in (end,copy,after,last)]
    leaf = next(code[p] for p in range(start,end,4) if code[p].mnemonic=='bic')
    tree, = [code[p] for p in range(start,leaf.address,4) if code[p].mnemonic=='lsr' and code[p].op_str.startswith('x')]
    entry = leaf.address+4
    sp = 0x70000000
    treeval,leafval = c.BVS('decoded_fors_tree',64),c.BVS('decoded_fors_leaf',32)
    adrs = c.Concat(c.BVV(0,64),leafval,c.BVV(3,32),c.BVV(0,32),treeval)
    def blank(pc):
        st = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        st.regs.sp,st.regs.x29 = sp,sp+fp
        def guard(s,ev):
            ptr = getattr(s.inspect,ev+'_address')
            size = getattr(s.inspect,ev+'_length')
            require(ptr.concrete and sp<=ptr.concrete_value and ptr.concrete_value+size<=sp+fp+16,
                    'FORS address copy left the signer frame')
        for ev in ('mem_read','mem_write'):
            st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda s,e=ev:guard(s,e))
        return st
    def linear(st,stop):
        for pc in range(st.addr,stop,4):
            require(st.addr==pc,'FORS address copy changed control flow')
            if pc in rec.decode:
                out = st.regs.x8
                require(out.concrete and sp<=out.concrete_value<=sp+fp+16-24,'FORS decoder result outside frame')
                st.memory.store(out,c.BVS('digit_result',192),inspect=False)
                volatile_return(st,pc+4)
            else:
                require(code[pc].mnemonic!='bl','unverified call during FORS address copy')
                children = project.factory.successors(st,num_inst=1)
                require(len(children.flat_successors)==1 and not children.unconstrained_successors,'ambiguous FORS copy')
                st, = children.flat_successors
            require(st.addr==pc+4 and set(preds[pc+4])=={pc},'unchecked entry during FORS address copy')
        return st
    def preserves(from_pc,slot,to_pc):
        if from_pc==to_pc:
            return
        # Verify every normal path reaches the producer before the consumer.
        todo,seen = [start],{from_pc}
        while todo:
            pc = todo.pop()
            if pc in seen:
                continue
            seen.add(pc)
            require(pc!=to_pc,'FORS address use bypasses its initialization')
            if code[pc].mnemonic!='bl' or code[pc].operands[0].imm not in diverging:
                todo.extend(edges[pc])
        live = track_word(code,edges,preds,from_pc,slot,fp,{to_pc},diverging,28)
        require(slot in live[to_pc],'FORS address overwritten before copy')
    s = blank(entry)
    for loc in track_word(code,edges,preds,tree.address+4,tree.reg_name(tree.operands[0].reg),
                          fp,{entry},diverging,8)[entry]:
        if isinstance(loc,int):
            s.memory.store(sp+loc,treeval,endness='Iend_LE',inspect=False)
        else:
            setattr(s.regs,loc,treeval)
    setattr(s.regs,leaf.reg_name(leaf.operands[0].reg),leafval)
    s = linear(s,end)
    prove(s,s.memory.load(sp+original,28,endness='Iend_LE',inspect=False)==adrs,'incorrect initial FORS address')
    for lo,slot,hi,dest,limit in ((end,original,copy,saved,after),(after,saved,last,None,rec.call)):
        preserves(lo,slot,hi)
        s = blank(hi)
        s.memory.store(sp+slot,adrs,endness='Iend_LE',inspect=False)
        s = linear(s,limit)
        ptr = sp+dest if dest is not None else s.regs.x6
        if dest is None:
            require(ptr.concrete and sp<=ptr.concrete_value<=sp+fp-12,'invalid FORS recovery address pointer')
        prove(s,s.memory.load(ptr,28,endness='Iend_LE',inspect=False)==adrs,'incorrect FORS recovery address copy')

    return saved


def check_decoder(env,height,count):
    """Replay the shared base_2b callee on the complete FORS digest domain."""
    from wots_chains import KEY,STACK,RESULT,RETURN,blob,integer,load,wrbytes,put,return_call,agrees
    base,end = env.fun(b'6slhdsa4util7base_2b',b'6slhdsa')
    grow, = [a for name,a in env.image.symbols if b'6RawVecmE8grow_one' in name and name.endswith(b'6slhdsa')]
    size = (height*count+7)//8
    s = env.blank(base)
    s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x3,s.regs.x8 = KEY,size,height,count,RESULT
    digest = blob('fors_digest',size)
    wrbytes(s,KEY,digest)
    ptr,cap = 4,0
    regs = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    vec = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    def guard(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+24),(ptr,ptr+4*cap)]
        if ev=='mem_read':
            ranges.append((KEY,KEY+size))
        require(any(a<=p and p+k<=b for a,b in ranges),'FORS digit memory extent')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    for _ in range(1000):
        if s.addr==RETURN:
            break
        if s.addr==grow:
            desc = integer(s,s.regs.x0)
            require(integer(s,s.regs.sp)<=desc<=STACK-24,'invalid FORS digits descriptor')
            for j,v in enumerate((cap,ptr,cap)):
                agrees(s,load(s,desc+8*j,8).reversed,v,'FORS digit growth descriptor')
            old = load(s,ptr,4*cap) if cap else None
            cap = max(4,cap*2)
            ptr = 0x400000+cap*1024
            if old is not None:
                wrbytes(s,ptr,old)
            put(s,desc,cap,8)
            put(s,desc+8,ptr,8)
            return_call(s)
        else:
            require(base<=s.addr<end,'unexpected FORS digit call')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved FORS digit control')
            s, = nx.flat_successors
    require(s.addr==RETURN and not s.solver.constraints,'incomplete FORS digit conversion')
    for j,v in enumerate((cap,ptr,count)):
        agrees(s,load(s,RESULT+8*j,8).reversed,v,'FORS digit result descriptor')
    for i in range(count):
        hi = digest.size()-1-i*height
        expected = digest[hi:hi+1-height].zero_extend(32-height)
        agrees(s,load(s,ptr+4*i,4).reversed,expected,'FORS big-endian indices')
    agrees(s,s.regs.sp,STACK,'FORS base_2b stack')
    for j,v in enumerate(regs,18):
        agrees(s,getattr(s.regs,f'x{j}'),v,'FORS digit preserved register')
    for j,v in enumerate(vec,8):
        agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'FORS digit preserved SIMD')
