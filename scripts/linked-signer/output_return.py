"""Check the cached-success Vec descriptor from the last layer through return."""
import angr
import claripy as c

from cell_drop import prove,walk
from image import require
from output_randomizer import argument_locations,track_word


def result_pair_slot(code,cleanup):
    load = code[cleanup-12]
    mem = load.operands[-1].mem
    require(load.mnemonic=='ldr' and load.reg_name(mem.base)=='sp' and not mem.index and not load.writeback,
            'unexpected signature pair spill')
    return mem.disp


def check_return(project,code,edges,predecessors,start,frame,fp_offset,diverging,cleanup,header,slot):
    save = cleanup-16
    def reg(i,j):
        return i.reg_name(i.operands[j].reg)
    gate = next(pc for pc in sorted(code) if pc>cleanup and code[pc].mnemonic=='cmn'
                and code[pc].op_str.endswith(', #1'))
    cap_reg = reg(code[gate],0)
    pair_store = code[cleanup-4]
    mem = pair_store.operands[-1].mem
    require(pair_store.mnemonic=='str' and reg(pair_store,0).startswith('q') and
            pair_store.reg_name(mem.base)=='sp' and not mem.index and not pair_store.writeback,
            'unexpected signature pair snapshot')
    pair_slot = mem.disp
    for pc in range(save+4,cleanup,4):
        require(set(predecessors[pc])=={pc-4},'unchecked entry into cached signature snapshot')
    sp = 0x70000000
    def state(pc):
        s = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        s.regs.sp,s.regs.x29 = sp,sp+fp_offset
        return s
    cap,ptr,n = [c.BVS(name,64) for name in ('returned_capacity','returned_pointer','returned_length')]
    s = state(save)
    for j,word in enumerate((cap,ptr,n)):
        s.memory.store(sp+header+8*j,word,endness='Iend_LE')
    s.memory.store(sp+slot,c.BVV(sp+header+8,64),endness='Iend_LE')
    def saved(t):
        prove(t,c.And(getattr(t.regs,cap_reg)==cap,
                      t.memory.load(sp+pair_slot,16,endness='Iend_LE')==c.Concat(n,ptr)),
              'returned descriptor snapshot differs from committed signature')
    walk(project,s,{cleanup:saved},6)
    for source in (cap_reg,pair_slot,pair_slot+8):
        preserved = track_word(code,edges,predecessors,cleanup,source,fp_offset,{gate},diverging,8)
        require(source in preserved[gate],'cleanup clobbers returned signature descriptor')
    # Identify the output base at the first success-path store.
    store = next(code[p] for p in range(gate,gate+40,4) if code[p].mnemonic=='str')
    out = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,{gate},diverging,'x8')
    s = state(gate)
    result = c.BVS('incoming_result_storage',64)
    for location in out[gate]:
        if isinstance(location,int):
            s.memory.store(sp+location,result,endness='Iend_LE')
        else:
            setattr(s.regs,location,result)
    setattr(s.regs,cap_reg,cap)
    s.solver.add(c.ULE(n,cap),c.ULE(cap,(1<<63)-1))
    s.memory.store(sp+pair_slot,c.Concat(n,ptr),endness='Iend_LE')
    s.globals['returned'] = frozenset()
    def write(t):
        addr,width,val = t.inspect.mem_write_address,t.inspect.mem_write_length,t.inspect.mem_write_expr
        off = c.simplify(addr-result)
        require(off.concrete and (off.concrete_value,width) in ((0,8),(8,16)),
                'cached signature return escaped caller result storage')
        k = off.concrete_value
        require(k not in t.globals['returned'],'duplicate cached signature return field')
        prove(t,val==(cap if k==0 else c.Concat(n,ptr)),'returned signature fields differ from committed vector')
        t.globals['returned'] |= {k}
        t.inspect.mem_write_address = c.BVV(0x60000000+k,64)
    s.inspect.b('mem_write',when=angr.BP_BEFORE,action=write)
    jump = next(code[p] for p in range(store.address,store.address+28,4) if code[p].mnemonic=='b')
    def committed(t):
        require(t.globals['returned']=={0,8},'cached signature return omitted a field')
    walk(project,s,{jump.operands[-1].imm:committed},16)
    pc = jump.operands[-1].imm
    while code[pc].mnemonic!='ret':
        require(code[pc].mnemonic in ('add','ldp','ldr','mov'),'unchecked effect after cached signature return')
        pc += 4
    require(not code[pc].op_str,'unexpected cached signer return register')
