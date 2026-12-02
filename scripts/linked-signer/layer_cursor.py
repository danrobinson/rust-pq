"""Check the strided layer-table cursor across the body of the linked hypertree loop."""
import angr
import claripy as c

from capstone.arm64_const import ARM64_OP_IMM
from cell_drop import prove, walk
from image import require
from output_randomizer import track_word


def check_cursor(project,code,edges,predecessors,fp_offset,diverging,header,record):
    exit_pc = code[header-4].operands[0].imm
    test, = [code[p] for p in range(header-320,header,4) if code[p].mnemonic=='cbz'
             and code[p].operands[-1].imm==exit_pc]
    tested = test.reg_name(test.operands[0].reg)
    first = max(p for p in range(test.address-16,test.address,4) if code[p].mnemonic=='ldr'
                and code[p].op_str.startswith(tested+', '))
    init, = [p for p in predecessors[header] if p!=header-4]
    require(init<header and code[init].mnemonic=='b','unexpected layer initialization')
    advances = [code[p] for p in range(init+4,header,4) if code[p].mnemonic=='add'
                and code[p].op_str.startswith(record+', ') and code[p].operands[-1].type==ARM64_OP_IMM]
    require(len(advances)==1,'unexpected layer cursor increment')
    advance = advances[0]
    source = advance.reg_name(advance.operands[1].reg)
    compare, = [code[p] for p in range(advance.address+4,header,4) if code[p].mnemonic=='cmp']
    bound = compare.reg_name(compare.operands[1].reg)
    # Identify the exact spill from which the back edge obtains its end pointer.
    endloads = [code[p] for p in range(advance.address+4,compare.address,4)
                if code[p].mnemonic in ('ldr','ldp') and any(code[p].reg_name(op.reg)==bound
                for op in code[p].operands[:-1])]
    endload = endloads[-1]
    def slot(ins):
        mem = ins.operands[-1].mem
        base = ins.reg_name(mem.base)
        require(base in ('sp','fp','x29') and not ins.writeback and not mem.index,
                'invalid layer-vector frame operand')
        return mem.disp+(0 if base=='sp' else fp_offset)
    end_slot = slot(endload)+8*next(j for j,a in enumerate(endload.operands[:-1]) if endload.reg_name(a.reg)==bound)
    size_slot = slot(code[first])
    sp = 0x70000000
    def state(pc):
        s = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        s.regs.sp,s.regs.x29 = sp,sp+fp_offset
        return s
    st = state(first)
    base,count = c.BVS('layers_ptr',64),c.BVS('layers_len',64)
    st.memory.store(sp+size_slot-8,base,endness='Iend_LE')
    st.memory.store(sp+size_slot,count,endness='Iend_LE')
    def ready(s):
        prove(s,c.And(count!=0,getattr(s.regs,record)==base,s.memory.load(sp+end_slot,8,endness='Iend_LE')==base+40*count),
              'layer cursor does not begin at the captured table or has the wrong end pointer')
    walk(project,st,{header:ready,exit_pc:lambda s:prove(s,count==0,'nonempty layer table was skipped')},48)
    for pc in range(first+4,init+4,4):
        require(set(predecessors[pc])=={pc-4},'unchecked entry to layer initialization')
    locations = track_word(code,edges,predecessors,header,record,fp_offset,{advance.address},diverging,8,cut=header)
    require(source in locations[advance.address],'outer loop lost the current layer cursor')
    saved = track_word(code,edges,predecessors,header,end_slot,fp_offset,{advance.address},diverging,8,cut=header)
    require(end_slot in saved[advance.address],'outer loop changed the end of the layer table')
    st = state(advance.address)
    cur,end = c.BVS('current_layer',64),c.BVS('end_layer',64)
    setattr(st.regs,source,cur)
    st.memory.store(sp+end_slot,end,endness='Iend_LE')
    def stepped(s,finished):
        prove(s,c.And(getattr(s.regs,record)==cur+40,(cur+40==end)==finished,
                      s.memory.load(sp+end_slot,8,endness='Iend_LE')==end),
              'layer back edge lost or repeated a record')
    walk(project,st,{header:lambda s:stepped(s,False),exit_pc:lambda s:stepped(s,True)},28)
    for pc in range(advance.address+4,header,4):
        require(set(predecessors[pc])=={pc-4},'unchecked entry into the layer advance')
    return first,advance.address,size_slot
