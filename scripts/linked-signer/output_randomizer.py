"""Track borrowed signing arguments through register copies and frame spills."""
from collections import deque

import angr
import claripy as c
from cell_drop import prove, walk
from capstone.arm64_const import ARM64_OP_MEM, ARM64_OP_REG

from image import require


def argument_locations(project,code,edges,predecessors,start,frame,fp_offset,roots,diverging,argument):
    # Stack locations use offsets from the established local SP. Ordinary
    # calls preserve the borrow and private spills. Indirect writes require
    # their respective object/stack separation contracts.
    entry = frame+4
    st = project.factory.blank_state(addr=start,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    caller_sp = c.BVS('incoming_sp',64)
    scratch = 0x70000000
    st.regs.sp = caller_sp
    value = c.BVS('borrowed_argument',64)
    if isinstance(argument,int):
        st.memory.store(scratch+argument,value,endness='Iend_LE')
        initial = fp_offset+16+argument
    else:
        setattr(st.regs,argument,value)
        initial = argument
    for event in ('mem_read','mem_write'):
        def translate(s,ev=event):
            delta = c.simplify(getattr(s.inspect,ev+'_address')-caller_sp)
            require(delta.concrete,'unexpected indirect access in cached signer prologue')
            setattr(s.inspect,ev+'_address',delta+scratch)
        st.inspect.b(event,when=angr.BP_BEFORE,action=translate)
    def entered(s):
        received = (s.memory.load(scratch+argument,8,endness='Iend_LE',inspect=False)
                    if isinstance(argument,int) else getattr(s.regs,initial))
        prove(s,c.And(received==value,s.regs.sp+fp_offset+16==caller_sp),'signer prologue lost an input argument')
    walk(project,st,{entry:entered},20)
    return track_word(code,edges,predecessors,entry,initial,fp_offset,roots,diverging,8)


def track_word(code,edges,predecessors,entry,initial,fp_offset,roots,diverging,width,cut=None,zero_extended=False,stores=None):
    """Track the low width bytes of an arbitrary GPR or direct frame slot."""
    def full(reg):
        return 'x'+reg[1:] if reg.startswith('w') else reg
    def gpr(reg):
        return reg[0] in ('x','w') and reg not in ('xzr','wzr') and (width==4 or zero_extended or reg.startswith('x'))
    cuts = cut if isinstance(cut,set) else {cut}
    live = set(roots)
    pending = list(roots)
    while pending:
        for pc in predecessors[pending.pop()]:
            if pc not in live:
                live.add(pc)
                pending.append(pc)
    facts = {entry:initial if isinstance(initial,frozenset) else frozenset({initial})}
    pending = deque([entry])
    while pending:
        pc = pending.popleft()
        ins = code[pc]
        if ins.mnemonic=='bl' and ins.operands[0].imm in diverging:
            continue
        old = facts[pc]
        new = set(old)
        def reg(number):
            return ins.reg_name(number)
        for r in (() if ins.mnemonic in ('cmp','cmn','tst') else ins.regs_access()[1]):
            name = reg(r)
            new.discard('x'+name[1:] if name.startswith('w') else name)
        operands = ins.operands
        if ins.mnemonic=='bl':
            new -= {'lr','x30',*(f'x{i}' for i in range(19))}
        elif (ins.mnemonic=='mov' and operands[1].type==ARM64_OP_REG and gpr(reg(operands[1].reg))
              and gpr(reg(operands[0].reg)) and full(reg(operands[1].reg)) in old):
            new.add(full(reg(operands[0].reg)))
        mems = [a.mem for a in operands if a.type==ARM64_OP_MEM]
        if mems and reg(mems[0].base) in ('sp','fp','x29'):
            mem, = mems
            require(not ins.writeback and not mem.index,'unsupported frame addressing for borrowed word')
            address = mem.disp+(0 if reg(mem.base)=='sp' else fp_offset)
            for a in operands:
                if a.type!=ARM64_OP_REG:
                    continue
                name = reg(a.reg)
                size = {'x':8,'w':4,'q':16,'d':8,'s':4,'b':1,'h':2}[name[0]]
                if ins.mnemonic.endswith(('b','h')):
                    size = 1 if ins.mnemonic.endswith('b') else 2
                if ins.mnemonic.startswith('st'):
                    new -= {offset for offset in new if isinstance(offset,int) and
                            address<offset+width and offset<address+size}
                    if size>=width and gpr(name) and full(name) in old:
                        new.add(address)
                elif (ins.mnemonic in ('ldr','ldur','ldp') and size>=width and address in old and gpr(name)):
                    new.add(full(name))
                address += size
        elif stores and pc in stores:
            address,size = stores[pc]
            new -= {offset for offset in new if isinstance(offset,int) and
                    address<offset+width and offset<address+size}
        for dest in edges[pc]:
            if dest not in live or dest in cuts:
                continue
            joined = frozenset(new) if dest not in facts else facts[dest] & new
            if facts.get(dest)!=joined:
                facts[dest] = joined
                pending.append(dest)
    require(all(facts.get(pc) for pc in roots),f'lost incoming word {initial} on path to output')
    return {pc:facts[pc] for pc in roots}
