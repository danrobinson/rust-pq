"""Track the borrowed randomizer pointer through register copies and frame spills."""
from collections import deque

from capstone.arm64_const import ARM64_OP_MEM, ARM64_OP_REG

from image import require


def randomizer_locations(code,edges,predecessors,start,frame,fp_offset,roots,diverging):
    # Stack locations use offsets from the established local SP. Ordinary
    # calls preserve the borrow and private spills. Indirect writes require
    # their respective object/stack separation contracts.
    live = set(roots)
    pending = list(roots)
    while pending:
        for pc in predecessors[pending.pop()]:
            if pc not in live:
                live.add(pc)
                pending.append(pc)
    entry = frame+4
    for pc in range(start,entry,4):
        ins = code[pc]
        require(edges[pc]==[pc+4] and ins.mnemonic!='bl' and
                not {'x3','w3'} & {ins.reg_name(r) for r in ins.regs_access()[1]},
                'signer prologue lost the randomizer argument')
    facts = {entry:frozenset({'x3'})}
    pending = deque([entry])
    while pending:
        pc = pending.popleft()
        if pc in roots:
            continue
        ins = code[pc]
        if ins.mnemonic=='bl' and ins.operands[0].imm in diverging:
            continue
        old = facts[pc]
        new = set(old)
        def reg(number):
            return ins.reg_name(number)
        for r in ins.regs_access()[1]:
            name = reg(r)
            new.discard('x'+name[1:] if name.startswith('w') else name)
        operands = ins.operands
        if ins.mnemonic=='bl':
            new -= {'lr','x30',*(f'x{i}' for i in range(19))}
        elif (ins.mnemonic=='mov' and operands[1].type==ARM64_OP_REG and reg(operands[1].reg) in old
              and reg(operands[0].reg) not in ('sp','xzr')):
            new.add(reg(operands[0].reg))
        mems = [a.mem for a in operands if a.type==ARM64_OP_MEM]
        if mems and reg(mems[0].base) in ('sp','fp','x29'):
            mem, = mems
            require(not ins.writeback and not mem.index,'unsupported randomizer frame addressing')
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
                            address<offset+8 and offset<address+size}
                    if size==8 and name in old:
                        new.add(address)
                elif (ins.mnemonic in ('ldr','ldur','ldp') and size==8 and address in old
                      and name.startswith('x') and name!='xzr'):
                    new.add(name)
                address += size
        for dest in edges[pc]:
            if dest not in live:
                continue
            joined = frozenset(new) if dest not in facts else facts[dest] & new
            if facts.get(dest)!=joined:
                facts[dest] = joined
                pending.append(dest)
    require(all(facts.get(pc) for pc in roots),'lost borrowed randomizer before output allocation')
    return {pc:facts[pc] for pc in roots}
