"""Propagate the compiled Params.hp field to the two kinds of XMSS loop entry."""
from collections import deque

from capstone.arm64_const import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG
from image import require
from cached_output import CachedRows


def values(initial):
    return (initial,)*9


def full(reg):
    return 'x'+reg[1:] if reg.startswith('w') else reg


def size(reg):
    return {'x':8,'w':4,'q':16,'s':4,'d':8,'b':1,'h':2}[reg[0]]


def transfer(ins,incoming,fp_offset):
    op = ins.mnemonic
    operands = ins.operands
    state = dict(incoming)
    def register(arg):
        return ins.reg_name(arg.reg)
    def read(arg):
        if arg.type==ARM64_OP_IMM:
            return None if arg.shift.value else values(arg.imm)
        if arg.type!=ARM64_OP_REG or arg.shift.value or arg.ext:
            return None
        name = register(arg)
        if name in ('xzr','wzr'):
            return values(0)
        val = incoming.get(full(name))
        if val is not None and name.startswith('w'):
            return tuple(x & 0xffffffff for x in val)
        return val
    def write(name,val):
        if val is not None and name[0] in 'wx' and name not in ('wzr','xzr'):
            mask = (1<<(8*size(name)))-1
            state[full(name)] = tuple(x & mask for x in val)
    # Capstone reports an alias operand as written on some CMPs. Only NZCV changes.
    writes = [] if op in ('cmp','cmn','tst') else ins.regs_access()[1]
    for r in writes:
        state.pop(full(ins.reg_name(r)),None)
    if op=='bl':
        for r in [*(f'x{i}' for i in range(19)),'lr','x30']:
            state.pop(r,None)
    elif op in ('mov','mvn') and len(operands)==2:
        val = read(operands[1])
        if val is not None:
            write(register(operands[0]),tuple(~x for x in val) if op=='mvn' else val)
    elif op in ('add','sub','subs','lsl','lsr') and len(operands)==3:
        a,b = read(operands[1]),read(operands[2])
        dst = register(operands[0])
        if a is not None and b is not None and dst[0] in 'wx':
            bits = 8*size(dst)
            def calculate(x,y):
                if op=='add':
                    return x+y
                if op in ('sub','subs'):
                    return x-y
                if op=='lsl':
                    return x << (y & (bits-1))
                return x >> (y & (bits-1))
            write(dst,tuple(calculate(x,y) for x,y in zip(a,b)))
    mems = [arg.mem for arg in operands if arg.type==ARM64_OP_MEM]
    if mems and ins.reg_name(mems[0].base) in ('sp','fp','x29'):
        mem, = mems
        require(not mem.index and not ins.writeback,'unexpected height spill addressing')
        off = mem.disp+(0 if ins.reg_name(mem.base)=='sp' else fp_offset)
        for arg in operands:
            if arg.type!=ARM64_OP_REG:
                continue
            name = register(arg)
            n = 1 if op.endswith('b') else 2 if op.endswith('h') else size(name)
            if op.startswith('st'):
                for k in range(n):
                    state.pop(off+k,None)
                val = read(arg)
                if val is not None and n<=8:
                    for k in range(n):
                        state[off+k] = tuple((x>>(8*k))&255 for x in val)
            elif op in ('ldr','ldur','ldp') and all(off+k in incoming for k in range(n)):
                write(name,tuple(sum(incoming[off+k][h]<<(8*k) for k in range(n)) for h in range(9)))
            off += n
    return state


def check_heights(code,edges,predecessors,start,fp_offset,diverging,loops):
    # This offset is checked against Rust's Params ABI in readback_params_offsets.
    load, = [pc for pc in range(start,start+192,4) if code[pc].mnemonic=='ldr'
             and code[pc].op_str.startswith('w') and code[pc].op_str.endswith('[x0, #0x18]')]
    require(all(edges[pc]==[pc+4] and code[pc].mnemonic!='bl' and
                not {'x0','w0'} & {code[pc].reg_name(r) for r in code[pc].regs_access()[1]}
                for pc in range(start,load,4)),'height load lost the incoming Params pointer')
    heights = tuple(range(1,10))
    first = load+4
    hpreg = full(code[load].reg_name(code[load].operands[0].reg))
    states = {first:{hpreg:heights}}
    live = {obj.head for obj in loops}
    pending = list(live)
    while pending:
        for pc in predecessors[pending.pop()]:
            if pc not in live:
                live.add(pc)
                pending.append(pc)
    todo = deque([first])
    while todo:
        pc = todo.popleft()
        ins = code[pc]
        if ins.mnemonic=='bl' and ins.operands[0].imm in diverging:
            continue
        out = transfer(ins,states[pc],fp_offset)
        for dest in edges[pc]:
            if dest not in live:
                continue
            old = states.get(dest)
            joined = out if old is None else {k:v for k,v in old.items() if out.get(k)==v}
            if old!=joined:
                states[dest] = joined
                todo.append(dest)
    for obj in loops:
        for pc in set(predecessors[obj.head])-{obj.back}:
            require(pc in states,'missing native authentication preheader')
            got = transfer(code[pc],states[pc],fp_offset)
            if isinstance(obj,CachedRows):
                want = {full(obj.hreg):values(0),obj.leftreg:tuple(h+1 for h in heights),
                        obj.upperreg:tuple(1<<(h+1) for h in heights)}
                if obj.minusreg!='x9':
                    want[obj.minusreg] = values((1<<64)-1)
                if obj.width==24:
                    want[obj.widthreg] = values(24)
            else:
                want = {obj.count_reg:heights}
            for reg,expected in want.items():
                require(got.get(reg)==expected,f'height input at {obj.head:#x} from {pc:#x}: {reg} {got.get(reg)}, expected {expected}')
