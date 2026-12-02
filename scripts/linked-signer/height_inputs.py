"""Propagate the compiled Params.hp field to the two kinds of XMSS loop entry."""
from collections import deque

from capstone.arm64_const import ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG, ARM64_SFT_LSL
from image import require
from cached_output import CachedRows
from output_randomizer import track_word
from layer_choice import LayerChoice
from layer_cursor import check_cursor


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
        if arg.type!=ARM64_OP_REG or arg.ext or (arg.shift.value and arg.shift.type!=ARM64_SFT_LSL):
            return None
        name = register(arg)
        if name in ('xzr','wzr'):
            return values(0)
        val = incoming.get(full(name))
        if val is not None:
            mask = (1<<(8*size(name)))-1
            return tuple((x<<arg.shift.value)&mask for x in val)
        return None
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
    elif op in ('add','sub','subs','lsl','lsr','and') and len(operands)==3:
        a,b = read(operands[1]),read(operands[2])
        dst = register(operands[0])
        if a is not None and b is not None and dst[0] in 'wx':
            bits = 8*size(dst)
            def calculate(x,y):
                if op=='and':
                    return x & y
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


def check_heights(project,code,edges,predecessors,start,fp_offset,diverging,loops,frame,bulk):
    # This offset is checked against Rust's Params ABI in readback_params_offsets.
    load, = [pc for pc in range(start,start+192,4) if code[pc].mnemonic=='ldr'
             and code[pc].op_str.startswith('w') and code[pc].op_str.endswith('[x0, #0x18]')]
    require(all(edges[pc]==[pc+4] and code[pc].mnemonic!='bl' and
                not {'x0','w0'} & {code[pc].reg_name(r) for r in code[pc].regs_access()[1]}
                for pc in range(start,load,4)),'height load lost the incoming Params pointer')
    heights = tuple(range(1,10))
    first = load+4
    hpreg = full(code[load].reg_name(code[load].operands[0].reg))
    live = {obj.head for obj in loops}
    pending = list(live)
    while pending:
        for pc in predecessors[pending.pop()]:
            if pc not in live:
                live.add(pc)
                pending.append(pc)
    cached = next(obj for obj in loops if isinstance(obj,CachedRows))
    candidates = [pc for pc in live if first<pc<cached.head and code[pc-4].mnemonic=='b.eq'
                  and any(p<pc-4 and code[p].mnemonic=='b' for p in predecessors[pc])
                  and any(code[q].mnemonic=='ldr' and code[q].op_str.startswith(cached.leafreg+', ')
                          and code[q].op_str.endswith(', #0x20]') for q in range(pc,pc+28,4))]
    header, = candidates
    leaf_load, = [code[q] for q in range(header,header+28,4) if code[q].mnemonic=='ldr'
                  and code[q].op_str.startswith(cached.leafreg+', ') and code[q].op_str.endswith(', #0x20]')]
    for q in range(header+4,leaf_load.address+8,4):
        require(set(predecessors[q])=={q-4} and edges[q-4]==[q] and code[q-4].mnemonic!='bl','unchecked entry to the layer leaf load')
    record = leaf_load.reg_name(leaf_load.operands[1].mem.base)
    require(leaf_load.op_str==f'{cached.leafreg}, [{record}, #0x20]' and not leaf_load.writeback
            and all(record not in {full(code[q].reg_name(r)) for r in code[q].regs_access()[1]}
                    for q in range(header,leaf_load.address,4)), 'cached leaf load lost its layer record')
    table_init,advance,size_slot = check_cursor(project,code,edges,predecessors,fp_offset,diverging,header,record)
    hits = [obj for obj in loops if isinstance(obj,CachedRows)]
    leafs = track_word(code,edges,predecessors,leaf_load.address+4,full(cached.leafreg),
                       fp_offset,{obj.head for obj in hits},diverging,4,cut=header)
    for obj in hits:
        require(full(obj.leafreg) in leafs[obj.head], 'cached sibling selector lost the current layer leaf')
    # Stop at the next layer and merge all ways of reaching it, including
    # both cache decisions. Keep each layer separate for the finite FIPS depth.
    def until_header(entry,initial):
        states = {entry:initial}
        exits = {}
        todo = deque([entry])
        while todo:
            pc = todo.popleft()
            ins = code[pc]
            if ins.mnemonic=='bl' and ins.operands[0].imm in diverging:
                continue
            out = transfer(ins,states[pc],fp_offset)
            for dest in edges[pc]:
                if dest not in live:
                    continue
                table = exits if dest==header else states
                old = table.get(dest)
                joined = out if old is None else {k:v for k,v in old.items() if out.get(k)==v}
                if old!=joined:
                    table[dest] = joined
                    if dest!=header:
                        todo.append(dest)
        return states,exits[header]
    before,inputs = until_header(first,{hpreg:heights})
    require(table_init in before and advance not in before,'first layer bypasses table initialization')
    require(not any(obj.head in before for obj in loops),'authentication loop bypasses layer-table entry')
    for layer in range(22):
        states,inputs = until_header(header,inputs)
        check_inputs(states,layer,code,predecessors,loops,heights,fp_offset)
    choice = LayerChoice(project,code,edges,predecessors,start,frame,fp_offset,diverging,loops,bulk,advance)
    depth_load, = [code[p] for p in before if code[p].mnemonic=='ldr' and code[p].op_str.startswith('w')
                   and code[p].op_str.endswith(', #0x14]') and p<table_init]
    # Table 2 depths. Extra lanes keep the value-domain width shared with the height replay.
    depths = (7,22,8,17,7,22,8,17,7)
    depth_reg = full(depth_load.reg_name(depth_load.operands[0].reg))
    _,depth_inputs = until_header(depth_load.address+4,{depth_reg:depths})
    # A completed layer builder has initialized exactly Params.d records.
    # Carry its proved final length to each active recovery decision.
    for byte in range(8):
        depth_inputs[size_slot+byte] = tuple((d>>(8*byte)) & 255 for d in depths)
    for layer in range(22):
        states,depth_inputs = until_header(header,depth_inputs)
        choice.check(states,layer,depths)
        choice.check_recovery(code,states,layer,depths,loops[2].back,advance,predecessors)
    return table_init,size_slot,before,header,advance


def check_inputs(states,layer,code,predecessors,loops,heights,fp_offset):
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
                want = {obj.count_reg:heights,obj.index_reg:tuple(layer*h for h in heights),
                        obj.offset_reg:tuple(layer*h*(obj.width+8) for h in heights)}
            for reg,expected in want.items():
                require(got.get(reg)==expected,f'height input at {obj.head:#x} from {pc:#x}: {reg} {got.get(reg)}, expected {expected}')
