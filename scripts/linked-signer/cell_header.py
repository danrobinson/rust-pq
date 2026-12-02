"""Check direct caller-frame writes on normal control-flow paths to cell cleanup."""
from collections import defaultdict

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64_const import ARM64_OP_MEM, ARM64_OP_REG

from image import require


def check_frame_writes(image,start,size,installed,cleanup,header):
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    code = {i.address:i for i in decoder.disasm(image.read(b'__text',start,size),start)}
    require(len(code)*4==size,'incomplete caller disassembly')
    edges = {}
    predecessors = defaultdict(list)
    for pc,i in code.items():
        op = i.mnemonic
        if op=='b':
            targets = [i.operands[-1].imm]
        elif op.startswith('b.') or op in ('cbz','cbnz','tbz','tbnz'):
            targets = [pc+4,i.operands[-1].imm]
        elif op in ('ret','brk','udf'):
            targets = []
        else:
            require(op not in ('br','blr','braa','brab'),'unknown indirect control flow in cell caller')
            targets = [pc+4]
        edges[pc] = targets
        for target in targets:
            predecessors[target].append(pc)

    def reachable(pc,graph,stop):
        pending = [pc]
        seen = set()
        while pending:
            pc = pending.pop()
            if pc not in seen:
                seen.add(pc)
                if pc!=stop:
                    pending.extend(graph.get(pc,()))
        return seen

    paths = reachable(installed,edges,cleanup) & reachable(cleanup,predecessors,installed)
    require({installed,cleanup}<=paths,'no normal path between installation and cleanup')
    # All six prologues establish FP before reserving the fixed local frame.
    prologue = list(code.values())[:16]
    setup, = [i for i in prologue if i.mnemonic=='add' and i.op_str.startswith('x29, sp, #')]
    reserve = code[setup.address+4]
    require(reserve.mnemonic=='sub' and reserve.op_str.startswith('sp, sp, #'),'invalid frame allocation')
    fp_offset = setup.operands[-1].imm+reserve.operands[-1].imm
    # Check the fixed frame hypothesis from the prologue to installation too.
    prefix = reachable(reserve.address+4,edges,installed) & reachable(installed,predecessors,reserve.address+4)
    for pc in prefix | paths:
        i = code[pc]
        require(not {i.reg_name(r) for r in i.regs_access()[1]} & {'sp','fp','x29'},
                'caller changes its frame base on a path to cleanup')
    for pc in paths-{cleanup}:
        i = code[pc]
        operands = [a.mem for a in i.operands if a.type==ARM64_OP_MEM]
        if not operands:
            continue
        mem, = operands
        name = i.reg_name(mem.base)
        if name not in ('sp','fp','x29'):
            continue
        if i.mnemonic.startswith(('ldr','ldur','ldp')):
            continue
        require(not mem.index and not i.writeback and i.mnemonic in ('stur','str','stp','strb','strh','sturb','sturh'),
                'unsupported direct frame store')
        regs = [i.reg_name(a.reg) for a in i.operands if a.type==ARM64_OP_REG]
        widths = {'x':8,'w':4,'q':16,'d':8,'s':4,'h':2,'b':1}
        length = sum(widths[r[0]] for r in regs)
        if i.mnemonic.endswith('b'):
            length = 1
        if i.mnemonic.endswith('h'):
            length = 2
        address = mem.disp+(0 if name=='sp' else fp_offset)
        require(address+length<=header or header+24<=address,
                f'direct caller store at {pc:#x} overwrites the live cell header')
