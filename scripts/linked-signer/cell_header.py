"""Check caller store footprints on normal paths between Vec installation and cleanup."""
from collections import defaultdict

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64_const import ARM64_OP_MEM, ARM64_OP_REG

from image import require
from output_append import append_writes


def check_frame_writes(image,start,size,installed,cleanup,header,project,width,reserve,output_alloc,malloc,memcpy,init_stores):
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
    frame = code[setup.address+4]
    require(frame.mnemonic=='sub' and frame.op_str.startswith('sp, sp, #'),'invalid frame allocation')
    fp_offset = setup.operands[-1].imm+frame.operands[-1].imm
    # Check the fixed frame hypothesis from the prologue to installation too.
    prefix = reachable(frame.address+4,edges,installed) & reachable(installed,predecessors,frame.address+4)
    for pc in prefix | paths:
        i = code[pc]
        require(not {i.reg_name(r) for r in i.regs_access()[1]} & {'sp','fp','x29'},
                'caller changes its frame base on a path to cleanup')
    output,signature_header = append_writes(project,code,paths,predecessors,fp_offset,width,reserve,output_alloc,malloc,memcpy)
    require(signature_header+24<=header or header+24<=signature_header,
            'signature RawVec reserve overlaps the live cell header')
    for pc in paths-{cleanup}:
        i = code[pc]
        operands = [a.mem for a in i.operands if a.type==ARM64_OP_MEM]
        if not operands:
            continue
        mem, = operands
        name = i.reg_name(mem.base)
        if i.mnemonic.startswith(('ldr','ldur','ldp','ldap','ldar')) or pc in init_stores or pc in output:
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
        base = 0 if name=='sp' else fp_offset
        if name not in ('sp','fp','x29'):
            before = pc
            while True:
                prior, = predecessors[before]
                ins = code[prior]
                require(prior<before and ins.mnemonic!='bl','unresolved indirect store base')
                before = prior
                if {name,'w'+name[1:]} & {ins.reg_name(r) for r in ins.regs_access()[1]}:
                    break
            require(ins.mnemonic=='add' and ins.op_str.startswith(f'{name}, sp, #'),
                    'indirect store has an unchecked destination')
            base = ins.operands[-1].imm
        address = mem.disp+base
        require(address+length<=header or header+24<=address,
                f'direct caller store at {pc:#x} overwrites the live cell header')
