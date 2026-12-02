"""Check caller store footprints on normal paths between Vec installation and cleanup."""
from collections import defaultdict

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64_const import ARM64_OP_MEM, ARM64_OP_REG

from image import require
from output_append import append_writes
from output_randomizer import track_word
from output_return import check_return,result_pair_slot
from output_source import check_wots_source
from fors_output import check_fors_loop


def check_frame_writes(image,start,size,installed,cleanup,header,project,width,reserve,output_alloc,malloc,memcpy,calloc,init_stores,fors_header,xmss_header):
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
    diverging = {addr for name,addr in image.symbols if name.endswith(
        (b'_4core5slice5index16slice_index_fail',b'_4core9panicking18panic_bounds_check'))}
    from cell_drop import cleanup_sites
    drop, = [addr for name,addr in image.symbols if name.endswith(b"___rust_dealloc")]
    words = [int.from_bytes(code[p].bytes,"little") for p in code]
    first_cleanup = cleanup_sites(start,words,drop)[0][0]
    pair_slot = result_pair_slot(code,first_cleanup)
    output,signature_header,transitions,pair_origins = append_writes(project,code,paths,predecessors,fp_offset,width,reserve,output_alloc,malloc,memcpy,edges,start,frame.address,diverging,{addr:name for name,addr in image.symbols},xmss_header,pair_slot,fors_header)
    check_fors_loop(project,code,paths,predecessors,transitions,width,fors_header)
    bulk, = [pc for pc,(_,_,reg) in transitions.items() if reg is not None]
    copy, = [pc for pc in paths if code[pc].mnemonic=='bl' and code[pc].operands[0].imm==memcpy]
    check_wots_source(project,image,code,paths,predecessors,fp_offset,width,bulk,copy,calloc)
    require(signature_header+24<=header or header+24<=signature_header,
            'signature RawVec reserve overlaps the live cell header')
    stores = {}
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
        stores[pc] = (address,length)
        require(address+length<=header or header+24<=address,
                f'direct caller store at {pc:#x} overwrites the live cell header')

    # Contract the verified append paths to their returning edges. Follow each
    # concrete caller edge, including back edges, from the cell installation.
    # Only the two initial-allocation roots may establish Vec validity.
    # A register or stack slot in the fact set contains exactly the current
    # length. Control-flow merges retain only facts shared by all arrivals.
    pending = [(installed,False,frozenset())]
    seen = {}
    entered = set()
    future = set()
    future |= reachable(first_cleanup-16,predecessors,installed)
    for root in transitions:
        future |= reachable(root,predecessors,installed)
    while pending:
        pc,valid,facts = pending.pop()
        if pc not in paths or pc not in future:
            continue
        key = pc,valid
        if key in seen:
            facts &= seen[key]
            if facts==seen[key]:
                continue
        seen[key] = facts
        if pc==first_cleanup-16:
            require(valid,'returned signature has no initial append')
            continue
        if pc in transitions:
            index,after,bulk_reg = transitions[pc]
            require(index==0 or valid,'signature append reachable before vector installation')
            require(bulk_reg is None or bulk_reg in facts,
                    f'bulk signature length {bulk_reg} at {pc:#x} differs from the Vec')
            commit = code[after-4]
            require(commit.mnemonic in ('str','stur'),'expected single final length store')
            src = commit.reg_name(commit.operands[0].reg)
            entered.add(pc)
            pending.append((after,True,frozenset({signature_header+16,src})))
            continue
        i = code[pc]
        new = set(facts)
        for r in i.regs_access()[1]:
            name = i.reg_name(r)
            new.discard('x'+name[1:] if name.startswith('w') else name)
        if i.mnemonic=='bl':
            new -= {f'x{r}' for r in range(19)}
        elif i.mnemonic=='mov' and i.operands[1].type==ARM64_OP_REG:
            dest,src = [i.reg_name(a.reg) for a in i.operands]
            if src in facts:
                new.add(dest)
        elif pc in stores:
            addr,n = stores[pc]
            if valid:
                require(addr+n<=signature_header or signature_header+24<=addr,
                        f'caller store at {pc:#x} clobbers the signature Vec between appends')
            new -= {slot for slot in facts if isinstance(slot,int) and slot<addr+n and addr<slot+8}
            regs = [i.reg_name(a.reg) for a in i.operands if a.type==ARM64_OP_REG]
            if n==8*len(regs):
                new.update(addr+8*j for j,r in enumerate(regs) if r in facts)
        elif i.mnemonic in ('ldr','ldur','ldp'):
            m = i.operands[-1]
            if m.type==ARM64_OP_MEM and not m.mem.index and not i.writeback:
                base = i.reg_name(m.mem.base)
                if base in ('sp','fp','x29'):
                    addr = m.mem.disp+(0 if base=='sp' else fp_offset)
                    for j,arg in enumerate(i.operands[:-1]):
                        dest = i.reg_name(arg.reg)
                        if dest.startswith('x') and addr+8*j in facts:
                            new.add(dest)
        pending.extend((dest,valid,frozenset(new)) for dest in edges[pc])
    require(entered==set(transitions),'unreachable signature append transition')
    for origin,locations in pair_origins.items():
        carried = track_word(code,edges,predecessors,origin,frozenset(locations),fp_offset,
                             {first_cleanup-16},diverging,8,stores=stores)
        require(pair_slot in carried[first_cleanup-16],'lost address of returned signature pair')
    check_return(project,code,edges,predecessors,start,frame.address,fp_offset,diverging,
                 first_cleanup,signature_header,pair_slot)
