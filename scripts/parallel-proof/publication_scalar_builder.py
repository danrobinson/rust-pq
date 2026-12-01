"""Replay the native scalar SHAKE builder's sequential WOTS leaf fill."""

from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE / 'publication_scalar_builder_parent.py'))
Machine, Pointer, require, PowerPCParentReduction, I686ParentReduction, TREE, SEED, SECRET, RESULT, TREE_BYTES, LAYER_BYTES, target_call = (
    PARENT[name] for name in ('Machine','Pointer','require','PowerPCParentReduction','I686ParentReduction','TREE','SEED','SECRET','RESULT',
                             'TREE_ADDRESS','LAYER','target_call'))
check_descriptor = runpy.run_path(str(HERE / 'publication_scalar_digest.py'))['check_descriptor']
replay_power_entry, replay_i686_entry = (PARENT[name] for name in ('replay_power_entry','replay_i686_entry'))
cold_pool_stub = PARENT['cold_pool_stub']
check_dispatch = runpy.run_path(str(HERE / 'publication_scalar_builder_dispatch.py'))['check']
check_join = runpy.run_path(str(HERE / 'publication_scalar_builder_join.py'))['check']
check_iterator_drop = runpy.run_path(str(HERE / 'publication_scalar_chunk_drop.py'))['check']
check_unwind = runpy.run_path(str(HERE / 'publication_scalar_builder_unwind.py'))['check']
CHUNK_CLAIM = runpy.run_path(str(HERE / 'publication_scalar_chunk_claim.py'))
replay_plan = runpy.run_path(str(HERE / 'publication_scalar_builder_plan.py'))['replay']
check_parents = PARENT['check']
check_cold_wrapper = runpy.run_path(str(HERE / 'publication_scalar_builder_cold.py'))['check']
check_zero_vec = runpy.run_path(str(HERE / 'publication_scalar_builder_vec.py'))['check']


class LeafFill(Machine):
    def __init__(self, obj, width, height):
        super().__init__(obj, width, {})
        frame = 816 if self.power else 444 if width == 16 else 460
        self.base = Pointer('stack', -frame)
        self.regs[self.sp] = self.base
        self.count = 1 << height
        self.index = 0
        self.pending = []
        self.completed = []
        self.order = obj.order
        # Typed entry state at the fallthrough from the last fallback guard.
        # The preceding allocation, guards and branch routing lie outside this cut.
        if self.power:
            if width == 16:
                self.regs.update({'28': height, '17': RESULT, '24': self.base+368,
                                  '22': SECRET, '15': LAYER_BYTES, '16': TREE_BYTES})
                self.store(self.base+256, 8, SEED)
                self.store(self.base+272, 8, TREE)
            else:
                self.regs.update({'27': height, '28': 0, '22': self.base+368,
                                  '21': SECRET, '16': RESULT})
                for at, value in ((160,TREE), (264,SEED), (272,(0,)*4+LAYER_BYTES), (280,TREE_BYTES)):
                    self.store(self.base+at, 8, value)
        else:
            args = 0x1c0 if width == 16 else 0x1d0
            tree_slot = {16: 0x38, 24: 0x18, 32: 0x14}[width]
            self.regs.update({'cx': height, 'bx': Pointer('GOT')})
            for at, value in ((tree_slot,TREE), (args,LAYER_BYTES[::-1]), (args+4,TREE_BYTES[4:][::-1]),
                              (args+8,TREE_BYTES[:4][::-1]), (args+12,SECRET), (args+16,SEED)):
                self.stack[self.base.offset+at] = (4, value)
            if width != 16:
                self.store(self.base+(0xc if width == 24 else 8), 4, Pointer('GOT'))

    def xstep(self, op, args):
        if op == 'movq':
            value = self.xread(args[0], 8)
            if '(' in args[1]:
                self.store(self.xaddr(args[1]), 8, value)
            else:
                octets = tuple(value.to_bytes(8, 'little')) if isinstance(value, int) else value
                self.regs[args[1]] = octets+(0,)*8
        else:
            super().xstep(op, args)
            if op in ('addl', 'subl') and args[1] != '%esp':
                value = self.xread(args[1], 4)
                self.compare[0] = value % 2**32, 0

    def pstep(self, op, args):
        if op == 'lis':
            self.regs[args[0]] = int(args[1]) << 16
        elif op in ('ori', 'oris'):
            self.regs[args[0]] = self.regs[args[1]] | (int(args[2]) << (16 if op == 'oris' else 0))
        else:
            super().pstep(op, args)

    def store(self, address, size, value):
        if isinstance(address, Pointer) and address.region == TREE.region:
            require(isinstance(value, tuple) and len(value) == size, 'builder stores unresolved tree bytes')
            self.pending.extend((address.offset+i, byte) for i, byte in enumerate(value))
        else:
            super().store(address, size, value)

    def wots(self):
        stack = self.regs[self.sp]
        if self.power:
            out, sk, pk, address = (self.regs[r] for r in ('3', '4', '5', '6'))
            prefix = TREE_BYTES+LAYER_BYTES
        else:
            out, sk = (self.regs[r] for r in ('cx', 'dx'))
            pk, address = self.read(stack, 4), self.read(stack+4, 4)
            prefix = TREE_BYTES[4:][::-1]+TREE_BYTES[:4][::-1]+LAYER_BYTES[::-1]
            require(self.regs.get('bx') == Pointer('GOT'), 'builder loses the WOTS GOT base')
        extent = 32 if self.power else 28
        require(sk == SECRET and pk == SEED and isinstance(address, Pointer) and address.region == 'stack'
                and stack.offset+(112 if self.power else 8) <= address.offset <= -extent
                and address.offset % (8 if self.power else 4) == 0,
                'builder passes different seeds or an invalid WOTS address')
        require(isinstance(out, Pointer) and out.region == 'stack'
                and (out.offset+self.width <= address.offset or address.offset+extent <= out.offset),
                'builder aliases the WOTS result and address')
        expected = prefix+(0,)*4+tuple(self.index.to_bytes(4, self.order))+(0,)*8
        require(all(self.read(address+i, 1) == (byte if isinstance(byte, int) else (byte,))
                    for i, byte in enumerate(expected)), 'builder passes a different WOTS address')
        self.digest = tuple(('WOTS leaf', self.index, i) for i in range(self.width))
        self.finish_producer(out, 8)

    def advance(self):
        expected = [(self.width*self.index+i, byte) for i, byte in enumerate(self.digest)]
        require(sorted(self.pending) == expected and self.regs[self.sp] == self.base,
                'builder copies the wrong WOTS bytes or changes the loop frame')
        self.completed.extend(byte for _,byte in sorted(self.pending))
        self.pending.clear()
        self.index += 1
        return self.index < self.count


def replay(machine, code, ends, refs, start, head, call, branch):
    pc = start
    seen_call = False
    executed = set()
    for _ in range((branch-head+1)*machine.count+head-start):
        executed.add(pc)
        op, args = code[pc]
        nxt = ends[pc]
        if pc == call:
            require(not seen_call and machine.index < machine.count, 'builder repeats a WOTS call')
            machine.wots()
            seen_call = True
        elif pc == branch:
            require(not refs[pc] and seen_call, 'builder reaches the loop branch without a leaf')
            repeat = machine.advance()
            require(machine.branch(op, args) == repeat, 'builder repeats or exits at the wrong leaf')
            if not repeat:
                return executed
            seen_call = False
            nxt = head
        else:
            require(not refs[pc], 'builder leaf loop contains an unexpected relocation')
            (machine.pstep if machine.power else machine.xstep)(op, args)
        pc = nxt
    raise ValueError('native scalar SHAKE builder leaf loop did not terminate')


def check(objdump, path, obj, instruction_ends, geometry, *, backend=None):
    power = obj.order == 'big'
    target = 'powerpc64-unknown-linux-gnu' if power else 'i686-unknown-linux-gnu'
    check_join(objdump,path,obj,target)
    decode = runpy.run_path(str(HERE / ('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    namespace = '5cache9shake_ops'
    executions = leaves = rejected = 0
    parents = parent_mutations = 0
    entry_cases = entry_mutations = 0
    plans = planned_slots = plan_mutations = dispatches = dispatch_mutations = 0
    missing_cases = 0
    dispatch_widths = set()
    claim_widths = set()
    claim_cases = claim_allocations = wide_allocations = chunk_leaves = claim_mutations = 0
    claim_checks = {}

    def dispatch(state,*args):
        nonlocal dispatches,dispatch_mutations,missing_cases
        new_width = state.width not in dispatch_widths
        cases,mutations = check_dispatch(state,*args,mutations=new_width,after_copy=after_copy,
                                         iterator_drop=iterator_drop,copy_cleanup=copy_cleanup)
        dispatches += cases
        dispatch_mutations += mutations
        missing_cases += 6
        dispatch_widths.add(state.width)

    def claim(state):
        nonlocal claim_cases,claim_allocations,wide_allocations,chunk_leaves,claim_mutations
        new_width = state.width not in claim_widths
        geometry = CHUNK_CLAIM['captured_geometry'](state)
        cases,allocations,wide,filled = claim_checks[state.width](*geometry,mutations=new_width)
        claim_cases += cases
        claim_allocations += allocations
        wide_allocations += wide
        chunk_leaves += filled
        claim_mutations += (4 if state.width == 16 else 6)*int(new_width)
        claim_widths.add(state.width)

    def after_copy(state,entry,prefix):
        parent = parent_type(obj,state.width,state.height,state.total)
        parent.after_chunk_copy(state,prefix)
        parallel.append((parent,entry))

    copy_cases = copy_parents = 0
    cold_cases = cold_mutations = cold_parents = 0
    coverage = {}
    (helper,) = [name for name in obj.symbols if name.startswith('_R') and 'spec_from_elemAhj10_' in name]
    if power:
        check_descriptor(obj,helper)
    else:
        require(obj.symbols[helper] == obj.symbols['.text.'+helper] and obj.symbols[helper][1] == 0,
                'builder uses a different i686 Vec helper entry')
    (initializer,) = [name for name in obj.symbols if name.startswith('_RI')
                      and '10initialize' in name and '4pool17available_threads' in name]
    if power:
        check_descriptor(obj,initializer,'.text.unlikely.')
    else:
        require(obj.symbols[initializer] == obj.symbols['.text.unlikely.'+initializer]
                and obj.symbols[initializer][1] == 0, 'builder uses a different i686 pool initializer entry')
    initializer_entry, wrapper_mutations = check_cold_wrapper(objdump,path,obj,instruction_ends,initializer)
    counts = {(1 << (p['hp']+1))-1 for p in geometry if p['n'] == 16} | set(range(1,65))
    vec_helper, vec_mutations = check_zero_vec(objdump,path,obj,instruction_ends,helper,counts)
    entry_replay = replay_power_entry if power else replay_i686_entry
    parent_type = PowerPCParentReduction if power else I686ParentReduction
    callbacks = CHUNK_CLAIM['CHUNK_INIT']['check_transfer'](objdump,path,obj,target)
    for width in (16,24,32):
        iterator_drop = check_iterator_drop(objdump,path,obj,instruction_ends,width,target)
        claim_checks[width] = CHUNK_CLAIM['prepare'](objdump,path,obj,instruction_ends,width,vec_helper,backend,callbacks)
        builder, wots = (next(name for name in obj.symbols if name.startswith('_R')
                              and f'{namespace}{stem}Kj{width:x}_E' in name)
                         for stem in ('15build_xmss_tree', '20wots_pk_gen_portable'))
        copy_cleanup = check_unwind(objdump,path,obj,instruction_ends,target,builder,width,iterator_drop)
        section, entry = obj.symbols['.text.'+builder]
        code, _ = decode(objdump, path, builder, *(['.text.'] if power else []))
        ends = instruction_ends(objdump, path, obj.sections[section], obj)
        require(entry == min(code) == 0 and set(code) == set(ends), 'builder has incomplete object decoding')
        for symbol in (builder,wots):
            if power:
                check_descriptor(obj, symbol)
            else:
                require(obj.symbols[symbol] == obj.symbols['.text.'+symbol]
                        and obj.symbols[symbol][1] == 0, 'builder uses a different i686 entry')
        refs = {pc: obj.code_relocations(section,pc,ends[pc]) for pc in code}
        wots_section, wots_offset = obj.symbols[wots]
        reference = (('.opd', wots_offset) if power else ('.text.'+wots, 0))
        require(obj.symbols[reference[0]] == (wots_section,0), 'builder uses a different WOTS relocation base')
        (call,) = [pc for pc, relocs in refs.items()
                   if any((ref.symbol,ref.addend) == reference for _, ref in relocs)]
        op, args = code[call]
        require(target_call(obj,section,call,op,args,ends[call],refs[call],
                            builder,{obj.symbols[wots]:'wots'}) == 'wots',
                'builder branches to a different WOTS entry')
        backedge = ('bt' if power else 'jne')
        branch = next(pc for pc in sorted(code) if pc > call and code[pc][0] == backedge)
        head = int(code[branch][1][-1],16)
        require(head in code and head < call and (not power or code[branch][1][0] in ('0', '1', '2')),
                'builder has a different WOTS backedge')
        guard = max(pc for pc,(op,_) in code.items() if pc < head and op.startswith(
            ('bt','bf') if power else ('j',)))
        start = ends[guard]
        require(ends[branch] in code and start <= head < call < branch, 'builder has an invalid loop range')
        heights = sorted({p['hp'] for p in geometry if p['n'] == width})
        parent_cases = []
        alternate = []
        parallel = []
        executed = set()
        for height in heights:
            machine = LeafFill(obj,width,height)
            entry_replay(obj,section,code,ends,refs,start,width,height,1,vec_helper,machine)
            parent = parent_type(obj,width,height,(1 << (height+1))-1)
            entry_cases += 1
            if height >= 4:
                for threads in (2,129,2**(8*obj.pointer)-1):
                    handoff = dispatch if threads <= 129 else None
                    planned = entry_replay(obj,section,code,ends,refs,start,width,height,threads,vec_helper)
                    planned_slots += replay_plan(*planned,obj,section,code,ends,refs,handoff=handoff,claim=claim)
                    plans += 1
                    entry_cases += 1
                    planned = entry_replay(obj,section,code,ends,refs,start,width,height,threads,vec_helper,
                                           initializer=initializer_entry)
                    planned_slots += replay_plan(*planned,obj,section,code,ends,refs,handoff=handoff,claim=claim)
                    plans += 1
                    cold_cases += 1
                # The two ready cases cover the first and saturated effective
                # counts. Exercise the entire interval between them as well.
                clipped = False
                for threads in range(3,(1 << height)//4):
                    planned = entry_replay(obj,section,code,ends,refs,start,width,height,threads,vec_helper)
                    leaves_at_height = 1<<height
                    chunk = max(4,leaves_at_height//(4*threads))
                    handoff = dispatch if not clipped and leaves_at_height%chunk else None
                    clipped |= handoff is not None
                    planned_slots += replay_plan(*planned,obj,section,code,ends,refs,handoff=handoff,claim=claim)
                    plans += 1
                cold_leaf = LeafFill(obj,width,height)
                entry_replay(obj,section,code,ends,refs,start,width,height,1,vec_helper,cold_leaf,
                             initializer=initializer_entry)
                cold_cases += 1
                executed.update(replay(cold_leaf,code,ends,refs,start,head,call,branch))
                cold_parent = parent_type(obj,width,height,(1 << (height+1))-1)
                cold_parent.after_leaf_fill(cold_leaf)
                alternate.append(cold_parent)
                cold_parents += (1 << height)-1
            executed.update(replay(machine,code,ends,refs,start,head,call,branch))
            parent.after_leaf_fill(machine)
            parent_cases.append(parent)
            executions += 1
            leaves += machine.count
        checked, mutations, parent_words = check_parents(obj,width,builder,section,code,ends,refs,branch,
                                                        parent_cases,alternate,parallel)
        copy_cases += len(parallel)
        copy_parents += sum((1<<parent.height)-1 for parent,_ in parallel)
        coverage[builder] = executed | parent_words
        parents += checked
        parent_mutations += mutations
        height = max(heights)
        threads = 2**(8*obj.pointer)-1
        _,pool = entry_replay(obj,section,code,ends,refs,start,width,height,threads,vec_helper)
        if power:
            clamp = next(pc for pc in code if pc >= pool and code[pc] == ('li',['27','4']))
            flag = next(pc for pc in code if pc >= pool and code[pc] == ('li',['8','3']))
            changes = ((clamp,('li',['27','5'])), (flag,('li',['8','0'])))
        else:
            clamp = next(pc for pc in code if pc >= pool and code[pc] == ('movl',['$0x4','%eax']))
            flag = next(pc for pc in code if pc >= pool and code[pc] == ('movl',['$0x3','(%edx)']))
            changes = ((clamp,('movl',['$0x5','%eax'])), (flag,('movl',['$0x0','(%edx)'])))
        for site,instruction in changes:
            changed = dict(code)
            changed[site] = instruction
            planned = entry_replay(obj,section,code,ends,refs,start,width,height,threads,vec_helper)
            try:
                replay_plan(*planned,obj,section,changed,ends,refs)
            except ValueError:
                plan_mutations += 1
            else:
                raise ValueError('native SHAKE builder accepted altered chunk planning')
        cold_call,_ = cold_pool_stub(obj,code,ends,refs,initializer_entry)
        changed = dict(code)
        # Bypass the worker-count load after the cold call.
        retry = ends[cold_call]
        changed[retry] = (code[retry][0],[hex(start)])
        try:
            height = max(heights)
            entry_replay(obj,section,changed,ends,refs,start,width,height,1,vec_helper,
                         LeafFill(obj,width,height),initializer=initializer_entry)
        except ValueError:
            cold_mutations += 1
        else:
            raise ValueError('native SHAKE builder accepted a cold return without reading workers')
        # Reject changes to the allocation inputs and ready-state access.
        if power:
            if width == 16:
                argument = next(pc for pc,(op,args) in code.items()
                                if pc < start and (op,args) == ('addi',['5','31','-1']))
                changed_arg = ('addi',['5','31','-2'])
            else:
                argument = next(pc for pc in code if pc < start and code[pc] == ('li',['4','1']))
                changed_arg = ('li',['4','2'])
            ready = next(pc for pc in code if pc < start and code[pc][0] == 'isync')
            changed_ready = ('nop',[])
        else:
            if width == 16:
                argument = next(pc for pc in code if pc < start and code[pc] == ('leal',['-0x1(%esi)','%eax']))
                changed_arg = ('leal',['-0x2(%esi)','%eax'])
            else:
                argument = next(pc for pc in code if pc < start and code[pc] == ('pushl',['$0x1']))
                changed_arg = ('pushl',['$0x2'])
            ready = next(pc for pc in code if pc < start and code[pc][0] == 'movl'
                         and code[pc][1][0].startswith('0x4(')
                         and any(ref.kind == 'R_386_GOTOFF' for _,ref in refs[pc]))
            changed_ready = ('movl',[code[ready][1][0][3:],'%eax'])
        for site,instruction in ((argument,changed_arg),(ready,changed_ready)):
            changed = dict(code)
            changed[site] = instruction
            try:
                height = max(heights)
                entry_replay(obj,section,changed,ends,refs,start,width,height,1,vec_helper,
                             LeafFill(obj,width,height))
            except ValueError:
                entry_mutations += 1
            else:
                raise ValueError(f'native scalar SHAKE builder accepted an altered entry at {site:#x}')
        # Mutate decoded instructions using their original byte boundaries.
        domain = next(pc for pc,(op,args) in code.items() if head <= pc < call and (
            op == 'stw' and args[1] == '460(1)' if power else
            op == 'movl' and args[0] == '$0x0'))
        op, (src, dest) = code[domain]
        wrong_domain = (op, [('30' if width == 16 else '29') if power else '$0x1', dest])
        copy = next(pc for pc,(op,args) in code.items() if call < pc < branch and (
            op == 'std' and args[1].endswith('(27)') if power else
            op in ('movq','movsd') and '(' in args[1]))
        op, (src, dest) = code[copy]
        offset, base = dest.split('(', 1)
        displaced = int(offset or '0', 0)+1
        wrong_copy = (op, [src, f'{displaced if power else hex(displaced)}({base}'])
        for site, instruction in ((branch, ('bf' if power else 'je', code[branch][1])),
                                  (domain, wrong_domain), (copy, wrong_copy)):
            changed = dict(code)
            changed[site] = instruction
            try:
                replay(LeafFill(obj,width,heights[0]),changed,ends,refs,start,head,call,branch)
            except ValueError:
                rejected += 1
            else:
                raise ValueError(f'native scalar SHAKE builder accepted an altered instruction at {site:#x}')
    require(executions == 6, 'builder leaf replay is missing a supported geometry')
    architecture = 'PowerPC64' if power else 'i686'
    print(f'{architecture}: width-16 zero Vec replay checked {len(vec_helper.outcomes)} constructor calls '
          f'and rejected {vec_mutations} mutations', flush=True)
    print(f'{architecture}: scalar SHAKE builder entry replay checked {entry_cases} allocation and dispatch cases '
          f'and rejected {entry_mutations} mutations', flush=True)
    print(f'{architecture}: chunk planning replay checked {plans} plans and {planned_slots} initialized slots '
          f'and rejected {plan_mutations} mutations', flush=True)
    print(f'{architecture}: ready global-pool dispatch checked {dispatches} handoff cases '
          f'and rejected {dispatch_mutations} mutations', flush=True)
    print(f'{architecture}: checked {missing_cases} missing-slot copy-out continuations through native cleanup '
          f'and rejected {len(dispatch_widths)} changed iterator indices', flush=True)
    print(f'{architecture}: checked {missing_cases//2} oversized-batch copy-out continuations through native cleanup '
          f'and rejected {len(dispatch_widths)} changed bounds operands', flush=True)
    print(f'{architecture}: checked {missing_cases//2} running-cell copy-out continuations through native abort '
          f'and rejected {len(dispatch_widths)} changed panic operands', flush=True)
    print(f'{architecture}: completed chunk copy-out checked {copy_cases} Vec returns through '
          f'{copy_parents} continued parents', flush=True)
    print(f'{architecture}: chunk callback checked {claim_cases} ticket, range and exhaustion cases '
          f'and {claim_allocations} zero Vec calls, {wide_allocations} wide allocations and zero fills, '
          f'{chunk_leaves} WOTS leaves, and rejected {claim_mutations} mutations', flush=True)
    print(f'{architecture}: cold-pool handoff checked {cold_cases} cases and {cold_parents} continued parents '
          f'and rejected {cold_mutations+wrapper_mutations} mutations', flush=True)
    print(f'{architecture}: scalar SHAKE builder fallback replay checked {executions} leaf fills, '
          f'{leaves} leaves, and rejected {rejected} mutations', flush=True)
    print(f'{architecture}: scalar SHAKE builder replay checked {parents} parents and their Vec returns '
          f'and rejected {parent_mutations} mutations', flush=True)
    return coverage
