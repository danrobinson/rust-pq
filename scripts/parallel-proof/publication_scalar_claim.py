"""Bind the scalar worker's native claims and bounds to its captured queue."""

import re
import runpy
from pathlib import Path


XMSS = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))
FORS = runpy.run_path(str(Path(__file__).with_name('publication_scalar_fors.py')))


def register_key(register):
    return ('queue-register', register)


def spill_key(address):
    return ('queue-spill', address)


def load(state, register, offset, address, word):
    provenance = state.get(register_key(register))
    if provenance == 'capture':
        return {i * word: name for i, name in enumerate(
            ('next', 'queue', 'layers', 'secret seed', 'public seed', 'xmss cells',
             'digit vector', 'params', 'FORS address', 'FORS stride', 'FORS cells'))}.get(offset)
    if address is not None:
        return state.get(spill_key(address))


def invalidate_spills(state, bounds, size, word):
    if bounds is not None:
        lo, hi = bounds
        for key in list(state):
            if isinstance(key, tuple) and key[0] == 'queue-spill':
                if lo < key[1] + word and (hi is None or key[1] < hi + size):
                    del state[key]


def intel_step(flow, nxt, op, args, state, refs):
    reg = flow['intel_register']
    if op == 'calll':
        if args != [hex(nxt)] or refs:
            for name in ('ax', 'cx', 'dx'):
                state.pop(register_key(name), None)
        else:
            sp = state['sp'] - 4
            invalidate_spills(state, (sp, sp), 4, 4)
            state[spill_key(sp)] = ('local return', nxt)
        return
    if op.startswith(('j', 'nop', 'cmp', 'test')) or op in ('lock', 'retl', 'ud2', 'int3'):
        return
    source = None
    if op == 'popl':
        source = state.get(spill_key(state['sp']))
    if op == 'addl' and len(refs) == 1 and args[0].startswith('$'):
        at, ref = refs[0]
        saved = state.get(register_key(reg(args[1])))
        if (ref.kind == 'R_386_GOTPC' and ref.symbol == '_GLOBAL_OFFSET_TABLE_'
                and isinstance(saved, tuple) and saved[0] == 'local return'
                and int(args[0][1:], 0) == at-saved[1]):
            source = 'GOT'
    if op == 'movl' and not refs:
        source = state.get(register_key(reg(args[0])))
        match = re.fullmatch(r'(-?0x[0-9a-f]+)?\((%\w+)\)', args[0])
        if match:
            source = load(state, reg(match[2]), int(match[1] or '0', 0),
                          flow['intel_address'](args[0], state), 4)
    if op == 'pushl':
        sp = state['sp'] - 4
        invalidate_spills(state, (sp, sp), 4, 4)
    elif '(' in args[-1]:
        bounds = flow['intel_store_bounds'](args[-1], state)
        if bounds is not None:
            size = flow['INTEL_STORES'].get(op) or flow['INTEL_STORE_SIZE'][op[-1]]
            invalidate_spills(state, bounds, size, 4)
            if source is not None and bounds[0] == bounds[1] and size == 4:
                state[spill_key(bounds[0])] = source
    dest = reg(args[0] if op == 'xaddl' else args[-1])
    if op != 'pushl' and dest is not None:
        flow['update'](state, register_key(dest), source)


def power_step(flow, nxt, op, args, state, refs):
    if op == 'bl':
        for name in ('0', *(str(i) for i in range(3, 13))):
            state.pop(register_key(name), None)
        return
    if op.startswith('st') and op != 'stdcx.':
        size = {'std': 8, 'stdu': 8, 'stw': 4, 'stb': 1, 'sth': 2, 'stdx': 8, 'stvx': 16}[op]
        bounds = flow['power_store_range'](op, args, state)
        invalidate_spills(state, bounds, size, 8)
        if op == 'std' and bounds is not None and bounds[0] == bounds[1]:
            source = state.get(register_key(args[0]))
            if source is not None:
                state[spill_key(bounds[0])] = source
        if op == 'stdu':
            state.pop(register_key(re.fullmatch(r'-?\d+\((\d+)\)', args[1])[1]), None)
        return
    if op.startswith(('b', 'cmp', 'mt', 'v', 'lv')) or op in ('stdcx.', 'isync', 'nop', 'lwsync'):
        return
    source = None
    if op == 'ld' and not refs:
        disp, base = re.fullmatch(r'(-?\d+)\((\d+)\)', args[1]).groups()
        source = load(state, base, int(disp), flow['power_address'](args[1], state), 8)
    elif op == 'mr':
        source = state.get(register_key(args[1]))
    flow['update'](state, register_key(args[0]), source)
    if op in ('ldux', 'lwzux'):
        state.pop(register_key(args[1]), None)


def trim(state, stack, word):
    for key in list(state):
        if isinstance(key, tuple) and key[0] == 'queue-spill':
            if stack is None or not stack <= key[1] <= -word:
                del state[key]


def check(obj, section, code, states, successors, width, setters, *, shake=True):
    power = obj.order == 'big'
    pc_list = sorted(code)
    claims = [i for i, pc in enumerate(pc_list) if code[pc][0] == ('ldarx' if power else 'xaddl')]
    if len(claims) != 2:
        raise ValueError('scalar worker must have an entry and recurrent native claim')

    def require(condition, message):
        if not condition:
            raise ValueError(f'native scalar worker {message}')

    def instructions(start, count):
        pcs = pc_list[start:start+count+1]
        require(len(pcs) == count+1 and all(not obj.code_relocations(section, a, b)
                                           for a, b in zip(pcs, pcs[1:])),
                'has a relocation in the claim or its local dispatch')
        return [code[pc] for pc in pcs[:-1]]

    def exhaust_from(pc):
        # The only normal out-of-range continuation is the stack-frame epilogue.
        seen = set()
        while pc in code and pc not in seen:
            seen.add(pc)
            op, args = code[pc]
            stop = following.get(pc, pc + (4 if power else 1))
            require(not obj.code_relocations(section, pc, stop), 'has a relocated exit instruction')
            if op == ('blr' if power else 'retl') and not args:
                require(states[pc].get('1' if power else 'sp') == 0,
                        'does not restore the frame pointer at the exhausted return')
                return
            if power:
                if op == 'b':
                    pc = int(args[0], 16)
                    continue
                if op in ('ld', 'lwz') and args[0] != '1' and re.fullmatch(r'\d+\(1\)', args[1]):
                    pass
                elif op == 'lvx' and args[1:] == ['1', '3']:
                    pass
                elif op == 'addi' and args[:2] == ['1', '1'] and int(args[2]) > 0:
                    pass
                elif not (op in ('mtlr', 'mtocrf') or op == 'li' and args[0] == '3'):
                    break
            elif op != 'popl' and not (op == 'addl' and args[0].startswith('$') and args[1] == '%esp'):
                break
            pc = following[pc]
        raise ValueError('native scalar exhausted claim does not go directly to the frame exit')

    following = dict(zip(pc_list, pc_list[1:]))
    dispatches = []
    guard_ends = []
    for index, site in enumerate(claims):
        pc = pc_list[site]
        state = states.get(pc, {})
        if power:
            reservation, increment, store, retry = instructions(site, 4)
            ticket, zero, counter = reservation[1]
            require(zero == '0' and state.get(register_key(counter)) == 'next', 'reserves the wrong counter')
            new = increment[1][0]
            require(increment == ('addi', [new, ticket, '1']) and new not in ('0', ticket, counter)
                    and store == ('stdcx.', [new, '0', counter])
                    and retry == ('bf-', ['2', hex(pc)]), 'does not retry a single relaxed increment')
            start = site + 4
            if index and code[pc_list[start+1]][0] != 'cmpld':
                reload, = instructions(start, 1)
                require(reload[0] == 'ld' and reload[1][0] != ticket, 'changes the queue reload')
                start += 1
            load_length, compare, branch = instructions(start, 3)
            dest, operand = load_length[1]
            queue = re.fullmatch(r'16\((\d+)\)', operand)
            cond = branch[0]
            require(load_length[0] == 'ld' and queue is not None and dest != ticket
                    and states[pc_list[start]].get(register_key(queue[1])) == 'queue'
                    and compare == ('cmpld', [ticket, dest]) and cond in ('bt', 'bf') and branch[1][0] == '0',
                    'does not compare the claimed ticket to the captured queue length')
            exhausted = pc_list[start+3] if cond == 'bt' else int(branch[1][1], 16)
            dispatch = int(branch[1][1], 16) if cond == 'bt' else pc_list[start+3]
            dispatches.append((dispatch, ticket, queue[1], pc_list[start+2]))
        else:
            lock, atomic = instructions(site-1, 2)
            ticket, address = atomic[1]
            counter = re.fullmatch(r'\(%(e\w+)\)', address)
            name = ticket.removeprefix('%e')
            require(lock == ('lock', []) and counter is not None
                    and state.get(register_key(counter[1][1:])) == 'next'
                    and state.get(('immediate', name)) == 1, 'does not lock-increment the captured counter by one')
            start = site + 1
            if index and code[pc_list[start]][0] == 'movl':
                reload, = instructions(start, 1)
                require(reload[0] == 'movl' and reload[1][-1] != ticket, 'changes the queue reload')
                start += 1
            compare, branch = instructions(start, 2)
            length, observed = compare[1]
            queue = re.fullmatch(r'0x8\((%e\w+)\)', length)
            require(compare[0] == 'cmpl' and queue is not None and observed == ticket
                    and states[pc_list[start]].get(register_key(queue[1][2:])) == 'queue'
                    and branch[0] == 'jae', 'does not compare the claimed ticket to the captured queue length')
            exhausted = int(branch[1][0], 16)
            dispatches.append((pc_list[start+2], ticket, queue[1], pc_list[start+1]))
        guard_ends.append(start + (3 if power else 2))
        exhaust_from(exhausted)

    first, first_ticket, _, predecessor = dispatches[0]
    dispatch, next_ticket, queue, backedge = dispatches[1]
    require(first_ticket == next_ticket, 'uses different entry and recurrent ticket registers')
    incoming = {}
    edges = {}
    for pc in states:
        op, args = code[pc]
        nxt = following.get(pc)
        refs = obj.code_relocations(section, pc, nxt or pc + (4 if power else 1))
        edges[pc] = successors(obj, pc, nxt, op, args, refs)
        for dest in edges[pc]:
            incoming.setdefault(dest, set()).add(pc)
    for index, site in enumerate(claims):
        claim_start = site if power else site - 1
        end = guard_ends[index]
        for i in range(claim_start + 1, end):
            require(incoming.get(pc_list[i]) == {pc_list[i-1]},
                    'can enter the middle of a guarded claim')

    if not shake:
        return

    # The claim guards must be the only ways to enter this local row decoder.
    seen = set()
    while first != dispatch:
        require(first not in seen and incoming.get(first) == {predecessor},
                'can bypass entry-ticket routing')
        seen.add(first)
        op, args = code[first]
        nxt = following[first]
        require(not obj.code_relocations(section, first, nxt), 'has a relocated capture spill')
        if power:
            safe = (op in ('ld', 'addi', 'li') and args[0] not in (first_ticket, '1')
                    or op == 'std' and re.fullmatch(r'\d+\(1\)', args[1])
                    or op == 'vxor')
        else:
            safe = op == 'movl' and args[-1] not in (first_ticket, '%esp') or op == 'jmp'
            if op == 'jmp':
                nxt = int(args[0], 16)
        require(safe, 'alters the claimed ticket before decoding its job')
        predecessor, first = first, nxt
    require(incoming.get(dispatch) == {predecessor, backedge},
            'can load a job without passing one of the ticket bounds')
    queue_reg = queue if power else queue[2:]
    require(states[dispatch].get(register_key(queue_reg)) == 'queue',
            'does not decode from the captured queue')
    start = pc_list.index(dispatch)
    decoder_size = 11 if power else 9
    for i in range(start+1, start+decoder_size):
        require(incoming.get(pc_list[i]) == {pc_list[i-1]},
                'can enter the middle of the job decoder')
    if power:
        data, scale, tag = instructions(start, 3)
        base = data[1][0]
        require(data == ('ld', [base, f'8({queue})']) and base != next_ticket
                and scale == ('mulli', [next_ticket, next_ticket, '24'])
                and tag == ('lwzux', [next_ticket, base, next_ticket]),
                'does not read the discriminant at 24 times the ticket')
        field, test, other, xmss, compare = instructions(start+3, 5)
        require(field[0] == other[0] == 'ld' and field[1][1] == f'8({base})'
                and other[1][1] == f'16({base})'
                and len({field[1][0], other[1][0], base, next_ticket}) == 4
                and test == ('cmplwi', [next_ticket, '0']) and xmss[0] == 'bt' and xmss[1][0] == '2',
                'tests a different job discriminator or payload')
        active = other[1][0]
        if compare == ('cmplwi', ['1', next_ticket, '1']):
            active_test, small, empty = instructions(start+8, 3)
            level = pc_list[start+11]
            small_pc = int(small[1][-1], 16)
            require(small[0] == 'bf' and small[1][0] == '6'
                    and instructions(pc_list.index(small_pc), 1)[0] == empty,
                    'uses different small and level branch conditions')
            small_pc = following[small_pc]
        else:
            small, active_test, empty = instructions(start+8, 3)
            level = pc_list[start+11]
            small_pc = int(small[1][-1], 16)
            require(compare == ('cmplwi', [next_ticket, '1']) and small[0] == 'bf' and small[1][0] == '2',
                    'tests a different FORS discriminator')
            require(instructions(pc_list.index(small_pc), 2) == [active_test, empty],
                    'uses different small and level active counts')
            small_pc = following[following[small_pc]]
        require(active_test == ('cmpldi', [active, '0']) and empty[0] == 'bt' and empty[1][0] == '2',
                'does not test the FORS active count from this ticket')
    else:
        data, scale, tag = instructions(start, 3)
        base = data[1][1]
        require(data == ('movl', [f'0x4({queue})', base]) and base != next_ticket
                and scale == ('shll', ['$0x4', next_ticket])
                and tag[0] == 'movl' and tag[1][0] == f'({base},{next_ticket})',
                'does not read the discriminant at 16 times the ticket')
        field_and_pointer = instructions(start+3, 2)
        ptr, = [args[1] for op, args in field_and_pointer
                if op == 'leal' and args[0] == f'({base},{next_ticket})']
        first, = [args[1] for op, args in field_and_pointer
                  if op == 'movl' and args[0] == f'0x4({base},{next_ticket})']
        disc = tag[1][1]
        require(len({disc, ptr, first}) == 3 and all(
            args[1] not in (base, next_ticket) for _, args in field_and_pointer[:1]),
                'loses the ticket row during job decoding')
        test, xmss, compare, small = instructions(start+5, 4)
        require(test == ('testl', [disc, disc]) and xmss[0] == 'je'
                and compare == ('cmpl', ['$0x1', disc]) and small[0] == 'jne',
                'tests different job discriminants')

        def active_route(begin):
            load, test = instructions(pc_list.index(begin), 2)
            active = load[1][1]
            require(load == ('movl', [f'0x8({ptr})', active]) and test == ('testl', [active, active]),
                    'does not test active lanes from the selected job')
            branch_pc = following[following[begin]]
            if code[branch_pc][0] == 'movl':
                _, args = code[branch_pc]
                require(args[0] == active and re.fullmatch(r'0x[0-9a-f]+\(%esp\)', args[1]),
                        'has an unexpected active-lane spill')
                branch_pc = following[branch_pc]
            require(code[branch_pc][0] == 'je', 'takes a different nonempty-ticket branch')
            require(active != ptr, 'discards the job pointer while loading the active count')
            return following[branch_pc], active[2:]

        level, active = active_route(pc_list[start+9])
        small_pc, small_active = active_route(int(small[1][-1], 16))

    def first_producer(entry, marker):
        visiting = set()
        outcomes = {}
        producers_found = set()

        def reaches_producer(pc):
            require(pc not in visiting, 'can loop before its producer')
            if pc in outcomes:
                return outcomes[pc]
            op, args = code[pc]
            require(op not in ('retl', 'blr', 'xaddl', 'ldarx'),
                    'can skip a valid ticket before its producer')
            successors = edges[pc]
            if op == ('bl' if power else 'calll'):
                nxt = following.get(pc, pc + (4 if power else 5))
                ((at, ref),) = obj.code_relocations(section, pc, nxt)
                if power:
                    require(at == pc and ref.kind == 'R_PPC64_REL24'
                            and obj.word(section, pc, 4) == 0x48000001,
                            'uses a different PowerPC producer call encoding')
                    if ref.symbol == '.opd':
                        names = [name for name, location in obj.symbols.items()
                                 if location == (obj.symbols['.opd'][0], ref.addend)]
                    else:
                        names = [ref.symbol] if ref.addend == 0 else []
                else:
                    require(at == pc + 1 and nxt == pc + 5
                            and ref.kind in ('R_386_PC32', 'R_386_PLT32') and not ref.addend
                            and obj.word(section, pc, 1) == 0xe8
                            and obj.word(section, at, 4, signed=True) == -4,
                            'uses a different i686 producer call encoding')
                    names = [ref.symbol]
                producers = [name.removeprefix('.text.') for name in names
                             if marker in name and name.startswith(('_R', '.text._R'))]
                if producers:
                    (name,) = producers
                    body = '.text.' + name
                    require(body in obj.symbols and name in obj.symbols, 'selects an undefined producer')
                    if power:
                        opd, entry_offset = obj.symbols[name]
                        desc = obj.relocations[opd]
                        targets = [(r.kind, r.symbol, r.addend) for r in desc.get(entry_offset, ())]
                        toc = [(r.kind, r.addend) for r in desc.get(entry_offset+8, ())]
                        require(opd == obj.symbols['.opd'][0]
                                and targets == [('R_PPC64_ADDR64', body, 0)]
                                and toc == [('R_PPC64_TOC', 0)],
                                'selects a different ELFv1 producer entry or TOC')
                    else:
                        require(obj.symbols[name] == obj.symbols[body],
                                'selects a different i686 producer entry')
                    outcomes[pc] = True
                    producers_found.add(pc)
                    return True
                if any('4core9panicking18panic_bounds_check' in name for name in names):
                    require(not successors, 'can return from its bounds panic')
                    return False
                require(marker == '6Sponge6absorb' and names == ['memset'],
                        'branches to a different ticket producer')
            require(successors, 'ends before its ticket producer')
            visiting.add(pc)
            outcomes[pc] = any([reaches_producer(dest) for dest in successors])
            visiting.remove(pc)
            return outcomes[pc]

        require(reaches_producer(entry), 'does not reach its ticket producer')
        return producers_found

    xmss_entry = int(xmss[1][-1], 16)
    xmss_calls = first_producer(xmss_entry, f'9shake_ops9xmss_nodeKj{width:x}_')
    level_calls = first_producer(level, f'9shake_ops18fors_node_portableKj{width:x}_')
    first_absorbs = first_producer(small_pc, '6Sponge6absorb')
    layer = field[1][0] if power else first[2:]
    row = base if power else ptr[2:]
    slot = other[1][0] if power else None
    XMSS['check'](obj, section, code, states[xmss_entry], xmss_entry, width, xmss_calls,
                  setters, pc_list[claims[1]], layer, row, slot)
    FORS['check'](obj, section, code, states[level], level, width, level_calls,
                  setters, pc_list[claims[1]], layer, row, active)
    small_entry = small_pc if power else int(small[1][-1], 16)
    FORS['check_small'](obj, section, code, states, small_entry, width, first_absorbs,
                                     layer, row, active if power else small_active,
                                     level_calls, setters, pc_list[claims[1]])
