"""Track the two captured pointers to every 64-bit SHA-2 worker claim."""
import re


def reg(name):
    return ('claim register', name)


def spill(address):
    return ('claim spill', address)


def read(state, base, offset, stack):
    if state.get(reg(base)) == 'capture':
        return {0: 'next', 8: 'queue'}.get(offset)
    return state.get(spill(stack)) if stack is not None else None


def store(state, bounds, size, value):
    if bounds is None:
        return
    low, high = bounds
    for key in list(state):
        if isinstance(key, tuple) and key[0] == 'claim spill':
            if high is None or (low < key[1] + 8 and key[1] < high + size):
                del state[key]
    if value and size == 8 and low == high:
        state[spill(low)] = value


def trim(state):
    stack = state.get('sp')
    for key in list(state):
        if isinstance(key, tuple) and key[0] == 'claim spill':
            if stack is None or not stack <= key[1] <= -8:
                del state[key]


def step(flow, obj, op, args, state, refs):
    update = flow['update']
    if op in ('callq', 'bl'):
        volatile = (['ax', 'cx', 'dx', 'r8', 'r9', 'r10', 'r11'] +
                    ([] if obj.windows else ['si', 'di']))
        for name in ([f'x{i}' for i in range(19)] + ['x30'] if obj.arm else volatile):
            state.pop(reg(name), None)
            state.pop(('index mask',name), None)
        if obj.windows and 'sp' in state:
            store(state, (state['sp'], state['sp']), 32, None)
        return
    if obj.arm:
        if op in ('b', 'ret', 'cmp', 'tst', 'nop') or op.startswith(('b.', 'cb', 'tb')):
            return
        normalize = flow['arm_register']
        if op in ('ldp', 'ldr', 'ldur') or op.startswith('st'):
            pair = op in ('stp', 'ldp')
            regs = args[:2 if pair else 1]
            operand = args[len(regs)]
            base = re.match(r'\[(\w+)', operand)[1]
            mode = re.fullmatch(r'\[\w+(?:, #(-?0x[0-9a-f]+))?\]!?', operand)
            offset = int(mode[1], 0) if mode and mode[1] else 0
            at = flow['shifted'](state, base, offset) if mode else None
            loaded = []
            for name in regs:
                size = (1 if op.endswith('b') else 2 if op.endswith('h') else
                        {'b':1, 'h':2, 's':4, 'w':4, 'd':8, 'x':8, 'q':16}[name[0]])
                if op.startswith('st'):
                    bounds = flow['exact_address'](at) if mode else (0, None) if base in state else None
                    indexed = re.fullmatch(r'\[\w+, (x\d+), lsl #(\d+)\]', operand)
                    if indexed and base in state:
                        maximum = state.get(('index mask', indexed[1]))
                        if maximum is not None:
                            high = state[base] + (maximum << int(indexed[2]))
                            if state.get('sp', 0) <= state[base] and high + size <= 0:
                                bounds = state[base], high
                    store(state, bounds, size, state.get(reg(name)) if name.startswith('x') else None)
                else:
                    value = read(state, base, offset, at) if mode and not refs and name.startswith('x') else None
                    loaded.append((normalize(name), value))
                offset += size
                if at is not None:
                    at += size
            for name, value in loaded:
                update(state, reg(name), value)
                state.pop(('index mask', name), None)
            if operand.endswith('!') or len(args) > len(regs)+1:
                state.pop(reg(base), None)
                state.pop(('index mask', base), None)
            return
        if op.startswith('ldadd'):
            base = re.fullmatch(r'\[(x\d+)\]', args[2])[1]
            store(state, flow['exact_address'](state.get(base)), 8, None)
            state.pop(reg(normalize(args[1])), None)
            state.pop(('index mask', normalize(args[1])), None)
            return
        source = state.get(reg(args[1])) if op == 'mov' and args[0].startswith('x') and not refs else None
        dest = normalize(args[0])
        mask = int(args[2][1:], 0) if op == 'and' and args[2].startswith('#') else None
        update(state, ('index mask', dest), mask)
        update(state, reg(dest), source)
        return
    if op.startswith(('j', 'nop', 'cmp', 'test')) or op in ('lock', 'retq', 'ud2', 'int3'):
        return
    normalize = flow['intel_register']
    source = None
    if op == 'movq' and not refs:
        source = state.get(reg(normalize(args[0])))
        operand = re.fullmatch(r'(-?0x[0-9a-f]+)?\((%\w+)\)', args[0])
        if operand:
            source = read(state, normalize(operand[2]), int(operand[1] or '0', 0),
                          flow['intel_address'](args[0], state))
    if op == 'pushq':
        at = state['sp'] - 8
        store(state, (at, at), 8, state.get(reg(normalize(args[0]))))
    elif op == 'popq':
        update(state, reg(normalize(args[0])), state.get(spill(state['sp'])))
    elif '(' in args[-1]:
        bounds = flow['intel_store_bounds'](args[-1], state)
        if bounds is not None:
            size = flow['INTEL_STORES'].get(op) or flow['INTEL_STORE_SIZE'][op[-1]]
            store(state, bounds, size, source)
        if op == 'xaddq':
            state.pop(reg(normalize(args[0])), None)
    else:
        update(state, reg(normalize(args[-1])), source)


def check(flow, obj, section, code, states):
    pcs = sorted(code)
    next_pc = dict(zip(pcs, pcs[1:]))
    guards = {}
    edges = {}
    incoming = {}
    for pc in states:
        op, args = code[pc]
        end = next_pc.get(pc)
        refs = obj.code_relocations(section, pc, end or pc + 4)
        edges[pc] = flow['successors'](obj, pc, end, op, args, refs)
        for dest in edges[pc]:
            incoming.setdefault(dest, set()).add(pc)
    for i, pc in enumerate(pcs):
        op, args = code[pc]
        state = states.get(pc, {})
        if obj.arm:
            refs = obj.code_relocations(section, pc, pc + 4)
            if op == 'ldadd':
                inc, ticket, address = args
                address = re.fullmatch(r'\[(x\d+)\]', address)[1]
                valid = obj.apple and not refs and inc.startswith('x') and ticket.startswith('x')
            elif op == 'bl' and any(ref.symbol == '__aarch64_ldadd8_relax' for _, ref in refs):
                (at, ref), = refs
                address, inc, ticket = 'x1', 'x0', 'x0'
                valid = (not obj.apple and at == pc - obj.sections[section].address and
                         ref.kind == 'R_AARCH64_CALL26' and not ref.addend and obj.word(section, at, 4) == 0x94000000)
            else:
                continue
            valid = valid and state.get(('immediate', inc)) == 1 and state.get(reg(address)) == 'next'
            (load, operands), comparison, branch = (code[p] for p in pcs[i+1:i+4])
            length, field = operands
            queue = re.fullmatch(r'\[(x\d+), #0x10\]', field)
            valid = (valid and load == 'ldr' and length.startswith('x') and length != ticket and queue
                     and states[pcs[i+1]].get(reg(queue[1])) == 'queue'
                     and comparison == ('cmp', [ticket, length]) and branch[0] == 'b.hs')
            first, last = i, i+3
        elif op == 'xaddq':
            old, mem = args
            base = re.fullmatch(r'\((%\w+)\)', mem)[1]
            name = flow['intel_register']
            valid = (code[pcs[i-1]] == ('lock', []) and state.get(reg(name(base))) == 'next'
                     and state.get(('immediate', name(old))) == 1)
            j = i+1
            if code[pcs[j]][0] == 'movq':
                dest = code[pcs[j]][1][-1]
                valid = valid and name(dest) is not None and name(dest) != name(old)
                j += 1
            comparison, operands = code[pcs[j]]
            queue = re.fullmatch(r'0x10\((%\w+)\)', operands[0])
            branch = code[pcs[j+1]]
            valid = (valid and comparison == 'cmpq' and queue and operands[1] == old
                     and states[pcs[j]].get(reg(name(queue[1]))) == 'queue' and branch[0] == 'jae')
            first, last = i-1, j+1
        else:
            continue
        if not valid:
            raise ValueError(f'SHA-2 worker claim at {pc:#x} changes the counter, increment, or queue bound')
        for j in range(first, last+1):
            current = pcs[j]
            if ((j > first and incoming.get(current) != {pcs[j-1]}) or
                    (code[current][0] != 'bl' and obj.code_relocations(section, current, pcs[j+1]))):
                raise ValueError('native SHA-2 ticket comparison admits a bypass or relocation')
        guards[pcs[last]] = int(branch[1][0], 16)
    if len(guards) != 2 or len(set(guards.values())) != 1:
        raise ValueError('entry and recurrent SHA-2 claims must share the checked exhausted epilogue')
    pending = [pcs[0]]
    reached = set()
    while pending:
        pc = pending.pop()
        if pc in reached:
            continue
        reached.add(pc)
        if code[pc][0] in ('ret', 'retq'):
            raise ValueError('native SHA-2 callback returns without an exhausted claim')
        pending.extend(dest for dest in edges[pc] if dest != guards.get(pc))
