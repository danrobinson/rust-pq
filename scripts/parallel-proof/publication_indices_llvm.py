"""Check the FORS sibling index passed to each packed SHAKE node lane."""

import re


REG = r'%[\w.-]+'
OPERAND = rf'(?:{REG}|\d+|splat \(i32 \d+\))'
VECTOR = r'<(\d+) x i(32|64)>'
ARGUMENT = rf'(ptr|i32|i64) (?:.* )?({REG}|\d+)'


def arguments(params):
    normalized = re.sub(r'\b(?:captures|range|dereferenceable)\([^)]*\)', '', params)
    operands = [re.fullmatch(ARGUMENT, arg.strip()) for arg in normalized.split(',')]
    if any(operand is None for operand in operands):
        raise ValueError('unrecognized packed FORS call argument')
    return tuple(operand.groups() for operand in operands)


def call_arguments(line):
    return arguments(line.split('(', 1)[1].rsplit(')', 1)[0])


def expression(flow, value, lane=None):
    """Project a scalar or vector operation onto the selected lane."""
    if value.isdigit():
        return int(value)
    splat = re.fullmatch(r'splat \(i32 (\d+)\)', value)
    if splat:
        return int(splat[1])
    rhs = flow.defs.get(value, '')
    if lane is not None:
        insert = re.fullmatch(rf'insertelement {VECTOR} ({REG}|poison), i\2 ({REG}), i64 (\d+)', rhs)
        if insert:
            return (expression(flow, insert[4]) if int(insert[5]) == lane
                    else expression(flow, insert[3], lane))
        shuffle = re.fullmatch(
            rf'shufflevector {VECTOR} ({REG}), <\1 x i\2> ({REG}|poison), '
            r'<\d+ x i32> (zeroinitializer|<i32 \d+(?:, i32 \d+)*>)', rhs)
        if shuffle:
            indices = re.findall(r'i32 (\d+)', shuffle[5])
            index = int(indices[lane]) if indices else 0
            count = int(shuffle[1])
            operand = shuffle[3] if index < count else shuffle[4]
            return expression(flow, operand, index % count)
        trunc = re.fullmatch(rf'trunc <([48]) x i64> ({REG}) to <\1 x i32>', rhs)
        if trunc:
            return ('trunc', expression(flow, trunc[2], lane))
    else:
        trunc = re.fullmatch(rf'trunc(?: nuw)? i64 ({REG}) to i32', rhs)
        if trunc:
            return ('trunc', trunc[1])
    kind = 'i32' if lane is None else '<(?:4|8) x i32>'
    op = re.fullmatch(rf'(add|shl|lshr|xor|and) {kind} ({OPERAND}), ({OPERAND})', rhs)
    if op:
        return op[1], expression(flow, op[2], lane), expression(flow, op[3], lane)
    if lane is not None:
        raise ValueError(f'unrecognized packed FORS vector lane: {value} = {rhs}')
    return value


def digit_bound(flow, digit, tree, length, vector):
    block, _ = flow.location[digit]
    pending = [block]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if not flow.parents[name]:
            raise ValueError(f'packed FORS digit can be read without its bound for {tree}')
        for parent in flow.parents[name]:
            branch = re.fullmatch(rf'br i1 ({REG}), label %([\w.-]+), label %([\w.-]+)',
                                  flow.blocks[parent][-1])
            if branch and branch[2] == name:
                check = re.fullmatch(rf'icmp (?:samesign )?ult i64 {re.escape(tree)}, ({REG})',
                                     flow.defs.get(branch[1], ''))
                if check and (check[1] == length if vector is None
                              else flow.field(check[1], 'i64') == (vector, 16)):
                    continue
            pending.append(parent)


def clipped_tree(flow, tree, first, lane, active, job):
    if not lane:
        if tree != first:
            raise ValueError('packed FORS lane zero uses a different first tree')
        return
    operands = flow.expect(rf'add nuw nsw i64 ({REG}), ({REG})', flow.defs.get(tree, ''),
                           'packed FORS clipped tree').groups()
    if first not in operands:
        raise ValueError('packed FORS lane uses a different first tree')
    left, right = operands
    clip = right if left == first else left
    if lane == 1:
        compare = flow.expect(rf'zext i1 ({REG}) to i64', flow.defs[clip],
                              'packed FORS lane-one clip')[1]
        decrement = flow.expect(rf'icmp ne i64 ({REG}), 0', flow.defs[compare],
                                'packed FORS lane-one comparison')[1]
    else:
        decrement = flow.expect(rf'(?:tail )?call i64 @llvm\.umin\.i64\(i64 ({REG}), i64 {lane}\)',
                                flow.defs[clip], 'packed FORS lane clip')[1]
    count = flow.expect(rf'add i64 ({REG}), -1', flow.defs[decrement],
                        'packed FORS last active lane')[1]
    if job is not None:
        flow.read_field(count, 'i64', job, 16)
    elif count != active:
        raise ValueError('packed FORS clip uses a different active count')


def node_index(flow, index, lane, first, height, active, job, params, data, length):
    if not isinstance(index, tuple) or index[0] != 'xor' or index[2] != 1:
        raise ValueError('packed FORS node index must flip the low bit')
    shifted = index[1]
    if not isinstance(shifted, tuple) or shifted[0] != 'lshr' or shifted[2] != ('and', expression(flow, height), 31):
        raise ValueError(f'packed FORS node index uses a different height shift: {shifted!r}, {height}')
    leaf_index(flow, shifted[1], lane, first, active, job, params, data, length)


def leaf_index(flow, leaf, lane, first, active=None, job=None, params=None, data=None, length=None):
    if not isinstance(leaf, tuple) or leaf[0] != 'add':
        raise ValueError('packed FORS leaf index is missing the digit addition')
    offset, digit = leaf[1:]
    if isinstance(digit, tuple):
        offset, digit = digit, offset
    if (not isinstance(offset, tuple) or offset[0] != 'shl'
            or not isinstance(offset[1], tuple) or offset[1][0] != 'trunc'
            or not isinstance(offset[2], tuple) or offset[2][0] != 'and' or offset[2][2] != 31
            or not isinstance(digit, str)):
        raise ValueError('packed FORS leaf index uses a different tree shift')
    tree = offset[1][1]
    depth = offset[2][1]
    clipped_tree(flow, tree, first, lane, active, job)
    addr = flow.load_address(digit, 'i32')
    digits = flow.expect(
        rf'getelementptr inbounds nuw \[4 x i8\], ptr ({REG}), i64 {re.escape(tree)}',
        flow.defs.get(addr, ''), 'packed FORS digit address')[1]
    vector = None
    if job is not None:
        vector, byte = flow.field(digits, 'ptr')
        if byte != 8:
            raise ValueError('packed FORS digit pointer does not use the vector data field')
        flow.read_field(vector, 'ptr', '%_1', 56)
        params, _ = flow.field(depth, 'i32')
        flow.read_field(params, 'ptr', '%_1', 48)
    elif digits != data:
        raise ValueError('packed FORS helper reads a different digit slice')
    flow.read_field(depth, 'i32', params, 28)
    digit_bound(flow, digit, tree, length, vector)


def check_lane(flow, producer, lane, lanes, first, height, active=None, job=None,
               params=None, data=None, length=None):
    block, before, line = producer
    args = call_arguments(line)
    if args[-2][0] != 'ptr' or args[-1] != ('i32', height):
        raise ValueError('packed FORS node call has a different index argument or height')
    root, byte = flow.pointer(args[-2][1])
    if byte != 0 or flow.allocation(root) != lanes * 4:
        raise ValueError('packed FORS index array has a different lane extent')
    start = lane * 4
    for _, _, store in flow.last_stores(root, start, start + 4, block, before):
        write = flow.expect(rf'store (i32|<[48] x i32>) ({REG}), ptr ({REG}), align (?:4|16)', store,
                            'packed FORS index array store')
        count = int(write[1][1]) if write[1].startswith('<') else 1
        base, offset = flow.pointer(write[3])
        if (base != root or offset is None or offset < 0 or offset % 4
                or not offset <= start < offset + count * 4 or offset + count * 4 > lanes * 4):
            raise ValueError('packed FORS index store has a different lane extent')
        index = expression(flow, write[2], (start - offset) // 4 if count > 1 else None)
        node_index(flow, index, lane, first, height, active, job, params, data, length)


def check_group_call(flow, line, first, height, job):
    args = call_arguments(line)
    if tuple(kind for kind, _ in args) != ('ptr', 'ptr', 'ptr', 'i64', 'i64', 'i64', 'i32', 'ptr', 'ptr', 'ptr'):
        raise ValueError('packed FORS group helper has a different argument layout')
    _, params, data, length, tree, active, h, *_ = (name for _, name in args)
    if (tree, h) != (first, height):
        raise ValueError('packed FORS group helper uses a different tree or height')
    flow.read_field(params, 'ptr', '%_1', 48)
    vector, byte = flow.field(data, 'ptr')
    if byte != 8:
        raise ValueError('packed FORS group call does not use the digit vector data field')
    flow.read_field(vector, 'ptr', '%_1', 56)
    flow.read_field(length, 'i64', vector, 16)
    flow.read_field(active, 'i64', job, 16)


def check_node_context(flow, producer, copy):
    block, before, line = producer
    args = call_arguments(line)
    operands = args[-3:] if 'fors_group_level' in line else args[1:-2]
    *secret, seed, address = operands
    if len(secret) == 1 and secret[0][0] == 'ptr':
        flow.read_field(secret[0][1], 'ptr', '%_1', 24)
    elif flow.width == 16 and tuple(kind for kind, _ in secret) == ('i64', 'i64'):
        for offset, (_, word) in enumerate(secret):
            base, at = flow.load(word, 'i64')
            if at != offset * 8:
                raise ValueError('packed FORS node reads a different secret seed word')
            flow.read_field(base, 'ptr', '%_1', 24)
    else:
        raise ValueError('packed FORS node secret seed argument layout changed')
    if seed[0] != 'ptr' or address[0] != 'ptr':
        raise ValueError('packed FORS node public seed or address argument layout changed')
    flow.read_field(seed[1], 'ptr', '%_1', 32)
    root, offset = flow.pointer(address[1])
    if root not in flow.defs or not flow.defs[root].startswith('alloca '):
        flow.read_field(address[1], 'ptr', '%_1', 64)
        return
    if offset != 0 or flow.allocation(root) != 32:
        raise ValueError('packed FORS node copied address has a different extent')
    for _, _, line in flow.last_stores(root, 0, 32, block, before):
        move = flow.expect(copy, line, 'packed FORS node address copy')
        if flow.pointer(move[2]) != (root, 0) or int(move[4]) != 32:
            raise ValueError('packed FORS node copied address has a different extent')
        flow.read_field(move[3], 'ptr', '%_1', 64)


def check_secret_address(flow, producer, address, lane, lanes, first, job):
    root, byte = flow.pointer(address)
    if byte != 0 or flow.allocation(root) != lanes * 32:
        raise ValueError('packed FORS address array has a different lane extent')
    block, before, _ = producer
    fields = ((0, 'i64', None), (8, 'i32', None), (12, 'i32', '6'),
              (16, 'i32', None), (20, 'i32', '0'), (24, 'i32', None))
    for offset, kind, constant in fields:
        byte = lane * 32 + offset
        for _, _, line in flow.last_stores(root, byte, byte + int(kind[1:]) // 8, block, before):
            value, destination = flow.expect(
                rf'store {kind} ({REG}|\d+), ptr ({REG}), align (?:4|8)', line,
                'packed FORS address field store').groups()
            if flow.pointer(destination) != (root, byte):
                raise ValueError('packed FORS address field is stored at a different offset')
            if constant is not None:
                if value != constant:
                    raise ValueError('packed FORS address uses a different domain or height word')
            elif offset == 24:
                leaf_index(flow, expression(flow, value), lane, first, job=job)
            else:
                base, at = flow.field(value, kind)
                if at != offset:
                    raise ValueError('packed FORS address uses a different context field')
                flow.read_field(base, 'ptr', '%_1', 64)


def check_secret_call(flow, producer, lane, lanes, first, job, copy):
    block, before, line = producer
    args = call_arguments(line)
    if '4simd12fors_secrets' in line:
        output, sk, seed, address, indices = args
        for (kind, value), byte in ((sk, 24), (seed, 32), (address, 64)):
            if kind != 'ptr':
                raise ValueError('packed FORS secret helper has a different capture layout')
            flow.read_field(value, 'ptr', '%_1', byte)
        root, byte = flow.pointer(indices[1])
        if output[0] != 'ptr' or indices[0] != 'ptr' or byte != 0 or flow.allocation(root) != lanes * 4:
            raise ValueError('packed FORS secret index array has a different lane extent')
        start = lane * 4
        for _, _, store in flow.last_stores(root, start, start + 4, block, before):
            value, dest = flow.expect(rf'store i32 ({REG}), ptr ({REG}), align 4', store,
                                      'packed FORS secret index store').groups()
            if flow.pointer(dest) != (root, start):
                raise ValueError('packed FORS secret index is stored to a different lane')
            leaf_index(flow, expression(flow, value), lane, first, job=job)
    else:
        if '4simd5short' not in line or tuple(kind for kind, _ in args) != ('ptr',) * 4:
            raise ValueError('unrecognized packed FORS short hash call')
        _, seed, address, values = (value for _, value in args)
        flow.read_field(seed, 'ptr', '%_1', 32)
        check_secret_address(flow, producer, address, lane, lanes, first, job)
        root, byte = flow.pointer(values)
        if byte != 0 or flow.allocation(root) != lanes * flow.width:
            raise ValueError('packed FORS secret array has a different lane extent')
        start = lane * flow.width
        for _, _, store in flow.last_stores(root, start, start + flow.width, block, before):
            move = flow.expect(copy, store, 'packed FORS secret lane copy')
            if flow.pointer(move[2]) != (root, start) or int(move[4]) != flow.width:
                raise ValueError('packed FORS secret copy writes a different lane')
            flow.read_field(move[3], 'ptr', '%_1', 24)


def check_secret_state(flow, permutes, root, lane, lanes, first, job):
    stride = lanes * 8
    secret_start = flow.width // 8 + 4
    secret_end = secret_start + flow.width // 8
    for block, before, _ in permutes:
        headers = set()
        for word in range(25):
            start = word * stride + lane * 8
            for header_block, pos, line in flow.last_stores(root, start, start + 8, block, before):
                if secret_start <= word < secret_end:
                    size, value, dest = flow.expect(
                        rf'store (i64|<4 x i64>) ({REG}), ptr ({REG}), align 8', line,
                        'packed FORS state secret word store').groups()
                    base, byte = flow.pointer(dest)
                    extent = 8 if size == 'i64' else 32
                    if base != root or byte is None or byte % 8 or not byte <= start < byte + extent:
                        raise ValueError('packed FORS state secret word uses a different lane')
                    if size != 'i64':
                        value = expression(flow, value, (start - byte) // 8)
                    capture, offset = flow.load(value, 'i64')
                    if offset != (word - secret_start) * 8:
                        raise ValueError(f'packed FORS state secret word uses a different seed offset: {value} at {offset} for row {word}')
                    flow.read_field(capture, 'ptr', '%_1', 24)
                else:
                    headers.add((header_block, pos, line))
        if len(headers) != 1:
            raise ValueError('packed FORS state uses several reaching header writes')
        header, = headers
        line = header[2]
        if not re.match(rf'(?:tail )?call fastcc void @[\w.]*4simd6headerKj{flow.width:x}_', line):
            raise ValueError('packed FORS state has a different header producer')
        state, seed, address, size = call_arguments(line)
        if state != ('ptr', root) or size != ('i64', str(2 * flow.width + 32)):
            raise ValueError('packed FORS state header uses a different output or padding size')
        if seed[0] != 'ptr' or address[0] != 'ptr':
            raise ValueError('packed FORS state header has a different capture layout')
        flow.read_field(seed[1], 'ptr', '%_1', 32)
        check_secret_address(flow, header, address[1], lane, lanes, first, job)
