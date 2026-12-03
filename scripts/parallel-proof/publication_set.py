"""Bind cached publication to the linked OnceLock initializer and payload copy."""

import re
import runpy
from pathlib import Path


REG = r'%[\w.]+'
SYMBOL = r'[\w.]+'
PAYLOAD = runpy.run_path(str(Path(__file__).with_name('publication_payload_llvm.py')))
PAYLOAD_FLOW = PAYLOAD['PayloadFlow']
INDICES = PAYLOAD['INDICES']
BATCH_REPLAY = runpy.run_path(str(Path(__file__).with_name('publication_header_llvm.py')))
NODE_REPLAY = runpy.run_path(str(Path(__file__).with_name('publication_nodes_llvm.py')))['check_nodes']


def one(pattern, source, description):
    matches = list(re.finditer(pattern, source, re.M))
    if len(matches) != 1:
        raise ValueError(f'expected one {description}, found {len(matches)}')
    return matches[0]


def blocks_of(body):
    labels = re.split(r'(?m)^([\w.-]+):[^\n]*\n', body)
    return dict(zip(labels[1::2], labels[2::2]))


def check_ticket_exits(body, target):
    size = 4 if target.startswith('i686-') else 8
    word = f'i{size * 8}'
    blocks = blocks_of(body)
    entry = blocks['start']

    def field(base, offset):
        if offset:
            base = one(rf'^  ({REG}) = getelementptr inbounds nuw i8, ptr {re.escape(base)}, '
                       rf'{word} {offset}$', entry, 'queue field address')[1]
        return base

    def load_ptr(address):
        return one(rf'^  ({REG}) = load ptr, ptr {re.escape(address)}, align {size},',
                   entry, 'captured pointer')[1]

    counter = load_ptr('%_1')
    queue = load_ptr(field('%_1', size))
    length = field(queue, 2 * size)
    pattern = re.compile(
        rf'^  ({REG}) = atomicrmw add ptr {re.escape(counter)}, {word} 1 monotonic, align {size}\n'
        rf'  ({REG}) = load {word}, ptr {re.escape(length)}, align {size}[^\n]*\n'
        rf'  ({REG}) = icmp ult {word} \1, \2\n'
        rf'  br i1 \3, label %([\w.-]+), label %([\w.-]+)\s*$', re.M)
    returns = {name for name, block in blocks.items() if re.search(r'^  ret ', block, re.M)}
    exit_block, = returns
    if blocks[exit_block].strip() != 'ret void':
        raise ValueError('ticket exhaustion exit has additional effects')
    claims = set()
    for name, block in blocks.items():
        branch = pattern.search(block)
        if branch:
            if branch[5] != exit_block or branch[4] == exit_block:
                raise ValueError('ticket exhaustion takes the wrong branch')
            claims.add(name)
        elif re.search(rf'\blabel %{re.escape(exit_block)}\b', block):
            raise ValueError('worker returns without checking an exhausted ticket')
    if 'start' not in claims or len(claims) != 2 or body.count('atomicrmw add ') != 2:
        raise ValueError('expected initial and repeated claims on the captured counter')


def check_callers(body, setter, target, width, family):
    apple = target.endswith('apple-darwin')
    word = 'i32' if target.startswith('i686-') else 'i64'
    alignment = 8 if apple else 4
    flag_offset = 0 if apple and width == 24 else width
    scalar, zero = ('ptr', 'null') if apple else ('i32', '0')
    blocks = blocks_of(body)
    call = re.compile(rf'\b(?:call|invoke) fastcc void @{re.escape(setter)}\('
                      rf'ptr noundef nonnull align {alignment} ({REG}), ptr noundef nonnull ({REG})\)')
    sites = 0
    payload = PAYLOAD_FLOW(blocks,target,width)
    for name, block in blocks.items():
        if not re.search(rf'\b(?:call|invoke) [^\n]*@{re.escape(setter)}\(', block):
            continue
        slot, option = one(call.pattern, block, 'cached setter call and arguments').groups()
        (entry_name,entry), = [(label,code) for label,code in blocks.items()
                               if re.search(rf'\blabel %{re.escape(name)}\b(?![.\w])',code)]
        flag = slot
        if flag_offset:
            flag = one(rf'^\s*({REG}) = getelementptr inbounds nuw i8, ptr {re.escape(slot)}, {word} {flag_offset}\b',
                       entry, 'cached setter flag position')[1]
        load = one(rf'^\s*({REG}) = load atomic {scalar}, ptr {re.escape(flag)} acquire, align {alignment}\b',
                   entry, 'cached setter flag acquire')[1]
        complete = one(rf'^\s*({REG}) = icmp eq {scalar} {re.escape(load)}, {zero}\b',
                       entry, 'cached setter complete test')[1]
        guard = one(rf'^\s*br i1 {re.escape(complete)}, label %{SYMBOL}, label %{re.escape(name)}\b',
                    entry, 'cached setter incomplete branch')
        tag = one(rf'^\s*store i8 1, ptr {re.escape(option)}, align (?:1|4)\b', entry, 'cached setter Some tag')
        if tag.end() >= guard.start():
            raise ValueError('cached setter can run before its value is marked present')
        payload.check(option,entry_name,name,family,setter,slot)
        sites += 1
    payload.finish()
    return sites


def arguments(caller, functions, family, digest, target, native_callers=None):
    body = functions[caller]
    worker_pattern = rf'\b(?:call|invoke) [^\n@]*@({SYMBOL}{family}13sign_parallelKj{digest}_E{SYMBOL})\('
    callbacks = set(re.findall(worker_pattern, body))
    if len(callbacks) != 1:
        raise ValueError('cached signer did not call one width-specific worker callback')
    worker = callbacks.pop()
    callback = functions[worker]
    size = 4 if target.startswith('i686-') else 8
    uses = [line.strip().split(', !', 1)[0] for line in body.splitlines()
            if re.search(r'%next\.i\b', line)]
    if uses != [
        f'%next.i = alloca [{size} x i8], align {size}',
        'call void @llvm.lifetime.start.p0(ptr nonnull %next.i)',
        f'store i{8*size} 0, ptr %next.i, align {size}',
        f'store ptr %next.i, ptr %fill.i, align {size}',
        'call void @llvm.lifetime.end.p0(ptr nonnull %next.i)',
    ]:
        raise ValueError('cached counter initialization or closure capture changed')
    check_ticket_exits(callback, target)
    try:
        check_ticket_exits(callback.replace(' 1 monotonic,', ' 0 monotonic,', 1), target)
    except ValueError:
        pass
    else:
        raise ValueError('ticket checker accepted a stalled counter')
    setter_pattern = rf'\b(?:call|invoke) [^\n@]*@({SYMBOL}8OnceLockAhj\w+_E10initialize{SYMBOL})\('
    setters = set(re.findall(setter_pattern, callback))
    inline_setters = set(re.findall(setter_pattern, body))
    if len(setters) != 1 or not inline_setters <= setters:
        raise ValueError('cached setter does not use the same OnceLock initializer on all emitted paths')
    setter = setters.pop()
    if f'8OnceLockAhj{digest}_E10initialize' not in setter:
        raise ValueError('cached worker selected an initializer of the wrong width')
    for name in (worker, caller):
        sites = check_callers(functions[name], setter, target, int(digest, 16),family)
        if native_callers is not None:
            native_callers[name] = setter,sites
    return setter


def initializer(body, target, width):
    apple = target.endswith('apple-darwin')
    pointer = 4 if target.startswith('i686-') else 8
    word = f'i{pointer * 8}'
    state = 8 if apple else 4
    flag_offset, payload_offset = (0, 8) if apple and width == 24 else (width, 0)
    scalar, zero = ('ptr', 'null') if apple else ('i32', '0')
    backend = 'queue' if apple else 'futex'

    def gep(base, offset):
        return one(rf'^\s*({REG}) = getelementptr inbounds nuw i8, ptr {base}, {word} {offset}\b',
                   body, 'initializer offset')[1]

    flag = gep('%self', flag_offset) if flag_offset else '%self'
    payload = gep('%self', payload_offset) if payload_offset else '%self'
    load = one(rf'^\s*({REG}) = load atomic {scalar}, ptr {re.escape(flag)} acquire, align {state}\b',
               body, 'initializer acquire load')[1]
    complete = one(rf'^\s*({REG}) = icmp eq {scalar} {re.escape(load)}, {zero}\b',
                   body, 'initializer completion test')[1]
    route = one(rf'^\s*br i1 {re.escape(complete)}, label %({SYMBOL}), label %({SYMBOL})',
                body, 'initializer branch')
    option = one(rf'^\s*store ptr %f, ptr ({REG}), align {pointer}\b', body, 'option capture')[1]
    dest = gep(re.escape(option), pointer)
    one(rf'^\s*store ptr {re.escape(payload)}, ptr {re.escape(dest)}, align {pointer}\b',
        body, 'payload capture')
    closure = one(rf'^\s*store ptr {re.escape(option)}, ptr ({REG}), align {pointer}\b', body, 'closure capture')[1]
    call = one(rf'\bcall void @({SYMBOL}4once5{backend}{SYMBOL}4Once4call)\('
               rf'ptr noundef nonnull align {state} {re.escape(flag)}, i1 noundef zeroext true, '
               rf'ptr noundef nonnull {re.escape(closure)}, ptr [^\n]* @(vtable\.\d+),', body, 'Once backend call')
    blocks = blocks_of(body)
    if call[0] not in blocks[route[2]] or not re.search(r'(?m)^\s*ret void$', blocks[route[1]]):
        raise ValueError('initializer did not separate the complete shortcut and backend call')
    if re.findall(rf'label %({SYMBOL})', blocks[route[2]]) != [route[1]]:
        raise ValueError('normal Once backend return does not reach the initializer exit')
    return call.groups()


def check_copy(body, target, width):
    pointer = 4 if target.startswith('i686-') else 8
    word = f'i{pointer * 8}'

    def load(base, kind, align):
        return one(rf'^\s*({REG}) = load {kind}, ptr {re.escape(base)}, align {align}\b',
                   body, 'setter capture read')[1]

    def gep(base, offset):
        return one(rf'^\s*({REG}) = getelementptr inbounds nuw i8, ptr {re.escape(base)}, {word} {offset}\b',
                   body, 'setter offset')[1]

    env = load('%_1', 'ptr', pointer)
    option = load(env, 'ptr', pointer)
    tag = load(option, 'i8', 1)
    source = gep(option, 1)
    field = gep(env, pointer)
    if pointer == 4:
        captured = load(field, 'i64', 4)
        low = one(rf'^\s*({REG}) = trunc i64 {re.escape(captured)} to i32$', body, 'i686 payload low word')[1]
        dest = one(rf'^\s*({REG}) = inttoptr i32 {re.escape(low)} to ptr$', body, 'i686 payload pointer')[1]
    else:
        dest = load(field, 'ptr', pointer)
    copy = one(rf'^\s*tail call void @llvm\.memmove\.p0\.p0\.{word}\('
               rf'ptr noundef nonnull align 1 dereferenceable\({width}\) {re.escape(dest)}, '
               rf'ptr noundef nonnull align 1 dereferenceable\({width}\) {re.escape(source)}, {word} {width}, i1 false\)',
               body, 'setter payload copy')[0]
    null = one(rf'^\s*({REG}) = icmp eq ptr {re.escape(option)}, null$', body, 'setter closure check')[1]
    some = one(rf'^\s*({REG}) = trunc nuw i8 {re.escape(tag)} to i1$', body, 'setter option check')[1]
    start = one(rf'^\s*br i1 {re.escape(null)}, label %({SYMBOL}), label %({SYMBOL})', body, 'closure branch')
    present = one(rf'^\s*br i1 {re.escape(some)}, label %({SYMBOL}), label %({SYMBOL})', body, 'payload branch')
    blocks = blocks_of(body)
    if (start[0] not in blocks['start'] or present[0] not in blocks[start[2]]
            or copy not in blocks[present[1]]
            or not re.search(r'(?m)^\s*ret void$', blocks[present[1]])
            or len(re.findall(r'(?m)^\s*ret void$', body)) != 1):
        raise ValueError('Once callback must copy the owned payload before returning')
    for rejected in (start[1], present[2]):
        if 'core6option13unwrap_failed' not in blocks[rejected] or not blocks[rejected].strip().endswith('unreachable'):
            raise ValueError('absent Once callback or value can return normally')
    stores = re.findall(rf'(?m)^\s*(store [^\n]+)', body)
    if len(stores) != 2 or set(stores) != {f'store ptr null, ptr {env}, align {pointer}', f'store i8 0, ptr {option}, align 1'}:
        raise ValueError('unexpected store in the Once callback')
    calls = re.findall(r'(?m)^\s*(?:tail )?(?:call|invoke) [^\n]+', body)
    expected = (r'@llvm\.assume\(', r'@llvm\.memmove\.p0\.p0\.i(?:32|64)\(',
                r'@[\w.]*core6option13unwrap_failed\(')
    if (len(calls) != 4 or [sum(bool(re.search(pattern, call)) for call in calls) for pattern in expected] != [1, 1, 2]
            or re.search(r'(?m)^\s*%[\w.]+ = (?:atomicrmw|cmpxchg) ', body)):
        raise ValueError('unexpected call or atomic modification in the Once callback')


def check(llvm, functions, setter, target, width, callbacks=None, initializers=None):
    strip = lambda source: re.sub(r', ![^\n]+', '', source)
    backend, table = initializer(strip(functions[setter]), target, width)
    vtable = one(rf'^@{re.escape(table)} = [^\n]+', llvm, 'selected Once callback vtable')[0]
    pointer = 4 if target.startswith('i686-') else 8
    byte_order = 'big' if target.startswith('powerpc64-') else 'little'
    header = b''.join(i.to_bytes(pointer, byte_order) for i in (0, pointer, pointer))
    encoded = ''.join(f'\\{byte:02X}' for byte in header)
    if f'[{3 * pointer} x i8] c"{encoded}"' not in vtable:
        raise ValueError('Once callback vtable has an unexpected size, alignment, or destructor')
    fn_once, fn_mut = re.findall(rf'ptr @({SYMBOL})', vtable)
    if 'call_once6vtable' not in fn_once or 'call_once_force' not in fn_mut:
        raise ValueError('Once callback slots do not identify the two expected calling conventions')
    for member in (fn_once, fn_mut):
        header = one(rf'^define [^\n]* @{re.escape(member)}\(([^\n]+)', llvm, 'Once callback prototype')[1]
        state = one(rf'{REG}, ptr nofree nonnull readnone align [48] captures\(none\) ({REG})\)',
                    header, 'untouched OnceState input')[1]
        body = strip(functions[member])
        if re.search(rf'{re.escape(state)}(?![\w.])', body):
            raise ValueError('Once callback uses the supplied completion state')
        check_copy(body, target, width)
        if callbacks is not None:
            callbacks[member] = width
    if initializers is not None:
        initializers[setter] = (width, backend, (fn_once, fn_mut))
    return backend


def check_packed_helpers(llvm, functions, target):
    marker = r'4simd16fors_group_levelKj(10|18|20)_'
    names = set(re.findall(rf'\b(?:call|invoke) [^\n@]*@([\w.]*{marker}[\w.]*)\(', llvm))
    for name, width in sorted(names):
        header = one(rf'^define [^\n@]*@{re.escape(name)}\(([^\n]*)\) unnamed_addr',
                     llvm, 'packed FORS group helper body')
        args = INDICES['arguments'](header[1])
        if tuple(kind for kind, _ in args) != ('ptr', 'ptr', 'ptr', 'i64', 'i64', 'i64',
                                              'i32', 'ptr', 'ptr', 'ptr'):
            raise ValueError('packed FORS group helper has a different signature')
        output, params, digits, length, first, active, height, sk, seed, adrs = (
            name for _, name in args)
        body = functions[name]
        blocks = blocks_of(body)
        entry = re.split(r'(?m)^[\w.-]+:[^\n]*\n', body, maxsplit=1)[0]
        if entry.strip():
            blocks['<implicit entry>'] = entry
        flow = PAYLOAD_FLOW(blocks, target, int(width, 16))
        (producer,) = [(block, pos, line)
                       for block, lines in flow.blocks.items() for pos, line in enumerate(lines)
                       if re.match(rf'(?:tail )?call fastcc void @[\w.]*4simd10fors_nodesKj{width}_', line)]
        operands = INDICES['call_arguments'](producer[2])
        if operands[:4] != tuple(('ptr', value) for value in (output, sk, seed, adrs)):
            raise ValueError('packed FORS helper does not forward its node output or context')
        block, pos, _ = producer
        index = operands[-2][1]
        if flow.blocks[block][pos + 1:] != (f'call void @llvm.lifetime.end.p0(ptr nonnull {index})',
                                             'ret void'):
            raise ValueError('packed FORS helper has a different node return path')
        for name, lines in flow.blocks.items():
            if name != block and 'ret void' in lines:
                raise ValueError('packed FORS helper can return without producing its node')
        for lane in range(8):
            INDICES['check_lane'](flow, producer, lane, 8, first, height,
                                  active=active, params=params, data=digits, length=length)


def check_packed_headers(llvm, functions, target):
    marker = r'9shake_ops4simd6headerKj(10|18|20)_'
    matched = {name: int(match[1], 16) for name in functions if (match := re.search(marker, name))}
    lanes = 3 if target == 'aarch64-unknown-linux-gnu' else 8
    packed = target.startswith(('aarch64-', 'x86_64-'))
    if sorted(matched.values()) != ([16, 24, 32] if packed else []):
        raise ValueError(f'{target}: packed SHAKE header definitions changed')
    if packed and not re.search(r'^target datalayout = "e-', llvm, re.M):
        raise ValueError(f'{target}: packed SHAKE header requires little-endian LLVM')
    call = rf'\b(?:call|invoke) ([^\n@]*) @([\w.]*{marker}[\w.]*)\(([^\n]*)\)'
    seen = {name: set() for name in matched}
    for convention, name, _, params in re.findall(call, llvm):
        if convention != 'fastcc void' or name not in seen:
            raise ValueError('packed SHAKE header call convention or target changed')
        operands = INDICES['arguments'](params)
        if tuple(kind for kind, _ in operands) != ('ptr', 'ptr', 'ptr', 'i64'):
            raise ValueError('packed SHAKE header call argument types changed')
        seen[name].add(operands[-1][1])
    for name, width in matched.items():
        if seen[name] != {str(count * width + 32) for count in (1, 2, 3)}:
            raise ValueError(f'{target}: packed SHAKE header call sizes changed')
        signature = one(rf'^define [^\n@]*@{re.escape(name)}\(([^\n]*)\) unnamed_addr',
                        llvm, 'packed SHAKE header definition')
        # Output initialization and input range are LLVM attributes, not operands.
        params = re.sub(r'initializes\(\([^)]*\)\)', '', signature[1])
        args = INDICES['arguments'](params)
        if tuple(kind for kind, _ in args) != ('ptr', 'ptr', 'ptr', 'i64'):
            raise ValueError('packed SHAKE header signature changed')
        flow = PAYLOAD_FLOW(blocks_of(functions[name]), target, width)
        BATCH_REPLAY['check_header'](flow.blocks, tuple(reg for _, reg in args), width, lanes)
    return {width: name for name, width in matched.items()}


def check_packed_hashes(llvm, functions, target, headers):
    marker = r'9shake_ops4simd(5short|4pair|12fors_secrets)Kj(10|18|20)_'
    matched = {name: (match[1], int(match[2], 16)) for name in functions
               if (match := re.search(marker, name))}
    x86 = target.startswith('x86_64-')
    apple_arm = target == 'aarch64-apple-darwin'
    expected = {(role, width) for role in ('5short', '4pair') for width in (16, 24, 32)} if x86 or apple_arm else set()
    if apple_arm:
        expected.add(('12fors_secrets', 16))
    if set(matched.values()) != expected or len(matched) != len(expected):
        raise ValueError(f'{target}: packed SHAKE hash definitions changed')
    if not matched:
        return
    called = {name for name, _, _ in re.findall(
        rf'\b(?:call|invoke) [^\n@]*@([\w.]*{marker}[\w.]*)\(', llvm)}
    if called != set(matched):
        raise ValueError(f'{target}: packed SHAKE helper calls do not resolve to the checked bodies')
    probe = None
    if x86:
        storage = one(r'^@([\w.]*6sha2563x8610has_avx5127STORAGE) = local_unnamed_addr '
                      r'global \[1 x i8\] c"\\FF", align 1', llvm, 'AVX-512 flag storage')[1]
        (initializer,) = [name for name in functions if name.endswith('6sha2563x8610has_avx5128init_get10init_inner')]
        check_cache = runpy.run_path(str(Path(__file__).parents[1] / 'check-x86-feature-probe.py'))['check_cache']
        check_cache(llvm, target, initializer[1:], storage[1:])
        one(r'^  (%[\w.]+) = zext i1 (%[\w.]+) to i8\n'
                     rf'  store atomic i8 \1, ptr @{re.escape(storage)} monotonic, align 1\n'
                     r'  ret i1 \2$', functions[initializer], 'AVX-512 result and cached Boolean')
        probe = (storage, initializer)
    backend = '6avx512' if x86 else '4sha3'
    (permutation,) = [name for name in functions if f'8shake2568parallel{backend}7permute' in name]
    for name, (mangled_role, width) in matched.items():
        role = re.sub(r'^\d+', '', mangled_role)
        signature = one(rf'^define [^\n@]*@{re.escape(name)}\(([^\n]*)\) unnamed_addr',
                        llvm, 'packed SHAKE hash definition')
        params = re.sub(r'initializes\(\([^)]*\)\)', '', signature[1])
        args = INDICES['arguments'](params)
        if tuple(kind for kind, _ in args) != ('ptr',) * (4 if role == 'short' else 5):
            raise ValueError('packed SHAKE hash signature changed')
        flow = PAYLOAD_FLOW(blocks_of(functions[name]), target, width)
        BATCH_REPLAY['check_hash'](flow.blocks, tuple(reg for _, reg in args), width,
                                   role, headers[width], permutation, probe)



def check_packed_nodes(llvm, functions, target, headers):
    if not headers:
        return
    lanes = 3 if target == 'aarch64-unknown-linux-gnu' else 8
    if lanes == 3:
        (permute,) = [name for name in functions if '8shake2568parallel5mixed7permute' in name]
    marker = r'9shake_ops4simd10fors_nodesKj(10|18|20)_'
    calls = set(re.findall(rf'\b(?:call|invoke) [^\n@]*@([\w.]*{marker}[\w.]*)\(', llvm))
    if len(calls) != 3 or set(width for _, width in calls) != {'10', '18', '20'}:
        raise ValueError(f'{target}: packed FORS node calls changed')
    for node, suffix in sorted(calls):
        width = int(suffix, 16)
        header = headers[width]
        symbols = {node: 'node'}
        if lanes == 3:
            symbols.update({header: 'header', permute: 'permute'})
        else:
            for marker, role in (('5short', 'short'), ('4pair', 'pair'), ('12fors_secrets', 'fors_secrets')):
                symbols.update({name: role for name in functions
                                if f'9shake_ops4simd{marker}Kj{width:x}_' in name})
        signature = one(rf'^define [^\n@]*@{re.escape(node)}\(([^\n]*)\) unnamed_addr',
                        llvm, 'packed FORS node definition')
        params = re.sub(r'initializes\(\([^)]*\)\)', '', signature[1])
        args = INDICES['arguments'](params)
        secret = ('i64', 'i64') if lanes == 3 and width == 16 else ('ptr',)
        if tuple(kind for kind, _ in args) != ('ptr', *secret, 'ptr', 'ptr', 'ptr', 'i32'):
            raise ValueError('packed FORS node signature changed')
        flow = PAYLOAD_FLOW(blocks_of(functions[node]), target, width)
        NODE_REPLAY(flow.blocks, tuple(reg for _, reg in args), width, lanes, symbols)
