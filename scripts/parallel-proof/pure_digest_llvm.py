"""Bind cached signing digests to their callers and output fields."""

from pathlib import Path
import re
import runpy


REG = r'%[\w.-]+'
LABEL = r'[\w.-]+'
CHECK_FRAME = runpy.run_path(str(Path(__file__).with_name('pure_frame_llvm.py')))['check']


def one(values, description):
    if len(values) != 1:
        raise ValueError(f'expected one {description}, found {len(values)}')
    return values[0]


def normalized(code):
    return '\n'.join(line.split(', !', 1)[0] for line in code.splitlines()
                     if not line.lstrip().startswith(';'))


def calls(blocks, pattern):
    found = []
    for block, code in blocks.items():
        for match in re.finditer(
                rf'(?m)^\s*(?:{REG} = )?(?:tail )?(?:call|invoke) [^\n@]*@(\w*{pattern}\w*)\(([^\n]*)\)(?: #\d+)?$',
                code):
            fields = re.sub(r'\b(?:captures|range|dereferenceable|sret)\([^)]*\)', '', match[2])
            operands = tuple(arg.strip().rsplit(' ', 1)[-1] for arg in fields.split(','))
            found.append((block, match[1], operands))
    return found


class Function:
    def __init__(self, body, word):
        parts = re.split(rf'(?m)^({LABEL}):[^\n]*\n', body)
        self.blocks = {block: normalized(code) for block, code in zip(parts[1::2], parts[2::2])}
        self.word = word
        self.align = 4 if word == 'i32' else 8
        self.defs = dict(re.findall(rf'(?m)^\s*({REG}) = ([^\n]+)', normalized(body)))

    def address(self, value, base, offset):
        return (value == base if offset == 0 else self.defs.get(value) ==
                f'getelementptr inbounds nuw i8, ptr {base}, {self.word} {offset}')

    def read(self, value, ty, base, offset):
        load = re.fullmatch(rf'load {ty}, ptr ({REG}), align {self.align}', self.defs.get(value, ''))
        return load is not None and self.address(load[1], base, offset)

    def copies(self, code, source, dest, size):
        return re.search(
            rf'@llvm\.memcpy\.p0\.p0\.{self.word}\(ptr [^,]* {re.escape(dest)}, ptr [^,]* {re.escape(source)}, '
            rf'{self.word} {size}, i1 false\)', code)

    def owner(self, value):
        return one([block for block, code in self.blocks.items() if
                    re.search(rf'(?m)^\s*{re.escape(value)} = ', code)], 'definition block')

    def exits(self, block, choice=None):
        code = self.blocks[block]
        if split := re.search(rf'(?m)^\s*br i1 ({REG}), label %({LABEL}), label %({LABEL})', code):
            if choice and split[1] in choice:
                return [split[2 if choice[split[1]] else 3]]
            return [split[2], split[3]]
        if jump := re.search(rf'(?m)^\s*br label %({LABEL})', code):
            return [jump[1]]
        if normal := re.search(rf'\bto label %({LABEL}) unwind label', code):
            return [normal[1]]
        if re.search(r'(?m)^\s*(?:ret |resume |unreachable\b)', code):
            return []
        if switch := re.search(r'(?ms)^\s*switch .*?^\s*\]', code):
            return re.findall(rf'label %({LABEL})', switch[0])
        raise ValueError(f'unsupported control flow in digest block {block}')

    def reachable(self, start, choice=None, omit=None):
        seen = set()
        pending = [start]
        while pending:
            block = pending.pop()
            if block not in seen and block != omit:
                seen.add(block)
                pending.extend(self.exits(block, choice))
        return seen


def check_public(fn, width, digest_names, signer_names, m_offset, *, pure=True):
    producer_calls = calls(fn.blocks, '11pure_digestKj' if pure else '15internal_digestKj')
    if not pure and digest_names[0] is None:
        _, _, (result, *_) = one(producer_calls, 'internal SHAKE digest call')
        made, size, prf, seed, root = check_sha2_internal(fn, width, result,
                                                         m_offset=m_offset)
        producer_calls.append((made, None, (result, size, prf, seed, root, '%addrnd', '%m.0', '%m.1')))
    consumer_calls = calls(fn.blocks, '16sign_from_digestKj')
    producers = {symbol: (block, args) for block, symbol, args in producer_calls}
    consumers = {symbol: (block, args) for block, symbol, args in consumer_calls}
    if (len(producer_calls) != 2 or len(consumer_calls) != 2 or
            set(producers) != set(digest_names) or set(consumers) != set(signer_names)):
        raise ValueError('cache signer must select both width-specific digest producers and signature workers')
    a = fn.align
    w = fn.word
    result = producers[digest_names[0]][1][0]
    if not fn.defs.get(result, '').startswith(f'alloca [{width + 3*a} x i8], align {a}'):
        raise ValueError('digest must use the live randomizer and Vec result')
    def family_split(sites):
        return one([match for code in fn.blocks.values()
                    if (match := re.search(rf'(?m)^\s*br i1 ({REG}), label %({LABEL}), label %({LABEL})', code))
                    and set(match.groups()[1:]) == {block for block, _ in sites.values()}], 'family selection')

    selection, dispatch = family_split(producers), family_split(consumers)
    family_offset = width + (36 if a == 4 else 64)
    for test in (selection[1], dispatch[1]):
        bit = re.fullmatch(rf'trunc nuw i8 ({REG}) to i1', fn.defs.get(test, ''))
        load = bit and re.fullmatch(rf'load i8, ptr ({REG}), align {a}', fn.defs.get(bit[1], ''))
        if not load or not fn.address(load[1], '%self', family_offset):
            raise ValueError('family must be read from the probed cache discriminant')
    accepted = 'start'
    context = ()
    if pure:
        ctx_bound = one([reg for reg, rhs in fn.defs.items()
                         if re.fullmatch(rf'icmp (?:samesign )?ugt {w} %ctx\.1, 255', rhs)],
                        'pure context bound')
        if not re.search(rf'br i1 {re.escape(ctx_bound)}, label', fn.blocks['start']):
            raise ValueError('pure signer must enforce the byte-sized context bound')
        rejected, accepted = fn.exits('start')
        if fn.reachable(rejected) & {block for block, _ in (*producers.values(), *consumers.values())}:
            raise ValueError('oversized context reaches a pure digest or signer call')
        context = ('%ctx.0', '%ctx.1')

    for i, (digest_name, sign_name) in enumerate(zip(digest_names, signer_names)):
        made, args = producers[digest_name]
        used, final = consumers[sign_name]
        if (args[0] != result or not fn.read(args[1], w, '%p', m_offset)
                or args[5:] != ('%addrnd', *context, '%m.0', '%m.1')):
            raise ValueError('digest must receive Params.m, randomness and original input slices')
        if any(not fn.address(reg, '%sk.0', offset) for reg, offset in zip(args[2:5], (width, 2*width, 3*width))):
            raise ValueError('digest must use the three corresponding secret-key blocks')
        if (final[1] != '%p' or final[4] != result or not fn.read(final[5], 'ptr', result, width+a)
                or not fn.read(final[6], w, result, width+2*a)):
            raise ValueError('signer must consume the generated randomizer and digest Vec view')
        branch = {selection[1]: i == 1, dispatch[1]: i == 1}
        for raw, argument in zip(('%sk.0', args[3]), final[2:4]):
            if raw != argument and not any(
                    (copy := fn.copies(code, raw, argument, width))
                    and used not in fn.reachable(accepted, branch, omit=block)
                    and (block != used or copy.start() < code.index('@'+sign_name))
                    for block, code in fn.blocks.items()):
                raise ValueError('digest and signer must use the same public seed and the signing key block')
        arm = 3 if i == 0 else 2
        if (selection[arm] != made or dispatch[arm] != used
                or used not in fn.reachable(accepted, branch)
                or used in fn.reachable(accepted, branch, omit=made)
                or consumers[signer_names[1-i]][0] in fn.reachable(accepted, branch)):
            raise ValueError('the digest producer and consumer must use the same family branch')
        for field in final[5:7]:
            loaded = fn.owner(field)
            if (loaded == made or loaded in fn.reachable(accepted, branch, omit=made)
                    or used in fn.reachable(accepted, branch, omit=loaded)):
                raise ValueError('the signer must load its digest view after the selected producer returns')


def check_sha2(fn, n, width, size, frame_symbol):
    split = one([reg for reg, body in fn.defs.items()
                 if re.fullmatch(rf'icmp (?:samesign )?ult {fn.word} %m\.1, 1024', body)], 'SHA-2 mode selection')
    if not re.search(rf'br i1 {re.escape(split)}, label', fn.blocks['start']):
        raise ValueError('SHA-2 pure digest must branch on message length')
    short, long = fn.exits('start')
    context = ('%ctx.0', '%ctx.1', '%m.0', '%m.1')
    long_code = fn.blocks[long]
    _, prf_call, (r, *inputs) = one(calls({long: long_code}, f'7message10randomizerKj{width}_'), 'long randomizer')
    _, hash_call, (out, *digest) = one(calls({long: long_code}, f'7message6digestKj{width}_'), 'long message digest')
    copied = fn.copies(long_code, r, '%_0', n)
    if (tuple(inputs) != ('%sk_prf', '%addrnd', *context)
            or tuple(digest) != (size, r, '%pk_seed', '%pk_root', *context)
            or not fn.address(out, '%_0', n) or not copied
            or not long_code.index('@'+prf_call) < long_code.index('@'+hash_call) < copied.start()):
        raise ValueError('streaming SHA-2 output must use its own randomizer and the original context and message')
    _, frame_call, (framed, *source) = one(calls({short: fn.blocks[short]}, '17with_pure_context'), 'short framing call')
    _, _, (r, prf, rnd, ptr, length) = one(calls({short: fn.blocks[short]}, f'4hash7prf_msgKj{width}_'), 'short randomizer')
    [after_prf] = fn.exits(short)
    _, _, (out, *digest) = one(calls({after_prf: fn.blocks[after_prf]}, f'4hash5h_msgKj{width}_'), 'short message digest')
    [after_hmsg] = fn.exits(after_prf)
    moves = fn.blocks[after_hmsg]
    [field] = [reg for reg in fn.defs if fn.address(reg, '%_0', n) and f'{reg} = ' in moves]
    if (frame_call != frame_symbol or tuple(source) != ('%m.0', '%m.1', '%ctx.0', '%ctx.1')
            or (prf, rnd) != ('%sk_prf', '%addrnd') or not fn.read(ptr, 'ptr', framed, fn.align)
            or not fn.read(length, fn.word, framed, 2*fn.align)
            or tuple(digest) != (size, r, '%pk_seed', '%pk_root', ptr, length)
            or not fn.copies(moves, r, '%_0', n) or not fn.copies(moves, out, field, 3*fn.align)):
        raise ValueError('short SHA-2 output must use the same framed message for randomizer and digest')


def check_sha2_internal(fn, n, result, *, size=None, m_offset=None):
    width = f'{n:x}'
    made, prf_call, (r, prf, rnd, *source) = one(
        calls(fn.blocks, f'4hash7prf_msgKj{width}_'), 'internal SHA-2 randomizer')
    used, hash_call, (out, length, randomizer, seed, root, *message) = one(
        calls(fn.blocks, f'4hash5h_msgKj{width}_'), 'internal SHA-2 message digest')
    code = fn.blocks[made]
    copied = fn.copies(code, r, result, n)
    terminator = re.search(r'(?m)^\s*ret void\s*$' if size is not None
                           else rf'(?m)^\s*br label %{LABEL}\s*$', code)
    if (made != used or rnd != '%addrnd' or source != ['%m.0', '%m.1'] or message != source
            or randomizer != r or not fn.address(out, result, n) or not copied or not terminator
            or not code.index('@'+prf_call) < code.index('@'+hash_call) < copied.start() < terminator.start()):
        raise ValueError('internal SHA-2 must hash the unframed message and return its randomizer and digest')
    if size is not None:
        if (length, prf, seed, root) != (size, '%sk_prf', '%pk_seed', '%pk_root') or list(fn.blocks) != ['start']:
            raise ValueError('outlined SHA-2 must use the supplied key blocks and digest length')
    elif not fn.read(length, fn.word, '%p', m_offset):
        raise ValueError('inlined SHA-2 must read the digest length from Params.m')
    return made, length, prf, seed, root


def check_shake(fn, n, size, *, pure=True, sponge=None):
    start = fn.blocks['start']
    frame = [('%m.0', '%m.1')]
    if pure:
        byte = one([reg for reg, rhs in fn.defs.items()
                    if rhs == f'trunc nuw {fn.word} %ctx.1 to i8'], 'SHAKE context length byte')
        domain = one([reg for reg in fn.defs if fn.address(reg, '%domain', 1)], 'SHAKE context length address')
        before_absorb = start.split('6Sponge6absorb', 1)[0]
        if (not re.search(r'store i8 0, ptr %domain, align [148]\b', before_absorb)
                or not re.search(rf'store i8 {re.escape(byte)}, ptr {re.escape(domain)}, align 1\b', before_absorb)):
            raise ValueError('SHAKE pure digest must encode the two domain bytes')
        frame = [('%domain', '2'), ('%ctx.0', '%ctx.1'), *frame]
    [prf, hmsg] = calls(fn.blocks, '6Sponge6finish')
    absorb_calls = calls(fn.blocks, '6Sponge6absorb')
    if sponge is not None and ({symbol for _, symbol, _ in absorb_calls} != {sponge[0]}
                               or prf[1] != sponge[1] or hmsg[1] != sponge[1]):
        raise ValueError('SHAKE digest uses a different sponge definition')
    _, _, (p_state, r, r_size) = prf
    final, _, (h_state, digest, d_size) = hmsg
    absorbs = [args for _, _, args in absorb_calls]
    expected_prf = [('%prf', ptr, length) for ptr, length in [('%sk_prf', str(n)), ('%addrnd', str(n)), *frame]]
    expected_hmsg = [('%h', ptr, length) for ptr, length in [(r, str(n)), ('%pk_seed', str(n)),
                                                            ('%pk_root', str(n)), *frame]]
    sponge_size = 200 + fn.align
    if (absorbs != expected_prf + expected_hmsg or r_size != str(n) or d_size != size
            or (p_state != '%prf' and not fn.copies(start, '%prf', p_state, sponge_size))
            or not fn.copies(fn.blocks[final], '%h', h_state, sponge_size)):
        raise ValueError('SHAKE digest must absorb the prescribed fields and reuse its randomizer')
    schedule = [(symbol.endswith('6finish'), args[0]) for _, symbol, args in
                calls({'start': start}, '6Sponge6(?:absorb|finish)')]
    if schedule != [(False, '%prf')]*len(expected_prf) + [(True, p_state)] + [(False, '%h')]*len(expected_hmsg):
        raise ValueError('SHAKE must finish the randomizer before absorbing it into H_msg')
    for state in ('%prf', '%h'):
        clear = one(list(re.finditer(rf'@llvm\.memset\.p0\.i\d+\(ptr [^,]* {re.escape(state)}, '
                                     rf'i8 0, i\d+ (\d+), i1 false\)', start)), 'sponge state clear')
        first = one([line for line in start.splitlines() if '6Sponge6absorb' in line and
                     f' {state},' in line and ((' %sk_prf,' if state == '%prf' else f' {r},') in line)],
                    'first sponge absorb')
        entry = start.index(first)
        if clear.end() > entry:
            raise ValueError('SHAKE state must be initialized before its first absorb')
        if int(clear[1]) != sponge_size:
            [cursor] = [reg for reg in fn.defs if fn.address(reg, state, 200)]
            if int(clear[1]) != 200 or not re.search(
                    rf'store {fn.word} 0, ptr {re.escape(cursor)}, align {fn.align}\b', start[:entry]):
                raise ValueError('SHAKE must clear all state bytes and its cursor')
    _, _, (length, align) = one(calls(fn.blocks, '19___rust_alloc_zeroed'), 'digest allocation call')
    allocated = one([reg for reg, rhs in fn.defs.items() if '19___rust_alloc_zeroed(' in rhs], 'digest allocation')
    encoded = re.fullmatch(rf'inttoptr {fn.word} ({REG}) to ptr', fn.defs.get(digest, ''))
    incoming = encoded and re.findall(rf'\[ ({REG}|1), %({LABEL}) \]', fn.defs.get(encoded[1], ''))
    if ((length, align) != (size, '1') or not incoming or len(incoming) != 2
            or {fn.defs.get(value, value) for value, _ in incoming} != {'1', f'ptrtoint ptr {allocated} to {fn.word}'}):
        raise ValueError('SHAKE must squeeze into its digest allocation of Params.m bytes')
    [returned] = fn.exits(final)
    code = fn.blocks[returned]
    if [block for block, body in fn.blocks.items() if re.search(r'(?m)^\s*ret void$', body)] != [returned]:
        raise ValueError('SHAKE result must return after completing H_msg')
    stores = [(ty, value, ptr) for ty, value, ptr in re.findall(
        rf'(?m)^\s*store (ptr|{fn.word}) ([^,]+), ptr ({REG}), align {fn.align}\b', code)]
    expected = [(fn.word, size, n), ('ptr', digest, n+fn.align), (fn.word, size, n+2*fn.align)]
    if (not fn.copies(code, r, '%_0', n)
            or any(not any((ty, value) == (k, v) and fn.address(ptr, '%_0', offset)
                           for k, v, ptr in stores) for ty, value, offset in expected)):
        raise ValueError('SHAKE must return the generated randomizer and squeezed digest in the same result')


def check(functions, target):
    word = 'i32' if target.startswith('i686-') else 'i64'
    m_offset = 24 if word == 'i32' else 8
    frame_symbol = one([name for name in functions if '5cache17with_pure_context' in name],
                       'cached pure message framing helper')
    CHECK_FRAME(Function(functions[frame_symbol], word))
    sponge = tuple(one([name for name in functions if name.endswith('6Sponge6'+method)],
                       'SHAKE sponge '+method) for method in ('absorb', 'finish'))
    digest_entries = []
    scalar_callers = []

    def record_caller(fn, name, n, pure, mutable, digest, signer):
        if target.startswith(('i686-', 'powerpc64-')):
            _, compatible, _ = one(calls(fn.blocks, '17assert_compatible'), 'cache compatibility call')
            lookup = None
            release = None
            if mutable:
                _, lookup, _ = one(calls(fn.blocks, '21lookup_or_populate_d2'), 'mutable cache update call')
            else:
                _, lookup, _ = one(calls(fn.blocks, '19lookup_digest_layer'), 'immutable cache lookup call')
            release = one(sorted({symbol for _, symbol, _ in calls(fn.blocks, '14___rust_dealloc')}),
                          'digest Vec deallocator')
            scalar_callers.append((name, n, pure, mutable, (compatible, digest, lookup, signer), release))
    for width in ('10', '18', '20'):
        n = int(width, 16)
        family_offset = n + (36 if word == 'i32' else 64)
        family_layout = (family_offset << 16) | (1 << 8)
        probe = one([body for name, body in functions.items()
                     if name.endswith(f'proof_cache_family_{n}')], 'cache family layout probe')
        if not re.fullmatch(rf'start:\s+ret {word} {family_layout}\s*', normalized(probe)):
            raise ValueError(f'{target}: cache family layout changed or the release probe needs re-emitting')
        digest_names = []
        signer_names = []
        for family in ('8sha2_ops', '9shake_ops'):
            digest_name = one([name for name in functions if f'{family}11pure_digestKj{width}_E' in name],
                              'width-specific pure digest')
            digest_names.append(digest_name)
            signer_names.append(one([name for name in functions if f'{family}16sign_from_digestKj{width}_E' in name],
                                    'width-specific digest signer'))
            fn = Function(functions[digest_name], word)
            size = f'%p.{m_offset}.val'
            if family == '8sha2_ops':
                check_sha2(fn, n, width, size, frame_symbol)
            else:
                check_shake(fn, n, size, sponge=sponge)
                digest_entries.append((digest_name, n, True))
        for method in ('4sign', '8sign_mut'):
            name = one([name for name in functions if re.search(
                rf'12TopTreeCacheKj{width}_E{method}B\w*$', name)], 'public pure signing body')
            fn = Function(functions[name], word)
            check_public(fn, n, digest_names, signer_names, m_offset)
            record_caller(fn, name, n, True, method == '8sign_mut', digest_names[1], signer_names[1])
        internal_names = []
        for family in ('8sha2_ops', '9shake_ops'):
            matches = [name for name in functions if f'{family}15internal_digestKj{width}_E' in name]
            if not matches and family == '8sha2_ops' and target.startswith(('i686-', 'powerpc64-')):
                internal_names.append(None)
                continue
            name = one(matches, 'width-specific internal digest')
            internal_names.append(name)
            fn = Function(functions[name], word)
            if family == '8sha2_ops':
                check_sha2_internal(fn, n, '%_0', size=size)
            else:
                check_shake(fn, n, size, pure=False, sponge=sponge)
                digest_entries.append((name, n, False))
        for method in ('13sign_internal', '17sign_internal_mut'):
            name = one([name for name in functions if re.search(
                rf'12TopTreeCacheKj{width}_E{method}B\w*$', name)], 'internal signing body')
            fn = Function(functions[name], word)
            check_public(fn, n, internal_names, signer_names, m_offset, pure=False)
            record_caller(fn, name, n, False, method == '17sign_internal_mut', internal_names[1], signer_names[1])
    return tuple(digest_entries), sponge, tuple(scalar_callers)
