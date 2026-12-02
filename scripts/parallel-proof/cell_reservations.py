"""Follow both cell Vec reservations into the compiled cached signer's capture."""
from pathlib import Path
import re
import runpy


Function = runpy.run_path(str(Path(__file__).with_name('pure_digest_llvm.py')))['Function']
SSA = r'%[-\w.]+'
LABEL = r'([-\w.]+)'


def one(pattern, text):
    matches = re.findall(pattern, text, re.M)
    if len(matches) != 1:
        raise ValueError(f'expected one match for {pattern}, found {len(matches)}')
    return matches[0]


def check_site(body, site, bits, payload, align):
    count = '%xmss_count.i' if site == 'xmss' else '%fors_total_nodes.i'
    vector = f'%{site}_slots.i'
    stride = payload + align
    word = f'i{bits}'
    anchor = f'@llvm.lifetime.start.p0(ptr nonnull {vector})'
    if body.count(anchor) != 1:
        raise ValueError(f'missing {site} vector lifetime start')
    region = body.split(anchor)[1]
    # Stop at the next vector or at the closure capture, whichever comes first.
    region = region.split('@llvm.lifetime.start.p0(ptr nonnull %fors_slots.i)')[0]
    region = region.split(f'store ptr {vector},')[0]
    chunks = re.split(r'^([-\w.]+):[^\n]*\n',region,flags=re.M)
    entry = chunks[0]
    blocks = dict(zip(chunks[1::2],chunks[2::2]))
    count_arg = re.escape(count)
    arithmetic = f'shl {word} {count_arg}, {stride.bit_length()-1}' if stride & (stride-1)==0 else f'mul {word} {count_arg}, {stride}'
    size = one(rf'^  ({SSA}) = {arithmetic}$',entry)
    s = re.escape(size)
    check, reject, zero = one(rf'br i1 ({SSA}), label %{LABEL}, label %{LABEL}',entry)
    cond = re.escape(check)
    if stride & (stride-1):
        one(rf'^  {cond} = icmp ugt {word} {count_arg}, {((1 << (bits-1))-1)//stride}$',entry)
    else:
        # LLVM checks unsigned multiplication overflow and the aligned isize bound separately.
        overflow = one(rf'^  ({SSA}) = icmp ugt {word} {count_arg}, {((1<<bits)-1)//stride}$',entry)
        too_large = one(rf'^  ({SSA}) = icmp ugt {word} {s}, {(1<<(bits-1))-align}$',entry)
        operands = one(rf'^  {cond} = or i1 ({SSA}), ({SSA})$', entry)
        if set(operands) != {overflow, too_large}:
            raise ValueError('cell allocation lost a checked size condition')
    error_return = one(rf'invoke void @\w+7raw_vec12handle_error\([^\n]*\n\s*to label %{LABEL} unwind label', blocks[reject])
    if blocks[error_return].strip() != 'unreachable':
        raise ValueError('invalid allocation can return normally')
    empty = one(rf'^  ({SSA}) = icmp eq {word} {s}, 0$',blocks[zero])
    joined, allocated = one(rf'br i1 {re.escape(empty)}, label %{LABEL}, label %{LABEL}',blocks[zero])
    grant = one(rf'^  ({SSA}) = (?:tail )?call noundef align {align} ptr @\w+___rust_alloc\({word} noundef range\([^)]*\) {s}, {word} noundef range\([^)]*\) {align}\)',blocks[allocated])
    null = one(rf'^  ({SSA}) = icmp eq ptr {re.escape(grant)}, null$',blocks[allocated])
    one(rf'br i1 {re.escape(null)}, label %{re.escape(reject)}, label %{re.escape(joined)}\b',blocks[allocated])
    cap = one(rf'^  ({SSA}) = phi {word} \[ 0, %{re.escape(zero)} \], \[ {count_arg}, %{re.escape(allocated)} \]',blocks[joined])
    pointer = one(rf'^  ({SSA}) = phi ptr \[ inttoptr \({word} {align} to ptr\), %{re.escape(zero)} \], \[ {re.escape(grant)}, %{re.escape(allocated)} \]',blocks[joined])
    one(rf'^  store {word} {re.escape(cap)}, ptr {re.escape(vector)},',region)
    writes = [f'store {word} {cap}, ptr {vector},']
    for offset, kind, value in ((bits//8,'ptr',pointer),(bits//4,word,count)):
        field = one(rf'^  ({SSA}) = getelementptr inbounds nuw i8, ptr {re.escape(vector)}, {word} {offset}$',region)
        one(rf'^  store {kind} {re.escape(value)}, ptr {re.escape(field)},',region)
        writes.append(f'store {kind} {value}, ptr {field},')
    capture = one(rf'^  store ptr {re.escape(vector)}, ptr ({SSA}),',body)
    return capture, writes


def check_cleanup(body, functions, width, bits, align):
    word = f'i{bits}'
    drop = rf'(\w+9drop_glue\w+3vec3Vec\w+8OnceLockAhj{width}_\w+)'
    parts = re.split(r'^([-\w.]+):[^\n]*\n', body, flags=re.M)
    blocks = dict(zip(parts[1::2],parts[2::2]))
    symbols = set()
    previous_end = None
    for site in ('fors','xmss'):
        end, = [label for label,code in blocks.items()
                if f'@llvm.lifetime.end.p0(ptr nonnull %{site}_slots.i)' in code]
        pattern = rf'invoke fastcc void @{drop}\([^\n]* %{site}_slots\.i\)[^\n]*\n\s*to label %{re.escape(end)} unwind label'
        (source, symbol), = [(label,match[1]) for label,code in blocks.items()
                          if (match := re.search(pattern,code))]
        if previous_end is not None and source != previous_end:
            raise ValueError('XMSS drop no longer follows FORS drop on normal cleanup')
        previous_end = end
        symbols.add(symbol)
    symbol, = symbols
    cleanup = functions[symbol]
    field = one(rf'^  ({SSA}) = getelementptr inbounds nuw i8, ptr %_1, {word} {bits//8}$',cleanup)
    pointer = one(rf'^  ({SSA}) = load ptr, ptr {re.escape(field)},',cleanup)
    calls = re.findall(r'^  .*___rust_dealloc\(([^\n]+?)\) #',cleanup,re.M)
    if len(calls)!=2:
        raise ValueError('expected normal and unwind Vec deallocations')
    stride = int(width,16)+align
    for call in calls:
        size = one(rf'^ptr noundef nonnull {re.escape(pointer)}, {word} noundef ({SSA}), {word} noundef range\([^)]*\) {align}$',call)
        op = 'shl' if stride & (stride-1)==0 else 'mul'
        factor = stride.bit_length()-1 if op=='shl' else stride
        capacity = one(rf'^  {re.escape(size)} = {op} (?:nuw )?(?:nsw )?{word} ({SSA}), {factor}$',cleanup)
        one(rf'^  {re.escape(capacity)} = load {word}, ptr %_1,',cleanup)


def check_dispatch_order(fn, reservations):
    entry = next(iter(fn.blocks))
    normal = fn.reachable(entry)
    def position(fragment):
        pos, = [(label,code.index(fragment)) for label,code in fn.blocks.items() if fragment in code]
        return pos

    def dominates(earlier, later):
        a, i = earlier
        b, j = later
        return a in normal and b in normal and (i < j if a == b else b not in fn.reachable(entry,omit=a))

    consumers = [(label, match.start()) for label,code in fn.blocks.items()
                 for match in re.finditer(r'^  (?:store ptr %fill\.i,|.*(?:call|invoke) .*13sign_parallel[^\n]* %fill\.i\))',code,re.M)]
    if len(consumers) < 2 or not any('store ptr %fill.i,' in fn.blocks[label][offset:] for label,offset in consumers):
        raise ValueError('missing worker capture users')
    for site, (field,writes) in zip(('xmss','fors'), reservations):
        capture = position(f'store ptr %{site}_slots.i, ptr {field},')
        if not all(dominates(position(write), capture) for write in writes):
            raise ValueError(f'{site} Vec fields can be skipped before capture')
        if not all(dominates(capture, user) for user in consumers):
            raise ValueError(f'{site} Vec capture can be skipped before dispatch')
        end, _ = position(f'@llvm.lifetime.end.p0(ptr nonnull %{site}_slots.i)')
        if any(label in fn.reachable(end) for label,_ in consumers):
            raise ValueError(f'{site} Vec header can reach dispatch after cleanup')


def check(functions, target):
    bits = 32 if target.startswith('i686-') else 64
    align = 8 if target.endswith('apple-darwin') else 4
    found = set()
    for symbol, body in functions.items():
        spec = re.search(r'(sha2|shake)_ops16sign_from_digestKj(10|18|20)_',symbol)
        if not spec or not re.match(r'^_RINv',symbol) or '%xmss_slots.i = alloca' not in body:
            continue
        family, width = spec.groups()
        try:
            captures = [check_site(body, site, bits, int(width,16), align) for site in ('xmss','fors')]
            check_dispatch_order(Function(body, f'i{bits}'), captures)
            for (field, _), index in zip(captures, (5, 7 if family=='sha2' else 10)):
                one(rf'^  {re.escape(field)} = getelementptr inbounds nuw i8, ptr %fill\.i, i{bits} {index*bits//8}$',body)
            check_cleanup(body, functions, width, bits, align)
        except (KeyError, ValueError) as error:
            raise ValueError(f'{target} {family} width {int(width,16)}: {error}') from error
        found.add((family,width))
    if len(found)!=6:
        raise ValueError(f'{target}: expected both cached signer families at all three payload widths')
