#!/usr/bin/env python3
"""Check the weighted-job sort models and their pinned Rust and release LLVM bindings."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

SHARED = runpy.run_path(str(Path(__file__).with_name('check-cache-endtoend.py')))
FACADE, ROOT, LEAN = (SHARED[key] for key in ('facade', 'ROOT', 'LEAN'))
TARGETS = (*FACADE['NATIVE_VERIFY_TARGETS'], *FACADE['PORTABLE_HOSTS'])
TOOLCHAIN = 'nightly-2026-09-17'
PROOF = 'Parallel.CacheSortPartition'
SSA = r'%[\w.]+'
SLOT_LIFETIME = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'slot_lifetime.py'))['certificate']
CHECK_PUBLICATION = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_init.py'))['check_coverage']
PUBLICATION_SET = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_set.py'))
PUBLICATION_BACKEND = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_backend.py'))
CELL_RESERVATIONS = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'cell_reservations.py'))
POOL_READBACK = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'pool_readback.py'))
PUBLICATION_AARCH64 = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_aarch64.py'))
PUBLICATION_X86 = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_x86.py'))
PUBLICATION_POWERPC = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_powerpc.py'))
PUBLICATION_SCALAR_PARK = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_scalar_park_backend.py'))
PUBLICATION_SCALAR_GUARD = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_scalar_guard_block.py'))
PUBLICATION_SCALAR_VEC = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_scalar_chunk_init.py'))
PUBLICATION_CALLBACK = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_callback.py'))
PUBLICATION_INITIALIZER = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_initializer.py'))
PUBLICATION_NATIVE_NODES = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_native_nodes.py'))
PUBLICATION_NATIVE_HASHES = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_native_hashes.py'))
PUBLICATION_NATIVE_HEADER = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_native_header.py'))
PUBLICATION_NATIVE_GROUP = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_native_group.py'))
PUBLICATION_NATIVE_WORKER_ARGS = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'publication_native_worker_args.py'))
DIGEST_DECODER = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'digest_decoder_llvm.py'))
PURE_DIGEST = runpy.run_path(str(Path(__file__).with_name('parallel-proof') / 'pure_digest_llvm.py'))['check']

# Fingerprints of the complete source bodies projected by the Lean fallback,
# small sort, and driver models. The LLVM checks also follow the live callers.
SOURCE_BODIES = {
    'mod.rs': {
        'sort_unstable_by': '48ec3571772321313916b78574536ee5f821a69c069f3936e05dc3db64438e81',
    },
    'sort/unstable/mod.rs': {
        'sort': 'f33b1d0c298c73423453dc5627276b3b4529cd98be340ce327d289821a341272',
        'ipnsort': '9824945694a7ab9b0b0d832cccca9eb0502feeedf4664087cfe7c85a798a237c',
    },
    'sort/unstable/quicksort.rs': {
        'quicksort': '815cbccb6119383b3787e4e8a12654323059d91b71af00e46003b09ed8e686b9',
        'partition': '3e739db0cfe09d10360dbf4d075bf511900c218d9e585e1fb49d66f6b2447db5',
        'inst_partition': '6d1c661a588f36c6ef4963a172bc5a9466f73757629d1e7ad18ccdfc771679d6',
        'partition_lomuto_branchless_cyclic': 'c134b814eebb954dd590541c196a2af4e0701f01bc74db1563f3c68123c6e8ed',
    },
    'sort/unstable/heapsort.rs': {
        'heapsort': '57536ec7042aeb639fe946a4a6e170b6df5c87db4de8c701fa27cb71a9bdf4d4',
        'sift_down': '6725cb8789c0d4e647f8f138d3f7e3a35f64b2704fd245c90de188673533b0b3',
    },
    'sort/shared/mod.rs': {
        'find_existing_run': '06a40200ca63fc905f10952b0d9792077c92f4cd32c2a829e7ec6762bc669cd2',
    },
    'sort/shared/pivot.rs': {
        'choose_pivot': '15810af366b6215493b7da43e5136b207c8b0d84b827855ce6d9459f0076cd56',
        'median3_rec': 'c803442c667afbf017f53c1380a1144d5739a693fe004875074a112a851bbd00',
        'median3': 'f94b208621de9d77cf7f3254f2fde72f56615384ee71ca5ca001a11d7eb1e3f2',
    },
    'sort/shared/smallsort.rs': {
        'small_sort_general': '82072bc24c11de67cfa7bba62ce698209bb686340340936f244fb022034e1da0',
        'small_sort_general_with_scratch': '5204c0f7b6b8c5ab3480c154458569e3b0bd0603a8ac1803eecceb99ff83d5c7',
        'insert_tail': '6eee51dd481c46258e73f0659e3c831ddaffbd574a4369f5fcbe49e541371602',
        'insertion_sort_shift_left': 'ea1177e67d5b92c62bcf9badfec40c8ed166afe5ab2ccb89f0f2acf495e6470d',
        'sort4_stable': 'fbb53f1f16fb3572fcf0ecd668cafeaaff20660f1ac9d837cd027dc36f4e736a',
        'merge_up': '0ca042e27b297c765dcd972bed404d30535e716600c762d84542371fe74bf7ba',
        'merge_down': '0022e177284c62796ea1b944d257a1ebab2573b8c2ee0c6412ae3835e50294c7',
        'bidirectional_merge': '7e312114db3dc90c4e7164d4ff10e1e9df931a6977ae02b89a596aa4f56083d8',
    },
}


def check_source():
    cached = (ROOT / 'rust/src/cache.rs').read_text()
    if cached.count('weighted_jobs.sort_unstable_by(|a, b| b.0.cmp(&a.0));') != 2:
        raise ValueError('cached SHA-2 or SHAKE weight comparator changed')
    sysroot = subprocess.check_output(['rustc', '+' + TOOLCHAIN, '--print', 'sysroot'], text=True).strip()
    slice_source = Path(sysroot) / 'lib/rustlib/src/rust/library/core/src/slice'
    for file, bodies in SOURCE_BODIES.items():
        source = (slice_source / file).read_text()
        for name, expected in bodies.items():
            snippets = list(re.finditer(
                rf'^( *)(?:(?:pub(?:\(crate\))?|unsafe|const) )*fn {name}(?=[<(])[\s\S]*?^\1\}}',
                source, re.M))
            if len(snippets) != 1 or hashlib.sha256(snippets[0][0].encode()).hexdigest() != expected:
                raise ValueError(f'pinned sort source changed in {file}::{name}')
    source = (slice_source / 'sort/shared/smallsort.rs').read_text()
    drop = re.search(r'^impl<T> Drop for CopyOnDrop<T> \{[\s\S]*?^\}', source, re.M)
    if not drop or hashlib.sha256(drop[0].encode()).hexdigest() != '6eca901c33623d6d90b32711e2150d42ea0e29badd74b6baaaadeb191d1e38b5':
        raise ValueError('pinned insertion gap restoration changed')
    print('Pinned standard-library source bodies and insertion gap restoration matched', flush=True)


def prepare(work):
    crate = SHARED['copy_rust_crate'](work)
    # Instantiate the existing public API for both job types and all digest sizes.
    with (crate / 'src/lib.rs').open('a') as out:
        for family in ('sha2', 'shake'):
            for n in (16, 24, 32):
                name = f'{family}_{8*n}f'
                out.write(f'''
#[inline(never)]
pub fn proof_{name}(m: &[u8], sk: &[u8; {4*n}], rnd: &[u8; {n}], c: &cache::{name}::Cache)
    -> alloc::vec::Vec<u8>
{{
    cache::{name}::sign_internal_cached(m, sk, rnd, c)
}}
''')
        for n in (16, 24, 32):
            out.write(f'''
#[inline(never)]
pub fn proof_internal_mut_{n}(p: &params::Params, m: &[u8], sk: &[u8], rnd: &[u8; {n}],
    c: &mut cache::TopTreeCache<{n}>) -> alloc::vec::Vec<u8>
{{
    c.sign_internal_mut(p, m, sk, rnd)
}}
''')
    with (crate / 'src/cache.rs').open('a') as out:
        for n in (16, 24, 32):
            out.write(f'''
#[inline(never)]
pub fn proof_cache_family_{n}() -> usize {{
    (core::mem::offset_of!(TopTreeCache<{n}>, family) << 16)
        | ((HashFamily::Shake as usize) << 8)
        | (HashFamily::Sha2 as usize)
}}
''')
    return crate


def emit(crate, target, output, rustc_options=()):
    subprocess.run(['cargo', '+' + TOOLCHAIN, 'rustc', '--release', '--lib', '--locked',
                    '--features', 'parallel', '--target', target, '--',
                    f'--emit=llvm-ir={output},obj={output.with_suffix(".o")}', *rustc_options],
                   cwd=crate, env={**os.environ, 'CARGO_TARGET_DIR': str(crate.parent / 'build')}, check=True)


def phi_inputs(block, name):
    line, = re.findall(rf'{re.escape(name)} = phi ([^\n]+)', block)
    return {label: value for value, label in re.findall(rf'\[ ({SSA}|0|null), %([\w.]+) \]', line)}


def llvm_blocks(body):
    parts = re.split(r'(?m)^([\w.-]+):[^\n]*\n', body)
    return dict(zip(parts[1::2], parts[2::2]))


def check_job_collect(body, stride, bits):
    word = f'i{bits}'
    job = stride - 8
    blocks = llvm_blocks(body)
    (label, loop), = [(label, block) for label, block in blocks.items()
                      if re.search(r'%accum\.sroa[\w.]* = phi ptr', block)
                      and re.search(rf'@llvm\.memmove\.p0\.p0\.{word}\([^\n]*, {word} {job},', block)]
    dst, payload = re.findall(rf'@llvm\.memmove\.p0\.p0\.{word}\(ptr [^,]* ({SSA}), ptr [^,]* ({SSA}), {word} {job}, i1 false\)', loop)[0]
    src, = re.findall(rf'{re.escape(payload)} = getelementptr inbounds nuw i8, ptr ({SSA}), {word} 8\b', loop)
    after_src, = re.findall(rf'({SSA}) = getelementptr inbounds nuw i8, ptr {re.escape(src)}, {word} {stride}\b', loop)
    after_dst, = re.findall(rf'({SSA}) = getelementptr inbounds nuw i8, ptr {re.escape(dst)}, {word} {job}\b', loop)
    src_paths, dst_paths = phi_inputs(loop, src), phi_inputs(loop, dst)
    if src_paths.pop(label) != after_src or dst_paths.pop(label) != after_dst or src_paths != dst_paths or len(src_paths) != 1:
        raise ValueError('packed job cursors do not advance from the same weighted buffer')
    done, end = re.findall(rf'({SSA}) = icmp eq ptr {re.escape(after_src)}, ({SSA})', loop)[0]
    finish, = re.findall(rf'br i1 {re.escape(done)}, label %([\w.]+), label %{re.escape(label)}\b', loop)
    predecessor, = src_paths
    ends = phi_inputs(blocks[predecessor], end)
    bases = phi_inputs(blocks[predecessor], src_paths[predecessor])
    for pred, end_ptr in ends.items():
        offset, = re.findall(rf'{re.escape(end_ptr)} = getelementptr inbounds nuw i8, ptr {re.escape(bases[pred])}, {word} ({SSA})', blocks[pred])
        scale = rf'shl nuw nsw {word} {SSA}, 5' if stride == 32 else rf'mul nuw nsw {word} {SSA}, 24'
        if not re.search(rf'{re.escape(offset)} = {scale}\b', blocks[pred]):
            raise ValueError('job collection end no longer uses the weighted record stride')
    written, = [p for p in re.findall(rf'({SSA}) = phi ptr', blocks[finish])
                if phi_inputs(blocks[finish], p).get(label) == after_dst]
    result, = [b for b in blocks.values() if '%dst_buf.sroa.0.0.i.i.i = phi ptr' in b]
    last, = re.findall(rf'({SSA}) = ptrtoint ptr {re.escape(written)} to {word}', result)
    final_base, = [p for p in re.findall(rf'({SSA}) = phi ptr', blocks[finish])
                   if phi_inputs(blocks[finish], p).get(label) == src_paths[predecessor]]
    first, = re.findall(rf'({SSA}) = ptrtoint ptr {re.escape(final_base)} to {word}', result)
    size, = re.findall(rf'({SSA}) = sub nuw {word} {re.escape(last)}, {re.escape(first)}\b', result)
    divide = rf'udiv exact {word} {re.escape(size)}, 24' if job == 24 else rf'lshr exact {word} {re.escape(size)}, 4'
    count, = re.findall(rf'({SSA}) = {divide}\b', result)
    length_field, = re.findall(rf'({SSA}) = getelementptr inbounds nuw i8, ptr %jobs\.i, {word} {bits//4}\b', result)
    if not re.search(rf'store {word} {re.escape(count)}, ptr {re.escape(length_field)},', result):
        raise ValueError('packed job length is detached from the Vec consumed by workers')
    relocated, old_bytes, new_bytes = re.findall(
        rf'({SSA}) = [^\n]*14___rust_realloc\(ptr noundef nonnull {re.escape(final_base)}, {word} noundef ({SSA}), {word} noundef {bits//8}, {word} [^\n]* ({SSA})\)', body)[0]
    pointer, = re.findall(rf'({SSA}) = getelementptr inbounds nuw i8, ptr %jobs\.i, {word} {bits//8}\b', result)
    selected, = re.findall(rf'store ptr ({SSA}), ptr {re.escape(pointer)},', result)
    paths = phi_inputs(result, selected)
    if set(paths.values()) != {final_base, relocated} or f'inttoptr ({word} {bits//8} to ptr)' not in result:
        raise ValueError('job vector does not carry the reused, relocated, or empty pointer')
    capacity, = re.findall(rf'store {word} ({SSA}), ptr %jobs\.i,', result)
    if bits == 32:
        if (not re.search(rf'{re.escape(capacity)} = lshr i32 {re.escape(old_bytes)}, 4\b', result)
                or not re.search(rf'{re.escape(new_bytes)} = and i32 {re.escape(old_bytes)}, -16\b', body)):
            raise ValueError('i686 job capacity and shrink size differ from the packed layout')
    elif not re.search(rf'{re.escape(new_bytes)} = mul nuw i64 {re.escape(capacity)}, 24\b', body):
        raise ValueError('job shrink length is not expressed in full destination records')


def check_publication_stores(body, target, n):
    apple = target.endswith('apple-darwin')
    state, stride = (64, n + 8) if apple else (32, n + 4)
    offset = 0 if apple and n == 24 else n
    align = state // 8
    word = 'i32' if target.startswith('i686-') else 'i64'
    markers = [f'lifetime.start.p0(ptr nonnull %{name}.i)' for name in ('xmss_slots', 'fors_slots', 'next')]
    begin, middle, end = [body.index(marker) for marker in markers]
    definitions = {name: rhs.split(', !', 1)[0] for name, rhs in re.findall(rf'(?m)^\s*({SSA}) = ([^\n]+)', body)}
    blocks = llvm_blocks(body)

    def row(pointer):
        displacement = 0
        while True:
            gep = definitions[pointer]
            nested = re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({SSA}), i(?:32|64) (-?\d+)', gep)
            if nested:
                pointer, step = nested.groups()
                displacement += int(step)
                continue
            root = re.fullmatch(rf'getelementptr inbounds nuw \[{stride} x i8\], ptr ({SSA}), i(?:32|64) ({SSA})', gep)
            if not root:
                raise ValueError(f'publication state pointer has unexpected layout: {gep}')
            return (*root.groups(), displacement)

    arrays = {}
    for segment, count, stop, xmss in ((body[begin:middle], '%xmss_count.i', markers[1], True),
                                        (body[middle:end], '%fors_total_nodes.i', markers[2], False)):
        groups = {}
        for label, block in llvm_blocks('\npartial:\n' + segment).items():
            for kind, pointer in re.findall(rf'(?m)^\s*store i(32|64) 3, ptr ({SSA}),', block):
                if int(kind) != state:
                    raise ValueError('publication initializer writes an unexpected state width')
                base, index, displacement = row(pointer)
                groups.setdefault((label, base, index), []).append(displacement)
        bases = {base for _, base, _ in groups}
        if len(bases) != 1 or not groups:
            raise ValueError('publication initializer does not write one slot allocation')
        base, = bases
        reserve = re.fullmatch(
            rf'phi ptr \[ inttoptr \({word} {align} to ptr\), %([\w.-]+) \], \[ ({SSA}), %([\w.-]+) \]',
            definitions[base])
        if not reserve:
            raise ValueError('publication stores do not use the reserved or empty pointer')
        empty_block, allocated, allocation_block = reserve.groups()
        alloc = re.fullmatch(
            rf'(?:tail )?call noundef align {align} ptr @[\w.]*___rust_alloc\('
            rf'{word} noundef range\({word} 0, -\d+\) ({SSA}), '
            rf'{word} noundef range\({word} 1, \d+\) {align}\)(?: #\d+)?', definitions[allocated])
        if not alloc or allocated + ' = ' not in blocks[allocation_block]:
            raise ValueError('publication stores are detached from the matching allocation call')
        size, = alloc.groups()
        scaled = f'shl {word} {count}, 5' if stride == 32 else f'mul {word} {count}, {stride}'
        if definitions[size] != scaled:
            raise ValueError('publication reservation does not allocate one complete record per row')
        entry, = [name for name, code in blocks.items() if f'{base} = phi ptr' in code]
        for pred, comparison, yes, no in (
                (empty_block, f'icmp eq {word} {size}, 0', entry, re.escape(allocation_block)),
                (allocation_block, f'icmp eq ptr {allocated}, null', r'[\w.-]+', re.escape(entry))):
            guard = re.search(rf'(?m)^\s*br i1 ({SSA}), label %{yes}, label %{no}\b', blocks[pred])
            if not guard or definitions[guard[1]] != comparison:
                raise ValueError('publication reservation does not distinguish the empty and successful allocation paths')
        stores = {}
        for (label, _, index), displacements in groups.items():
            expected = [offset + stride * row for row in range(len(displacements))]
            if label in stores or sorted(displacements) != expected:
                raise ValueError('publication initialization group skips or overlaps a record')
            stores[label] = index, len(displacements)
        exit_block, = [name for name, code in blocks.items() if stop in code]
        CHECK_PUBLICATION(blocks, definitions, entry, exit_block, count, stores, xmss)
        arrays['xmss' if xmss else 'fors'] = base
    if len(set(arrays.values())) != 2:
        raise ValueError('XMSS and FORS address the same publication array')
    if not re.match(rf'[^\n]*\n\s*store {word} 0, ptr %next\.i,', body[end:]):
        raise ValueError('publication setup does not initialize the ticket counter to zero')
    return arrays


def readback_params_offsets(target):
    return (4, 8, 12, 16, 20) if target.startswith('i686-') else (16, 20, 24, 28, 32)


def layer_layout(target):
    return (32, 28, 4) if target.startswith('i686-') else (40, 32, 8)


def check_readback_layout(target, folder):
    source = folder / 'readback_params.rs'
    llvm = folder / 'readback_params.ll'
    params = json.dumps(str(ROOT / 'rust/src/params.rs'))
    address = json.dumps(str(ROOT / 'rust/src/address.rs'))
    fields = ('h', 'd', 'hp', 'a', 'k')
    checks = {f'params_{field}': (f'offset_of!(params::Params, {field})', offset)
              for field, offset in zip(fields, readback_params_offsets(target))}
    checks['params_m'] = ('offset_of!(params::Params, m)', 24 if target.startswith('i686-') else 8)
    stride, addr_size, align = layer_layout(target)
    checks.update({
        'row_stride': ('size_of::<LayerRow>()', stride),
        'row_align': ('align_of::<LayerRow>()', align),
        'row_address': ('offset_of!(LayerRow, 0)', 0),
        'row_index': ('offset_of!(LayerRow, 1)', addr_size),
        'address_size': ('size_of::<address::Adrs>()', addr_size),
    })
    checks.update({f'address_{field}': (f'offset_of!(address::Adrs, {field})', offset)
                   for field, offset in zip(('tree', 'layer', 'typ', 'keypair', 'word2', 'word3'),
                                            (0, 8, 12, 16, 20, 24))})
    cache_types = ''
    readers = {}
    if target.startswith(('i686-', 'powerpc64-')):
        code = (ROOT / 'rust/src/cache.rs').read_text()
        for name in ('HashFamily', 'LayerD2Entry', 'TopTreeCache'):
            cache_types += re.search(
                rf'(?m)^(?:#\[[^\n]*\]\n)*(?:pub )?(?:struct|enum) {name}\b[^\n]*\{{\n[\s\S]*?^\}}',
                code)[0] + '\n'
        word = 4 if target.startswith('i686-') else 8
        for n in (16, 24, 32):
            row = f'LayerD2Entry<{n}>'
            cache = f'TopTreeCache<{n}>'
            checks.update({
                f'cache_top_{n}': (f'offset_of!({cache}, top_tree)', 0),
                f'cache_d2_{n}': (f'offset_of!({cache}, layer_d2)', 3*word),
                f'cache_d2_limit_{n}': (f'offset_of!({cache}, layer_d2_capacity)', n+4*word+16),
                f'd2_tree_index_{n}': (f'offset_of!({row}, tree_index)', 3*word),
                f'd2_nodes_{n}': (f'offset_of!({row}, nodes)', 0),
                f'd2_stride_{n}': (f'size_of::<{row}>()', 3*word+8),
            })
            for label, owner, field, item, start in (
                    ('top', cache, 'top_tree', f'[u8;{n}]', 0),
                    ('entries', cache, 'layer_d2', row, 3*word),
                    ('nodes', row, 'nodes', f'[u8;{n}]', 0)):
                readers[f'read_mru_{label}_ptr_{n}'] = (owner, f'*const {item}', field+'.as_ptr()',
                                                        'ptr', start+word)
                readers[f'read_mru_{label}_len_{n}'] = (owner, 'usize', field+'.len()', f'i{8*word}', start+2*word)
    source.write_text(f'#![no_std]\n#[allow(dead_code)]\n#[path = {params}]\nmod params;\n'
                      f'#[allow(dead_code)]\n#[path = {address}]\nmod address;\n'
                      'type LayerRow = (address::Adrs, u32);\n'
                      'extern crate alloc;\n' + ('use alloc::vec::Vec;\n' if cache_types else '') + cache_types + ''.join(
        f'#[no_mangle]\npub extern "C" fn read_{field}() -> u32 {{ core::mem::{expr} as u32 }}\n'
        for field, (expr, _) in checks.items()) + ''.join(
        f'#[allow(private_interfaces)]\n#[no_mangle]\npub fn {name}(v: &{owner}) -> {ret} {{ v.{expr} }}\n'
        for name, (owner, ret, expr, _, _) in readers.items()))
    subprocess.run(['rustc', '+' + TOOLCHAIN, '--edition=2021', '--crate-type=lib', '--target', target,
                    '-O', f'--emit=llvm-ir={llvm}', source], check=True)
    ir = llvm.read_text()
    constants = dict(re.findall(r'(?m)^define [^\n]*@(read_\w+)\(\)[^\n]*\{\n'
                                r'(?:[\w.]+:\n)?\s*ret i32 (\d+)\n\}', ir))
    aliases = dict(re.findall(r'(?m)^@(read_\w+) = [^\n]*\balias [^\n]* ptr @(read_\w+)$', ir))
    for field, (_, expected) in checks.items():
        symbol = 'read_' + field
        if constants.get(aliases.get(symbol, symbol)) != str(expected):
            raise ValueError(f'{target}: {field} disagrees with the readback layout')
    for name, (_, _, _, ty, offset) in readers.items():
        symbol = aliases.get(name, name)
        body = re.search(rf'(?m)^define [^\n]*@{symbol}\([^\n]*\{{\n([\s\S]*?)^\}}', ir)
        if not body:
            raise ValueError(f'{target}: missing {name} layout accessor')
        lines = '\n'.join(line.split(', !', 1)[0] for line in body[1].splitlines())
        word = 'i32' if target.startswith('i686-') else 'i64'
        match = re.search(rf'(?m)^\s*({SSA}) = getelementptr inbounds nuw i8, ptr %v, {word} {offset}$', lines)
        load = match and re.search(rf'(?m)^\s*({SSA}) = load {ty}, ptr {re.escape(match[1])}, align \d+$', lines)
        if not load or f'ret {ty} {load[1]}' not in lines:
            raise ValueError(f'{target}: {name} disagrees with the native Vec layout')


def check_publication_reads(body, target, n, initialized, family):
    accesses = {"xmss": {}, "fors": {}}
    apple = target.endswith('apple-darwin')
    align = 8 if apple else 4
    stride = n + align
    word = 'i32' if target.startswith('i686-') else 'i64'
    flag, payload = (0, 8) if apple and n == 24 else (n, 0)
    scalar, zero = ('ptr', 'null') if apple else ('i32', '0')
    pointer_bytes = 4 if word == 'i32' else 8
    label = r'[\w.-]+'
    blocks = llvm_blocks(body)
    definitions = {name: rhs.split(', !', 1)[0] for name, rhs in re.findall(rf'(?m)^\s*({SSA}) = ([^\n]+)', body)}
    signature, = [name for name, code in blocks.items() if 'lifetime.start.p0(ptr nonnull %sig.i)' in code]
    owners = {name: block for block, code in blocks.items()
              for name in re.findall(rf'(?m)^\s*({SSA}) = ', code)}

    def read_field(pointer, kind, offset, ty, value, description):
        match = re.fullmatch(rf'load {ty}, ptr ({SSA}), align {pointer_bytes}', definitions[pointer])
        field = f'getelementptr inbounds nuw i8, ptr %{kind}_slots.i, {word} {offset}'
        if not match or definitions.get(match[1]) != field:
            raise ValueError(f'{kind.upper()} readback loads a different {description}')
        aliases = {reg for reg, rhs in definitions.items() if rhs == field}
        stored = [(kind, entry) for kind, entry, ptr in re.findall(
            rf'(?m)^\s*store (?:atomic )?(?:volatile )?(\S+) ([^\n]+?), ptr ({SSA})(?: |,)', body)
            if ptr in aliases]
        if stored != [(ty, value)]:
            raise ValueError(f'{kind.upper()} readback {description} differs from initialization')

    def read_base(pointer, kind):
        read_field(pointer, kind, pointer_bytes, 'ptr', initialized[kind], 'allocation')

    def read_length(length, kind):
        count = '%xmss_count.i' if kind == 'xmss' else '%fors_total_nodes.i'
        read_field(length, kind, 2 * pointer_bytes, word, count, 'length')

    def parameter_load(value, offset, *, widened=True):
        source = value
        if word == 'i64' and widened:
            widen = re.fullmatch(rf'zext i32 ({SSA}) to i64', definitions[source])
            if not widen:
                raise ValueError('readback parameter must widen an unsigned 32-bit field')
            source = widen[1]
        load = re.fullmatch(rf'load i32, ptr ({SSA}), align [48]', definitions[source])
        if not load or definitions[load[1]] != f'getelementptr inbounds nuw i8, ptr %p, {word} {offset}':
            raise ValueError(f'readback uses the wrong parameter field at byte {offset}')
        return source

    h_offset, d_offset, hp_offset, a_offset, k_offset = readback_params_offsets(target)

    def compared(block, expression):
        branch = re.search(rf'(?m)^\s*br i1 ({SSA}), label %({label}), label %({label})', blocks[block])
        if not branch or definitions.get(branch[1]) != expression or owners[branch[1]] != block:
            raise ValueError(f'wrong readback branch in {block}: expected {expression}')
        return branch[2], branch[3]

    def successors(code):
        branch = re.search(r'(?m)^\s*br [^\n]*$', code)
        if branch:
            return re.findall(rf'label %({label})', branch[0])
        normal = re.search(rf'\bto label %({label}) unwind label', code)
        if normal:
            return [normal[1]]
        switch = re.search(r'(?ms)^\s*switch .*?^\s*\]', code)
        if switch:
            return re.findall(rf'label %({label})', switch[0])
        if re.search(r'(?m)^\s*(?:ret |unreachable\b|resume )', code):
            return []
        raise ValueError('unrecognized release readback terminator')

    def reachable(omit=None, start=signature, stop=frozenset()):
        seen = set()
        todo = [start]
        while todo:
            current = todo.pop()
            if current not in seen:
                seen.add(current)
                if current not in stop:
                    todo.extend(nxt for nxt in successors(blocks[current]) if (current, nxt) != omit)
        return seen

    def predecessors(block):
        return {name for name, code in blocks.items()
                if re.search(rf'\blabel %{re.escape(block)}(?![\w.-])', code)}

    def phi_row(value, ty):
        payload = re.fullmatch(rf'phi {ty} \[ ([^,]+), %({label}) \], \[ ([^,]+), %({label}) \]', definitions[value])
        if not payload:
            raise ValueError('expected two inputs at the readback loop header')
        first, entry, second, back = payload.groups()
        if predecessors(owners[value]) != {entry, back}:
            raise ValueError('readback loop enters outside its induction inputs')
        return [(first, entry), (second, back)]

    def unit_counter(value, ty):
        parts = phi_row(value, ty)
        steps = [(reg, block) for reg, block in parts if re.fullmatch(
            rf'add(?: nuw)?(?: nsw)? {ty} {re.escape(value)}, 1', definitions.get(reg, ''))]
        if len(steps) != 1 or not any(reg == '0' for reg, _ in parts):
            raise ValueError('XMSS loop counter must start at zero and advance by one')
        return steps[0]

    def stack_field(address, vector, offset, seen=frozenset()):
        if address in seen:
            return False
        rhs = definitions.get(address, '')
        if rhs == f'getelementptr inbounds nuw i8, ptr {vector}, {word} {offset}':
            return True
        return rhs.startswith('phi ptr ') and all(
            stack_field(reg, vector, offset, seen | {address}) for reg, _ in phi_row(address, 'ptr'))

    def field_load(value, ty, offset, vector='%sig.i'):
        load = re.fullmatch(rf'load {ty}, ptr ({SSA}), align {pointer_bytes}', definitions.get(value, ''))
        return load is not None and stack_field(load[1], vector, offset)

    def reserve_normal(block, length, additional=str(n)):
        reserve = re.search(
            rf'(?m)^\s*invoke fastcc void @\w+7reserve21do_reserve_and_handle\w+\(ptr [^,]* %sig\.i, '
            rf'{word} noundef {re.escape(length)}, {word} noundef {re.escape(additional)}, {word} noundef 1, {word} noundef 1\)'
            rf'\s+to label %({label}) unwind label', blocks[block])
        return reserve[1] if reserve else None

    def check_signature_append(done, copy_block, destination, copy_line):
        gep = re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({SSA}), {word} ({SSA})',
                           definitions[destination])
        if not gep:
            raise ValueError('publication must copy to the signature data plus its length')
        base, length = gep.groups()
        pointer = re.fullmatch(rf'load ptr, ptr ({SSA}), align {pointer_bytes}', definitions[base])
        if not pointer or not stack_field(pointer[1], '%sig.i', pointer_bytes):
            raise ValueError('publication copy does not use the signature data field')
        if any(owners[reg] != copy_block for reg in (base, length, destination)):
            raise ValueError('publication append must use the fields after reservation')
        paths = {block: reg for reg, block in phi_row(length, word)}
        if done not in paths:
            raise ValueError('publication append lacks the existing-capacity path')
        old = paths.pop(done)
        (reloaded, current), = paths.items()
        load_length = rf'load {word}, ptr ({SSA}), align {pointer_bytes}'
        field = re.fullmatch(load_length, definitions[old])
        if not field or not stack_field(field[1], '%sig.i', 2 * pointer_bytes):
            raise ValueError('publication append offset is not derived from the signature length field')
        size = field[1]
        if definitions[current] != definitions[old] or owners[old] != done or owners[current] != reloaded:
            raise ValueError('publication append must read the same length field on both paths')
        condition, = re.findall(rf'(?m)^\s*br i1 ({SSA}), label', blocks[done])
        insufficient = re.fullmatch(rf'icmp ult {word} ({SSA}), {n}', definitions[condition])
        if not insufficient:
            raise ValueError('publication append must check capacity for exactly one digest')
        remaining = insufficient[1]
        subtraction = re.fullmatch(rf'sub {word} ({SSA}), {re.escape(old)}', definitions[remaining])
        if (not subtraction or owners[remaining] != done or owners[subtraction[1]] != done
                or definitions[subtraction[1]] != f'load {word}, ptr %sig.i, align {pointer_bytes}'):
            raise ValueError('publication append must subtract its length from its capacity')
        grow, have_room = compared(done, definitions[condition])
        if have_room != copy_block or reserve_normal(grow, old) != reloaded or successors(blocks[reloaded]) != [copy_block]:
            raise ValueError('publication append must reach the copy after capacity check or normal reservation')
        instructions = '\n'.join(line.split(', !', 1)[0] for line in blocks[copy_block].splitlines())
        commit = re.search(
            rf'{re.escape(copy_line)}\n\s*({SSA}) = add nuw {word} {re.escape(length)}, {n}\n'
            rf'\s*store {word} \1, ptr {re.escape(size)}, align {pointer_bytes}$', instructions, re.M
        )
        if not commit:
            raise ValueError('publication append must commit its new signature length after copying')
        for block, expected in ((done, (0, 0)), (grow, (0, 1)), (reloaded, (0, 0)), (copy_block, (1, 1))):
            code = blocks[block]
            stores = re.findall(r'(?m)^\s*(?:store|atomicrmw|cmpxchg|fence)\b', code)
            calls = re.findall(r'(?m)^\s*(?:%[\w.]+ = )?(?:tail )?(?:call|invoke) [^\n@]*@([^ (]+)', code)
            calls = [name for name in calls if name not in ('llvm.experimental.noalias.scope.decl', 'llvm.assume')]
            if (len(stores), len(calls)) != expected:
                raise ValueError('publication append contains an unexpected write or call')
        return length, commit[1]

    def fors_loop(row, read_block):
        parts = phi_row(row, 'ptr')
        advance = f'getelementptr inbounds nuw i8, ptr {row}, {word} {stride}'
        (initial, pre), (next_row, back) = sorted(parts, key=lambda part: definitions[part[0]] == advance)
        if definitions[next_row] != advance:
            raise ValueError('FORS readback does not advance by one record')
        read_base(initial, 'fors')
        ends = [(reg, m[1]) for reg, rhs in definitions.items() if (m := re.fullmatch(
            rf'getelementptr inbounds nuw (?:i8|\[{stride} x i8\]), ptr {re.escape(initial)}, {word} ({SSA})', rhs))]
        if len(ends) != 1:
            raise ValueError('FORS iterator needs one end pointer based on its allocation')
        end_ptr, scaled = ends[0]
        header = owners[row]
        if target.endswith('windows-msvc'):
            empty = None
            length = scaled
            if definitions[end_ptr] != f'getelementptr inbounds nuw [{stride} x i8], ptr {initial}, {word} {length}':
                raise ValueError('FORS end pointer does not use whole records')
            if successors(blocks[pre]) != [header] or successors(blocks[back]) != [header]:
                raise ValueError('FORS iterator bypasses its header check')
            end, read = compared(header, f'icmp eq ptr {row}, {end_ptr}')
            if read != read_block or read_block in reachable((header, read)) or read_block in reachable(start=end):
                raise ValueError('FORS header must leave on equality before reading')
        else:
            length = re.fullmatch(rf'mul nuw nsw {word} ({SSA}), {stride}', definitions[scaled])
            if stride == 32 and not length:
                length = re.fullmatch(rf'shl nuw nsw {word} ({SSA}), 5', definitions[scaled])
            if not length:
                raise ValueError('FORS end pointer does not scale the length by one stride')
            length = length[1]
            empty, enter = compared(pre, f'icmp eq {word} {length}, 0')
            end, repeat = compared(back, f'icmp eq ptr {next_row}, {end_ptr}')
            if (header != read_block or enter != header or repeat != header
                    or any(header in reachable(start=out) for out in (empty, end))):
                raise ValueError('FORS iterator must bypass empty arrays and stop at the end pointer')
        read_length(length, 'fors')
        size = re.fullmatch(rf'mul(?: nuw)?(?: nsw)? {word} ({SSA}), ({SSA})', definitions['%fors_total_nodes.i'])
        if not size:
            raise ValueError('FORS length must be the product of tree count and nodes per tree')
        strides = [(reg, m[1]) for reg in size.groups() if (m := re.fullmatch(
            rf'add(?: nuw)?(?: nsw)? {word} ({SSA}), 1', definitions[reg]))]
        if len(strides) != 1:
            raise ValueError('FORS length does not count one secret and one node per height')
        nodes_per_tree, height = strides[0]
        trees, = (reg for reg in size.groups() if reg != nodes_per_tree)
        parameter_load(height, a_offset)
        parameter_load(trees, k_offset)
        return pre, header, back, empty, end

    def xmss_index(slot, read_block):
        bounds = [(reg, m[1]) for reg, rhs in definitions.items()
                  if (m := re.fullmatch(rf'icmp ult {word} {re.escape(slot)}, ({SSA})', rhs))]
        if len(bounds) != 1:
            raise ValueError('XMSS record access needs one unsigned bounds check')
        compare, length = bounds[0]
        read_length(length, 'xmss')
        guard = owners[compare]
        allowed, invalid = compared(guard, definitions[compare])
        if allowed != read_block or '18panic_bounds_check' not in blocks[invalid] or read_block in reachable((guard, allowed)):
            raise ValueError('XMSS record access bypasses its unsigned length check')

        hparam = re.fullmatch(rf'mul(?: nuw)?(?: nsw)? {word} %active_layers\.i, ({SSA})',
                             definitions['%xmss_count.i'])
        plus = re.fullmatch(rf'add(?: nuw)?(?: nsw)? {word} ({SSA}), ({SSA})', definitions[slot])
        if not hparam or not plus:
            raise ValueError('XMSS slot is not a layer offset plus height')
        hp = hparam[1]
        hp32 = parameter_load(hp, hp_offset)
        layers = [(reg, m[1]) for reg in plus.groups() if (m := re.fullmatch(
            rf'mul(?: nuw)?(?: nsw)? {word} ({SSA}), {re.escape(hp)}', definitions[reg]))]
        if len(layers) != 1:
            raise ValueError('XMSS layer stride differs from the allocated layer stride')
        offset, layer = layers[0]
        _, layer_back = unit_counter(layer, word)
        height, = (reg for reg in plus.groups() if reg != offset)
        narrow = re.fullmatch(rf'zext i32 ({SSA}) to {word}', definitions[height])
        if narrow:
            height = narrow[1]
            _, back = unit_counter(height, 'i32')
            check = owners[height]
            enter, done = compared(check, f'icmp ult i32 {height}, {hp32}')
            if enter != guard:
                raise ValueError('XMSS height check does not guard the slot calculation')
            exit_from = check
        else:
            advance, back = unit_counter(height, word)
            done, repeat = compared(back, f'icmp eq {word} {advance}, {hp}')
            if repeat != owners[height]:
                raise ValueError('XMSS height loop does not stop at the layer height')
            exit_from = back
        if predecessors(done) != {exit_from}:
            raise ValueError('XMSS authentication loop exit must come from its height check')
        if layer_back not in reachable(start=done):
            raise ValueError('XMSS height loop does not return to its outer layer iteration')
        return layer, height, back, done, hp32

    def check_fors_slice(loop, append):
        pre, header, back, empty, end = loop
        copy_block, (old_length, after_row) = append
        if copy_block != back:
            raise ValueError('FORS cursor must advance only after committing its payload')

        prefix = re.search(
            rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]* ({SSA}), ptr [^,]* %r, {word} {n}, i1 false\).*\n'
            rf'\s*({SSA}) = add nuw nsw {word} ({SSA}), {n}\n'
            rf'\s*store {word} \2, ptr ({SSA}), align {pointer_bytes}\b', blocks[pre])
        if not prefix or not stack_field(prefix[4], '%sig.i', 2 * pointer_bytes):
            raise ValueError('FORS iteration must start after copying and committing the randomizer')
        prefix_dst, after_prefix, prefix_length, _ = prefix.groups()
        address = re.fullmatch(
            rf'getelementptr inbounds nuw i8, ptr ({SSA}), {word} {re.escape(prefix_length)}', definitions[prefix_dst])
        if not address or any(owners[reg] != pre for reg in (prefix_dst, prefix_length, address[1])):
            raise ValueError('randomizer must be copied to the signature at its initial length')
        prefix_base = address[1]
        length_paths = {block: reg for reg, block in phi_row(prefix_length, word)}
        bases = {block: reg for reg, block in phi_row(prefix_base, 'ptr')}
        fast, = [block for block, reg in length_paths.items() if reg == '0']
        [reloaded] = length_paths.keys() - {fast}
        if (not field_load(length_paths[reloaded], word, 2 * pointer_bytes)
                or not field_load(bases[reloaded], 'ptr', pointer_bytes)
                or any(owners[reg] != reloaded for reg in (length_paths[reloaded], bases[reloaded]))):
            raise ValueError('randomizer must reload the signature fields after reservation')
        [grow] = predecessors(reloaded)
        if reserve_normal(grow, '0') != reloaded:
            raise ValueError('randomizer reservation must request one digest starting with an empty signature')
        for block in predecessors(grow) | {fast}:
            initial_size = re.findall(
                rf'(?m)^\s*store {word} ([^,]+), ptr ({SSA}), align {pointer_bytes}\b', blocks[block])
            if [value for value, addr in initial_size if stack_field(addr, '%sig.i', 2 * pointer_bytes)] != ['0']:
                raise ValueError('signature length must start at zero before copying the randomizer')
        if not any(value == bases[fast] and stack_field(addr, '%sig.i', pointer_bytes)
                   for value, addr in re.findall(
                       rf'(?m)^\s*store ptr ({SSA}), ptr ({SSA}), align {pointer_bytes}\b', blocks[fast])):
            raise ValueError('randomizer fast path must use the initialized signature allocation')

        if empty is None:
            _, recovery = successors(blocks[end])
        else:
            recovery, = successors(blocks[empty])
        sha2 = family == '8sha2_ops'
        component = '4fors' if sha2 else '9shake_ops'
        call = re.search(
            rf'(?m)^\s*invoke fastcc void @\w+{component}16fors_pk_from_sigKj{n:x}_E\w+\(([^\n]+)\)$',
            blocks[recovery])
        if not call:
            raise ValueError('expected width-specific FORS recovery on iterator exit')
        args = PUBLICATION_SET['INDICES']['arguments'](call[1])
        if target == 'aarch64-unknown-linux-gnu' and sha2:
            if args[1] != ('ptr', '%p'):
                raise ValueError('FORS recovery must receive the caller parameters')
            params, suffix = (), args[2:]
        else:
            params, suffix = args[1:3], args[3:]
        seed = '%seed' if sha2 else '%pk_seed'
        if (args[0] != ('ptr', '%root.i') or tuple(ty for ty, _ in suffix) !=
                ('ptr', word, 'ptr', word, 'ptr', 'ptr') or suffix[2] != ('ptr', '%digest.0')
                or suffix[4] != ('ptr', seed)):
            raise ValueError('FORS recovery call does not use the expected output, slice and digest operands')
        digest_length = suffix[3][1]
        if word == 'i64':
            widen = re.fullmatch(rf'zext nneg i32 ({SSA}) to i64', definitions.get(digest_length, ''))
            if not widen:
                raise ValueError('FORS message length must be widened from its 32-bit value')
            digest_length = widen[1]
        divide = re.fullmatch(rf'lshr i32 ({SSA}), 3', definitions.get(digest_length, ''))
        round_up = divide and re.fullmatch(rf'add i32 ({SSA}), 7', definitions.get(divide[1], ''))
        product = round_up and re.fullmatch(rf'mul i32 ({SSA}), ({SSA})', definitions.get(round_up[1], ''))
        if not product:
            raise ValueError('FORS message length must be the rounded-up height times tree count in bytes')
        parameter_load(product[1], a_offset, widened=False)
        parameter_load(product[2], k_offset, widened=False)
        if params and params != (('i32', product[1]), ('i32', product[2])):
            raise ValueError('FORS recovery must receive the same height and tree count as the digest length')
        ptr_operand, length_operand = suffix[0][1], suffix[1][1]
        base_call = re.fullmatch(
            rf'getelementptr inbounds nuw i8, ptr ({SSA}), {word} {re.escape(after_prefix)}',
            definitions.get(ptr_operand, ''))
        length_call = re.fullmatch(
            rf'sub nuw {word} ({SSA}), {re.escape(after_prefix)}', definitions.get(length_operand, ''))
        if not base_call or not length_call:
            raise ValueError('FORS recovery must slice immediately after the committed randomizer')
        data, total = base_call[1], length_call[1]
        if any(owners[reg] != recovery for reg in (data, ptr_operand, length_operand)):
            raise ValueError('FORS recovery must take its slice at the end of the iterator')
        if empty is None:
            fail, proceed = compared(end, f'icmp ugt {word} {after_prefix}, {total}')
            if (proceed != recovery or predecessors(recovery) != {end}
                    or owners[total] != header or set(phi_row(total, word)) != {(after_prefix, pre), (after_row, back)}
                    or not field_load(data, 'ptr', pointer_bytes)):
                raise ValueError('FORS recovery must use the signature after the last cursor step')
        else:
            fail, proceed = compared(end, f'icmp samesign ugt {word} {prefix_length}, {old_length}')
            if (successors(blocks[empty]) != [recovery] or successors(blocks[proceed]) != [recovery]
                    or predecessors(proceed) != {end}
                    or owners[total] != recovery
                    or set(phi_row(total, word)) != {(after_prefix, empty), (after_row, proceed)}):
                raise ValueError('FORS recovery must use the committed length on both iterator exits')
            bases = {block: reg for reg, block in phi_row(data, 'ptr')}
            if (set(bases) != {empty, proceed} or bases[empty] != prefix_base
                    or owners[bases[proceed]] != proceed or not field_load(bases[proceed], 'ptr', pointer_bytes)):
                raise ValueError('FORS recovery must use the live signature allocation on both iterator exits')
        if '16slice_index_fail' not in blocks[fail]:
            raise ValueError('FORS suffix bounds failure must exit through slice_index_fail')
        return recovery

    def check_hypertree_root(recovery, layer):
        root_use = re.compile(r'%root\.i(?![\w.])')
        use_lines = [(block, line) for block, code in blocks.items() for line in code.splitlines()
                     if not line.startswith(';') and root_use.search(line)]
        copy = re.compile(rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]* %root\.i, '
                          rf'ptr [^,]* ({SSA}), {word} {n}, i1 false\)')
        component = '4wots' if family == '8sha2_ops' else '9shake_ops'
        wots_pattern = re.compile(rf'^\s*invoke fastcc void @\w+{component}9wots_signKj{n:x}_E\w+'
                                  rf'\(ptr [^,]* ({SSA}), ptr [^,]*\breadonly\b [^,]* %root\.i,'
                                  rf'[^\n]+ ({SSA})\)$')
        component = '4xmss' if family == '8sha2_ops' else '9shake_ops'
        xmss_pattern = re.compile(rf'^\s*invoke fastcc void @\w+{component}16xmss_pk_from_sigKj{n:x}_E\w+'
                                  rf'\(([^\n]+)\)$')
        wots_sites = []
        xmss_results = {}
        xmss_args = {}
        copies = {}
        started = set()
        ended = set()
        for block, line in use_lines:
            normalized = re.sub(r'\b(?:captures|range|dereferenceable)\([^)]*\)', '', line)
            if line.strip() == f'%root.i = alloca [{n} x i8], align 1':
                continue
            if re.match(r'^\s*call void @llvm\.lifetime\.(start|end)\.p0\(ptr nonnull %root\.i\)', line):
                if 'lifetime.end' in line:
                    ended.add(block)
                else:
                    started.add(block)
                continue
            if block == recovery and '16fors_pk_from_sig' in line and len(root_use.findall(line)) == 1:
                continue
            if (match := wots_pattern.match(normalized)) and len(root_use.findall(line)) == 1:
                wots_sites.append((block, match[1], match[2]))
                continue
            if match := xmss_pattern.match(line):
                args = PUBLICATION_SET['INDICES']['arguments'](match[1])
                if (args[5] == ('ptr', '%root.i') and ' readonly ' in normalized.split(',')[5]
                        and len(root_use.findall(line)) == 1 and args[0][0] == 'ptr'
                        and definitions.get(args[0][1]) == f'alloca [{n} x i8], align 1'):
                    xmss_results[block] = args[0][1]
                    xmss_args[block] = args
                    continue
            if (match := copy.search(line)) and len(root_use.findall(line)) == 1 and block not in copies:
                copies[block] = match[1]
                continue
            raise ValueError(f'unexpected use of the hypertree root allocation in {block}')
        if len(wots_sites) != 1 or len(xmss_results) != 2 or len(copies) != 3:
            raise ValueError('expected one WOTS root reader and three hypertree root updates')
        [(wots, wots_result, wots_address)] = wots_sites
        [first_layer] = successors(blocks[recovery])
        first_entry = reachable(start=first_layer, stop={wots})
        if (wots not in first_entry or first_entry & (copies.keys() | xmss_results.keys() | started | {recovery})
                or wots in ended):
            raise ValueError('the first WOTS call must use the unchanged FORS result')
        _, back = unit_counter(layer, word)
        if any(successors(blocks[block]) != [back] for block in copies):
            raise ValueError('each new hypertree root must be committed before the layer back edge')
        [wots_return] = successors(blocks[wots])
        iteration = reachable(start=wots_return, stop={back, wots})
        if not (copies.keys() | xmss_results.keys()) <= iteration or wots in iteration or iteration & (started | ended):
            raise ValueError('root updates must belong to one hypertree layer')
        remaining = copies.copy()
        for block, out in xmss_results.items():
            [commit] = successors(blocks[block])
            if remaining.pop(commit, None) != out or predecessors(commit) != {block}:
                raise ValueError('XMSS normal return must copy its result into the next WOTS root')
        [(cached, source)] = remaining.items()
        cache_end = re.fullmatch(rf'getelementptr i8, ptr ({SSA}), {word} -{n}', definitions.get(source, ''))
        if not cache_end or definitions.get(cache_end[1]) != f'getelementptr [{n} x i8], ptr %0, {word} %1':
            raise ValueError('cache hit must use the last row of the penultimate tree')

        advances = [reg for reg, rhs in definitions.items()
                    if re.fullmatch(rf'add(?: nuw)?(?: nsw)? {word} {re.escape(layer)}, 2', rhs)]
        if len(advances) != 1:
            raise ValueError('expected one penultimate-layer index calculation')
        comparisons = [(reg, match[1]) for reg, rhs in definitions.items() if (match := re.fullmatch(
            rf'icmp eq {word} {re.escape(advances[0])}, ({SSA})', rhs))]
        [(test, depth)] = comparisons
        parameter_load(depth, d_offset)
        hit_guard, other_layers = compared(owners[test], definitions[test])
        guard, nonnull, absent = re.search(
            rf'(?m)^\s*br i1 ({SSA}), label %({label}), label %({label})', blocks[hit_guard]).groups()
        within_layer = {back, wots}
        if (definitions.get(guard) != 'icmp ne ptr %0, null'
                or cached not in reachable(start=nonnull, stop=within_layer)
                or any(cached in reachable(start=block, stop=within_layer) for block in (absent, other_layers))
                or cached in reachable((owners[test], hit_guard), start=wots_return, stop=within_layer)
                or cached in reachable((hit_guard, nonnull), start=wots_return, stop=within_layer)):
            raise ValueError('cached root copy must occur only for a non-null penultimate cache hit')
        auth = check_cached_auth_paths(layer, depth, back, wots_return, hit_guard, nonnull, cached)
        return wots, wots_result, wots_return, back, wots_address, xmss_args, auth

    def check_cached_auth_paths(layer, depth, back, wots_return, hit_guard, nonnull, cached):
        [top_test] = [reg for reg, rhs in definitions.items()
                      if (test := re.fullmatch(rf'icmp eq {word} {re.escape(layer)}, ({SSA})', rhs))
                      and re.fullmatch(rf'add(?: nsw)? {word} {re.escape(depth)}, -1', definitions[test[1]])]
        top_guard = owners[top_test]
        top_entry, lower = compared(top_guard, definitions[top_test])
        if (top_guard not in reachable(start=wots_return, stop={back})
                or hit_guard not in reachable(start=lower, stop={back})
                or hit_guard in reachable((top_guard, lower), start=wots_return, stop={back})):
            raise ValueError('cached authentication must select the top layer or the penultimate cache hit')

        def operands(value, pattern):
            found = re.fullmatch(pattern, definitions.get(value, ''))
            if not found:
                raise ValueError('cached authentication sibling or level offset changed')
            return found.groups()

        def shift_source(value, mask):
            if word == 'i64':
                value, = operands(value, rf'zext nneg i32 ({SSA}) to i64')
            [unmasked] = operands(value, rf'and i32 ({SSA}), {mask}')
            return unmasked

        headers = []
        for tree, count, branch, entry, exit_block in (
            ('%top_tree.0', '%top_tree.1', top_guard, top_entry, back),
            ('%0', '%1', hit_guard, nonnull, cached),
        ):
            [header] = successors(blocks[entry])
            if predecessors(entry) != {branch}:
                raise ValueError('cached authentication loop must enter through its own layer selection')
            sites = reachable(start=header, stop={back, cached})
            rows = [(reg, m[1]) for reg, rhs in definitions.items() if owners[reg] in sites
                    and (m := re.fullmatch(rf'getelementptr inbounds nuw \[{n} x i8\], ptr {re.escape(tree)}, '
                                           rf'{word} ({SSA})', rhs))]
            if len(rows) != 1:
                raise ValueError('cached authentication must read exactly one row of its selected tree per height')
            [(row, index)] = rows
            allowed, invalid = compared(header, f'icmp ult {word} {index}, {count}')
            if owners[row] != allowed or predecessors(allowed) != {header} or '18panic_bounds_check' not in blocks[invalid]:
                raise ValueError('cached authentication must bounds-check against the selected tree length')
            headers.append(header)

            level, sibling = operands(index, rf'add {word} ({SSA}), ({SSA})')
            if word == 'i64':
                [sibling] = operands(sibling, rf'zext i32 ({SSA}) to i64')
            [digit] = operands(sibling, rf'xor i32 ({SSA}), 1')
            [masked_height] = operands(digit, rf'lshr i32 %index\.i, ({SSA})')
            [height] = operands(masked_height, rf'and i32 ({SSA}), 31')
            if owners[height] != header:
                raise ValueError('cached authentication must use its own height counter')
            advance, commit = unit_counter(height, 'i32')
            if ('0', entry) not in phi_row(height, 'i32') or owners[advance] != allowed:
                raise ValueError('cached authentication must start at height zero on its selected path')
            negative, positive = operands(level, rf'add {word} ({SSA}), ({SSA})')
            [max_shift] = operands(positive, rf'shl nuw {word} 1, ({SSA})')
            [min_shift] = operands(negative, rf'shl nsw {word} -1, ({SSA})')
            mask = 31 if word == 'i32' else 63
            plus_one = shift_source(max_shift, mask)
            minus_height = shift_source(min_shift, mask)
            [hp] = operands(plus_one, rf'add(?: nuw)?(?: nsw)? i32 ({SSA}), 1')
            if definitions.get(minus_height) != f'sub i32 {plus_one}, {height}':
                raise ValueError('cached authentication level offset must subtract the current height')
            parameter_load(hp, hp_offset, widened=False)
            done, repeat = compared(commit, f'icmp eq i32 {advance}, {hp}')
            if (done != exit_block or repeat != header
                    or exit_block in reachable((commit, done), start=entry, stop={back, cached})):
                raise ValueError('cached authentication exits only after committing all heights')
            copies = list(re.finditer(
                rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]* ({SSA}), ptr [^,]* {re.escape(row)}, '
                rf'{word} {n}, i1 false\)', blocks[commit]))
            if len(copies) != 1:
                raise ValueError('cached authentication must copy exactly one digest from the checked tree row')
            check_signature_append(allowed, commit, copies[0][1], copies[0][0])
        return headers

    def vector_loads(block, vector, ty, offset):
        def is_field(address):
            if offset == 0:
                return address == vector
            return (definitions.get(address) ==
                    f'getelementptr inbounds nuw i8, ptr {vector}, {word} {offset}')

        return [value for value, rhs in definitions.items() if owners[value] == block
                and (match := re.fullmatch(rf'load {ty}, ptr ({SSA}), align {pointer_bytes}', rhs))
                and is_field(match[1])]

    def check_layer_cursor(recovery, wots, layer):
        record, addr_size, alignment = layer_layout(target)
        advance, back = unit_counter(layer, word)
        header = owners[layer]
        [entry] = [pred for reg, pred in phi_row(layer, word) if reg == '0']
        index = re.fullmatch(rf'load i32, ptr ({SSA}), align {alignment}', definitions.get('%index.i', ''))
        offset = index and re.fullmatch(
            rf'getelementptr inbounds nuw i8, ptr ({SSA}), {word} {addr_size}', definitions.get(index[1], ''))
        if not offset or owners['%index.i'] != wots or owners[index[1]] != wots:
            raise ValueError('hypertree leaf index must be loaded from the current layer row')
        cursor = offset[1]
        if owners[cursor] != header or owners[advance] != wots:
            raise ValueError('hypertree row pointer and enumeration must advance together')
        pointers = {pred: reg for reg, pred in phi_row(cursor, 'ptr')}
        first, next_row = pointers[entry], pointers[back]
        if (definitions[next_row] != f'getelementptr inbounds nuw i8, ptr {cursor}, {word} {record}'
                or owners[next_row] != wots):
            raise ValueError('hypertree cursor must advance by one layer record')
        [initial] = successors(blocks[recovery])
        if not field_load(first, 'ptr', pointer_bytes, '%layers.i') or owners[first] != initial:
            raise ValueError('hypertree cursor must start from the layer table allocation')
        [count] = [reg for reg in definitions if owners[reg] == initial
                   and field_load(reg, word, 2 * pointer_bytes, '%layers.i')]
        if target.endswith('windows-msvc'):
            [end] = [reg for reg, rhs in definitions.items() if owners[reg] == initial and
                     rhs == f'getelementptr inbounds nuw [{record} x i8], ptr {first}, {word} {count}']
            finish, read = compared(header, f'icmp eq ptr {cursor}, {end}')
            if (read != wots or predecessors(wots) != {header} or entry != initial
                    or any(successors(blocks[pred]) != [header] for pred in (initial, back))):
                raise ValueError('hypertree must test the current cursor before reading a layer')
        else:
            scale = (f'shl nuw nsw {word} {count}, 5' if record == 32
                     else f'mul nuw nsw {word} {count}, {record}')
            [scaled] = [reg for reg, rhs in definitions.items() if owners[reg] == initial and rhs == scale]
            [end] = [reg for reg, rhs in definitions.items() if owners[reg] == initial and
                     rhs == f'getelementptr inbounds nuw i8, ptr {first}, {word} {scaled}']
            empty, nonempty = compared(initial, f'icmp eq {word} {count}, 0')
            finish, repeat = compared(back, f'icmp eq ptr {next_row}, {end}')
            if (header != wots or repeat != header or finish != empty or nonempty != entry
                    or predecessors(entry) != {initial} or successors(blocks[entry]) != [header]):
                raise ValueError('hypertree must bypass an empty table and stop at its end pointer')
        if wots in reachable(start=finish):
            raise ValueError('hypertree end cursor may not reach another layer read')
        return cursor, advance, count

    def check_layer_producer():
        record, addr_size, alignment = layer_layout(target)
        [tree] = [reg for reg, rhs in definitions.items()
                  if reg.startswith('%tree.sroa.') and rhs.startswith('phi i64 ')]
        header = owners[tree]
        [leaf] = [reg for reg, rhs in definitions.items()
                  if reg.startswith('%leaf.sroa.') and rhs.startswith('phi i32 ') and owners[reg] == header]
        [(tree_next, push)] = [(reg, block) for reg, block in phi_row(tree, 'i64')
                               if definitions[reg].startswith(f'lshr i64 {tree}, ')]
        [(initial_tree, init)] = [(reg, block) for reg, block in phi_row(tree, 'i64') if block != push]
        leaves = {block: reg for reg, block in phi_row(leaf, 'i32')}
        initial_leaf = re.fullmatch(rf'trunc i64 ({SSA}) to i32', definitions.get(leaves.get(init), ''))
        if (set(leaves) != {init, push} or initial_tree != '%_0.i'
                or not definitions.get(initial_tree, '').startswith('and i64 ')
                or not initial_leaf or not definitions.get(initial_leaf[1], '').startswith('and i64 ')):
            raise ValueError('layer producer must start from the decoded tree and leaf')
        DIGEST_DECODER['check'](blocks, {'h': h_offset, 'hp': hp_offset, 'a': a_offset, 'k': k_offset},
                                n, initial_tree, leaves[init], ROOT / 'rust/src/params.rs')
        shift = definitions[tree_next].rsplit(' ', 1)[1]
        shifted = re.fullmatch(rf'zext nneg i32 ({SSA}) to i64', definitions.get(shift, ''))
        height = shifted and re.fullmatch(rf'and i32 ({SSA}), 63', definitions.get(shifted[1], ''))
        if not height or owners[tree_next] != push:
            raise ValueError('layer producer must shift the tree by the bounded layer height')
        parameter_load(height[1], hp_offset, widened=False)
        truncation = re.fullmatch(rf'trunc i64 ({SSA}) to i32', definitions.get(leaves[push], ''))
        low = truncation and re.fullmatch(
            rf'and i64 {re.escape(tree)}, ({SSA})', definitions.get(truncation[1], ''))
        mask = low and re.fullmatch(rf'xor i64 ({SSA}), -1', definitions.get(low[1], ''))
        if (not mask or definitions.get(mask[1]) != f'shl nsw i64 -1, {shift}'
                or owners[leaves[push]] != push):
            raise ValueError('layer producer must take the next leaf from the same tree and height')

        [length] = [reg for reg, rhs in definitions.items() if owners[reg] == header
                    and reg.startswith('%len.i') and rhs.startswith(f'phi {word} ')]
        advance, back = unit_counter(length, word)
        if back != push or ('0', init) not in phi_row(length, word):
            raise ValueError('layer producer must commit exactly one record per iteration')
        [(row, base)] = [(reg, m[1]) for reg, rhs in definitions.items() if owners[reg] == push
                         and (m := re.fullmatch(rf'getelementptr inbounds nuw \[{record} x i8\], ptr ({SSA}), '
                                                rf'{word} {re.escape(length)}', rhs))]
        if target.endswith('windows-msvc'):
            [layer] = [reg for reg, rhs in definitions.items() if owners[reg] == header
                       and reg.startswith('%iter') and rhs.startswith('phi i32 ')]
            _, layer_back = unit_counter(layer, 'i32')
            [depth] = [m[1] for reg, rhs in definitions.items() if owners[reg] == header
                       and (m := re.fullmatch(rf'icmp ult i32 {re.escape(layer)}, ({SSA})', rhs))]
            ensure, finish = compared(header, f'icmp ult i32 {layer}, {depth}')
            parameter_load(depth, d_offset, widened=False)
            if layer_back != push or ('0', init) not in phi_row(layer, 'i32') or successors(blocks[push]) != [header]:
                raise ValueError('layer producer must advance its separate enumeration with the vector length')
        else:
            [depth] = [m[1] for reg, rhs in definitions.items() if owners[reg] == push
                       and (m := re.fullmatch(rf'icmp eq {word} {re.escape(advance)}, ({SSA})', rhs))]
            finish, repeat = compared(push, f'icmp eq {word} {advance}, {depth}')
            parameter_load(depth, d_offset)
            if repeat != header:
                raise ValueError('layer producer must stop at the parameter depth')
            ensure = header
            if word == 'i32':
                layer = length
            else:
                [layer] = [reg for reg, rhs in definitions.items() if owners[reg] == header
                           and rhs == f'trunc {word} {length} to i32']
        if not re.search(r'@\w+7base_2b\(', blocks[finish]):
            raise ValueError('layer producer must finish before planning the FORS jobs')

        [capacity] = vector_loads(ensure, '%layers.i', word, 0)
        grow, fast = compared(ensure, f'icmp eq {word} {length}, {capacity}')
        if fast != push or not re.search(rf'@\w+8grow_one\w+\(ptr [^,]* %layers\.i\)', blocks[grow]):
            raise ValueError('layer producer must check the capacity of the same vector')
        [grown] = successors(blocks[grow])
        if target.endswith('windows-msvc'):
            if grown != push or not field_load(base, 'ptr', pointer_bytes, '%layers.i') or owners[base] != push:
                raise ValueError('layer producer must reload the vector pointer after the capacity check')
            initial_base = None
        else:
            bases = {block: reg for reg, block in phi_row(base, 'ptr')}
            if (set(bases) != {ensure, grown} or successors(blocks[grown]) != [push]
                    or not field_load(bases[grown], 'ptr', pointer_bytes, '%layers.i')
                    or owners[bases[grown]] != grown):
                raise ValueError('layer producer growth must reload the layer vector pointer')
            carried = {block: reg for reg, block in phi_row(bases[ensure], 'ptr')}
            if set(carried) != {init, push} or carried[push] != base:
                raise ValueError('layer producer must carry its updated allocation between iterations')
            initial_base = carried[init]

        def fields(offset):
            return {reg for reg, rhs in definitions.items()
                    if rhs == f'getelementptr inbounds nuw i8, ptr %layers.i, {word} {offset}'}

        def stores(ty, addrs):
            return [(block, value) for block, code in blocks.items()
                    for value, addr in re.findall(rf'(?m)^\s*store {ty} ([^\n]+?), ptr ({SSA}), align \d+\b', code)
                    if addr in addrs]

        length_stores = stores(word, fields(2 * pointer_bytes))
        empty = predecessors(finish) - {push, header}
        creation = empty | {init}
        expected_lengths = [(push, advance)] + [(block, '0') for block in creation]
        if sorted(length_stores) != sorted(expected_lengths):
            raise ValueError('layer vector length must start at zero and commit each initialized row')
        data_stores = stores('ptr', fields(pointer_bytes))
        if sorted(block for block, _ in data_stores) != sorted(creation):
            raise ValueError('layer vector data field must be initialized on exactly its creation paths')
        pointer = dict(data_stores)[init]
        if initial_base is not None and pointer != initial_base:
            raise ValueError('layer producer fast path must begin at its initialized data pointer')
        capacity_stores = stores(word, {'%layers.i'})
        if sorted(block for block, _ in capacity_stores) != sorted(creation):
            raise ValueError('layer capacity must be initialized with the data pointer')
        initial_capacity = dict(capacity_stores)[init]
        if word == 'i32':
            if (set(reg for reg, _ in phi_row(initial_capacity, word)) != {'0', depth}
                    or compared(init, f'icmp eq {word} {depth}, 0') != (finish, header)):
                raise ValueError('i686 layer vector must initialize capacity from depth or bypass the empty table')
            cap_fit = [reg for reg, rhs in definitions.items() if owners[reg] == init and
                       rhs == f'icmp samesign ule {word} {depth}, {initial_capacity}']
            if len(cap_fit) != 1 or f'@llvm.assume(i1 {cap_fit[0]})' not in blocks[init]:
                raise ValueError('i686 live layer vector must assume capacity covers depth')
        elif target.endswith('windows-msvc'):
            if definitions[initial_capacity] != f'zext i32 {depth} to i64':
                raise ValueError('Windows layer capacity must widen the same depth as the loop bound')
        elif initial_capacity != depth:
            raise ValueError('layer allocation capacity must match the producer depth')

        if encoded := re.fullmatch(rf'inttoptr {word} ({SSA}) to ptr', definitions.get(pointer, '')):
            [allocated] = [reg for reg, _ in phi_row(encoded[1], word) if reg != str(alignment)]
            decode = re.fullmatch(rf'ptrtoint ptr ({SSA}) to {word}', definitions.get(allocated, ''))
            if not decode:
                raise ValueError('layer data field must round-trip its allocation pointer at word width')
            pointer = decode[1]
        allocation = re.fullmatch(
            rf'(?:tail )?call noundef align {alignment} ptr @\w+12___rust_alloc\('
            rf'{word} noundef range\({word} 0, -\d+\) ({SSA}), '
            rf'{word} noundef range\({word} 1, \d+\) {alignment}\)(?: #\d+)?',
            definitions.get(pointer, ''))
        size = (f'shl i32 {depth}, 5' if word == 'i32'
                else f'mul nuw nsw i64 {initial_capacity}, {record}')
        if not allocation or definitions.get(allocation[1]) != size:
            raise ValueError('layer data allocation must reserve exactly depth times the layer record stride')

        [length_commit] = [m for m in re.finditer(
            rf'(?m)^\s*store {word} {re.escape(advance)}, ptr ({SSA}), align {pointer_bytes}\b', blocks[push])
            if m[1] in fields(2 * pointer_bytes)]
        initialized = blocks[push][:length_commit.start()]

        addresses = {row: 0}
        for reg, rhs in definitions.items():
            if m := re.fullmatch(rf'getelementptr inbounds nuw i8, ptr {re.escape(row)}, {word} (\d+)', rhs):
                addresses[reg] = int(m[1])
        written = [(addresses[addr], ty, value, int(align)) for ty, value, addr, align in re.findall(
            rf'(?m)^\s*store (\w+) ([^\n]+?), ptr ({SSA}), align (\d+)\b', initialized) if addr in addresses]
        cleared = [(addresses[m[1]], int(m[2]), int(m[4])) for m in re.finditer(
            rf'@llvm\.memset\.p0\.(?:i32|i64)\(ptr [^,]* ({SSA}), i8 (\d+), (i32|i64) (\d+), i1 false\)',
            initialized) if m[1] in addresses]
        expected = [(0, 'i64', tree, alignment), (8, 'i32', layer, alignment),
                    (addr_size, 'i32', leaf, alignment)]
        if written != expected or cleared != [(12, 0, 16)]:
            raise ValueError('layer record must store its tree, layer and leaf and clear the four address words')

    def check_layer_addresses(wots, cursor, wots_address, calls):
        _, addr_size, alignment = layer_layout(target)
        code = blocks[wots]
        if not re.fullmatch(rf'alloca \[{addr_size} x i8\], align [48]', definitions.get(wots_address, '')):
            raise ValueError('WOTS must use a separate address record')
        scalarized = target.startswith(('i686-', 'powerpc64-'))
        source = cursor if scalarized else '%addr.i'
        [tree] = vector_loads(wots, source, 'i64', 0)
        [layer_word] = vector_loads(wots, source, 'i32', 8)
        if not scalarized:
            image = re.search(rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]* %addr\.i, '
                              rf'ptr [^,]* {re.escape(cursor)}, {word} {addr_size}, i1 false\)', code)
            if (not image or definitions.get(source) != f'alloca [{addr_size} x i8], align {alignment}'
                    or any(image.end() > code.index(reg + ' = ') for reg in (tree, layer_word))):
                raise ValueError('XMSS address copy and WOTS fields must come from the current layer row')
        expected_xmss = (('i64', tree), ('i32', layer_word)) if scalarized else (('ptr', '%addr.i'),)
        if any(args[7:] != expected_xmss for args in calls.values()):
            raise ValueError('XMSS recovery must receive the original current layer address')

        def lanes(value, count):
            if value == 'zeroinitializer':
                return ['0'] * count
            if value.startswith('<'):
                return re.fullmatch(r'<(.*)>', value)[1].replace('i32 ', '').split(', ')
            match = re.fullmatch(rf'insertelement <{count} x i32> (.*), i32 ({SSA}|\d+), i\d+ (\d+)',
                                 definitions.get(value, ''))
            if not match or owners[value] != wots:
                raise ValueError('unrecognized packed WOTS address store')
            fields = lanes(match[1], count)
            fields[int(match[3])] = match[2]
            return fields

        written = {}
        for ty, value, addr in re.findall(
                rf'(?m)^\s*store (i32|i64|<\d+ x i32>) (.+), ptr ({SSA}), align \d+\b', code):
            if addr == wots_address:
                offset = 0
            else:
                field = re.fullmatch(
                    rf'getelementptr inbounds nuw i8, ptr {re.escape(wots_address)}, {word} (\d+)',
                    definitions.get(addr, ''))
                if not field:
                    continue
                offset = int(field[1])
            fields = [value] if ty in ('i32', 'i64') else lanes(value, int(ty.split()[0][1:]))
            for idx, item in enumerate(fields):
                byte = offset + 4 * idx
                if byte in written:
                    raise ValueError('overlapping WOTS address field stores')
                written[byte] = ('i64' if ty == 'i64' else 'i32', item)
        if written != {0: ('i64', tree), 8: ('i32', layer_word), 12: ('i32', '0'),
                       16: ('i32', '%index.i'), 20: ('i32', '0'), 24: ('i32', '0')}:
            raise ValueError('WOTS address must preserve the row tree and layer, clear the words, and set its keypair')

    def check_wots_append(wots, result, returned, saved):
        if definitions.get(result) != f'alloca [{3 * pointer_bytes} x i8], align {pointer_bytes}':
            raise ValueError('WOTS must return its signature into the owned vector')
        if owners.get(saved) != wots or not field_load(saved, word, 2 * pointer_bytes):
            raise ValueError('XMSS slice must start at the signature length saved before WOTS signing')
        [data] = vector_loads(returned, result, 'ptr', pointer_bytes)
        [length] = vector_loads(returned, result, word, 2 * pointer_bytes)
        [capacity] = vector_loads(returned, result, word, 0)
        [signature_capacity] = vector_loads(returned, '%sig.i', word, 0)
        [available] = [value for value, rhs in definitions.items() if owners[value] == returned
                       and rhs == f'sub nsw {word} {signature_capacity}, {saved}']
        grow, fast = compared(returned, f'icmp ugt {word} {length}, {available}')
        reloaded = reserve_normal(grow, saved, length)
        if reloaded is None:
            raise ValueError('WOTS reservation must request space for the returned signature length')
        commit_block, copy_block = compared(fast, f'icmp samesign eq {word} {length}, 0')
        if successors(blocks[reloaded]) != [copy_block] or successors(blocks[copy_block]) != [commit_block]:
            raise ValueError('WOTS append must reach its commit after copying or the empty branch')
        [copy] = list(re.finditer(
            rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]* ({SSA}), ptr [^,]* {re.escape(data)}, '
            rf'{word} {re.escape(length)}, i1 false\)', blocks[copy_block]))
        dest = re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({SSA}), {word} ({SSA})',
                            definitions.get(copy[1], ''))
        if not dest or owners[copy[1]] != copy_block:
            raise ValueError('WOTS signature must be copied to the signature tail')
        base, offset = dest.groups()
        offsets = {block: reg for reg, block in phi_row(offset, word)}
        if (owners[base] != copy_block or owners[offset] != copy_block
                or not field_load(base, 'ptr', pointer_bytes) or offsets.get(fast) != saved
                or set(offsets) != {fast, reloaded} or owners[offsets[reloaded]] != reloaded
                or definitions[offsets[reloaded]] != definitions[saved]):
            raise ValueError('WOTS copy must use the saved length, reloaded after reservation')
        [commit] = list(re.finditer(
            rf'(?m)^\s*({SSA}) = add nuw {word} ({SSA}), {re.escape(length)}\n'
            rf'\s*store {word} \1, ptr ({SSA}), align {pointer_bytes}\b', blocks[commit_block]))
        if (definitions[saved] != f'load {word}, ptr {commit[3]}, align {pointer_bytes}'
                or owners[commit[2]] != commit_block
                or set(phi_row(commit[2], word)) != {(saved, fast), (offset, copy_block)}):
            raise ValueError('WOTS append must commit only the returned byte count to the signature length')
        retire, deallocate = compared(commit_block, f'icmp eq {word} {capacity}, 0')
        drop = re.search(
            rf'@\w+14___rust_dealloc\(ptr [^,]* {re.escape(data)}, {word} noundef {re.escape(capacity)}, '
            rf'{word} [^\n]* 1\)', blocks[deallocate])
        if not drop or successors(blocks[deallocate]) != [retire]:
            raise ValueError('WOTS append must release only its consumed vector after the length commit')
        return commit_block

    def check_xmss_slices(wots, result, returned, back, calls, advance, table_count, cached_auth):
        loops = {done: (commit, auth) for done, commit, auth in xmss_appends}
        saved_offsets = set()
        for call, args in calls.items():
            pointer, length = args[3:5]
            gep = re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({SSA}), {word} ({SSA})',
                               definitions.get(pointer[1], ''))
            if pointer[0] != 'ptr' or not gep or length[0] != word:
                raise ValueError('XMSS recovery must receive a byte slice of the signature vector')
            base, saved = gep.groups()
            count = re.fullmatch(rf'sub nuw {word} ({SSA}), {re.escape(saved)}', definitions.get(length[1], ''))
            if (not count or not field_load(base, 'ptr', pointer_bytes)
                    or any(owners[value] != call for value in (base, pointer[1], length[1]))):
                raise ValueError('XMSS slice must use current signature data and subtract its saved start')
            saved_offsets.add(saved)
            total = count[1]
            [guard] = predecessors(call)
            fail, proceed = compared(guard, f'icmp ugt {word} {saved}, {total}')
            if proceed != call or '16slice_index_fail' not in blocks[fail]:
                raise ValueError('XMSS recovery must be guarded by the layer suffix bounds check')
            done = guard
            if guard not in loops:
                [done] = predecessors(guard)
                reaches = re.search(rf'(?m)^\s*br i1 ({SSA}), label', blocks[done])
                check = reaches and re.fullmatch(
                    rf'icmp (?:samesign )?ult {word} {re.escape(advance)}, ({SSA})', definitions[reaches[1]])
                if (not check or owners[check[1]] != done or definitions[check[1]] != definitions[table_count]
                        or successors(blocks[done]) != [guard, back]):
                    raise ValueError('XMSS recovery must follow its completed authentication loop')
            if done not in loops:
                raise ValueError('XMSS recovery does not follow a matching authentication loop')
            (committed, hp32), auth = loops.pop(done)
            if target.endswith('windows-msvc'):
                if definitions.get(total) != definitions.get(saved) or owners[total] != guard:
                    raise ValueError('XMSS recovery must reload the committed signature length')
            elif total != committed:
                raise ValueError('XMSS recovery must use its own authentication loop length commit')
            parameters = ('ptr', '%p') if target == 'aarch64-unknown-linux-gnu' and family == '8sha2_ops' else ('i32', hp32)
            seed = '%seed' if family == '8sha2_ops' else '%pk_seed'
            if (args[1:3] != (parameters, ('i32', '%index.i')) or args[6] != ('ptr', seed)
                    or owners.get('%index.i') != wots):
                raise ValueError('XMSS recovery must use the current layer index, parameters and seed')
            if auth not in reachable(start=returned, stop={back, wots}):
                raise ValueError('XMSS authentication must follow WOTS signing in the same layer')
        if loops or len(saved_offsets) != 1:
            raise ValueError('both XMSS recovery paths must use the same pre-WOTS length')
        [saved] = saved_offsets
        commit = check_wots_append(wots, result, returned, saved)
        prior = reachable(start=returned, stop={commit, back, wots})
        if any(auth in prior for auth in cached_auth + [auth for _, _, auth in xmss_appends]):
            raise ValueError('XMSS authentication must follow the WOTS signature append')

    load = re.compile(rf'(?m)^\s*({SSA}) = load atomic ([^,]+), ptr ({SSA}) (\w+), align (\d+)')
    visited = reachable()
    arrays = {'fors': 0, 'xmss': 0}
    xmss_loops = []
    xmss_appends = []
    for key in sorted(visited):
        atomic = re.findall(rf'(?m)^\s*{SSA} = load atomic [^\n]+', blocks[key])
        flag_loads = [line for line in atomic if not (target.startswith('x86_64-') and re.search(
            r'load atomic i8, ptr @_RNvNtNtNt\w+_6slhdsa6sha2563x8610has_avx5127STORAGE monotonic, align 1\b', line))]
        observations = [load.fullmatch(line.split(', !', 1)[0]) for line in flag_loads]
        if not all(observations):
            raise ValueError(f'unsupported atomic operation in {target} signature block {key}')
        for match in observations:
            tag, kind, addr, order, alignment = match.groups()
            if (kind, order, int(alignment)) != (scalar, 'acquire', align):
                raise ValueError('publication flag load changed type, order or alignment')
            row = addr
            if flag:
                row, = re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({SSA}), {word} {flag}', definitions[addr]).groups()
            if definitions[row].startswith('phi ptr '):
                loop = fors_loop(row, key)
                slot_kind = 'fors'
                arrays['fors'] += 1
            elif (index := re.fullmatch(
                    rf'getelementptr inbounds nuw \[{stride} x i8\], ptr ({SSA}), {word} (%slot[\w.]+)',
                    definitions[row])):
                read_base(index[1], 'xmss')
                slot_kind = 'xmss'
                xmss_loops.append(xmss_index(index[2], key))
                arrays['xmss'] += 1
                loop = None
            else:
                raise ValueError('publication readback does not use a FORS iterator or XMSS slot')
            equal, = re.findall(rf'(?m)^\s*({SSA}) = icmp eq {scalar} {re.escape(tag)}, {zero}\b', blocks[key])
            yes, no = re.search(rf'br i1 {re.escape(equal)}, label %({label}), label %({label})', blocks[key]).groups()
            if 'core6option13expect_failed' not in blocks[no]:
                raise ValueError('a noncomplete cell must exit through expect_failed')
            data = row
            if payload:
                data, = [reg for reg, rhs in definitions.items()
                         if rhs == f'getelementptr inbounds nuw i8, ptr {row}, {word} {payload}']
            copy = re.compile(rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]* ({SSA}), ptr [^,]* {re.escape(data)}, {word} {n}, i1 false\)')
            copies = [(block, match) for block in visited for match in copy.finditer(blocks[block])]
            if len(copies) != 1 or copies[0][0] in reachable((key, yes)):
                raise ValueError('the completed cell does not guard a copy of exactly its own payload')
            copy_block, match = copies[0]
            accesses[slot_kind].setdefault(key, []).append(tag + " = load atomic ")
            accesses[slot_kind].setdefault(copy_block, []).append(match[0])
            append = check_signature_append(yes, copy_block, match[1], match[0])
            if loop is not None:
                recovery = check_fors_slice(loop, (copy_block, append))
            else:
                _, _, height_back, height_end, hp32 = xmss_loops[-1]
                if copy_block != height_back:
                    raise ValueError('XMSS height loop must commit its payload before advancing')
                xmss_appends.append((height_end, (append[1], hp32), key))
    if arrays != {'fors': 1, 'xmss': 2}:
        raise ValueError('expected the FORS loop and both XMSS readback arms')
    (first, low, *_), (second, high, *_) = xmss_loops
    if first != second or len({first, low, high}) != 3:
        raise ValueError('XMSS readback needs two distinct height loops for the same layer')
    wots, result, returned, back, wots_address, calls, cached_auth = check_hypertree_root(recovery, first)
    check_layer_producer()
    cursor, advance, table_count = check_layer_cursor(recovery, wots, first)
    check_layer_addresses(wots, cursor, wots_address, calls)
    check_xmss_slices(wots, result, returned, back, calls, advance, table_count, cached_auth)
    return [SLOT_LIFETIME(blocks, kind, initialized[kind], uses) for kind, uses in accesses.items()]


def check_partition(body, stride, bits):
    word = f'i{bits}'
    loops = llvm_blocks(body)
    cleanup = [(label, code) for label, code in loops.items() if re.search(r'= select i1 .*ptr %gap_value', code)]
    if len(cleanup) != 2 or 'partition_hoare_branchy_cyclic' in body:
        raise ValueError('expected cyclic Lomuto partitions in the ordinary and equal-key cases')
    for label, code in cleanup:
        choice, done, saved, cursor = re.findall(
            rf'({SSA}) = select i1 ({SSA}), ptr ({SSA}), ptr ({SSA})', code)[0]
        end, = re.findall(rf'{done} = icmp eq ptr {cursor}, ({SSA})', code)
        branch, = re.findall(rf'br i1 {done}, label %([\w.]+partition_lomuto[\w.]+), label %{label}\b', code)
        if branch not in loops:
            raise ValueError('cleanup lost its normal exit')
        (ordinary, ordinary_next), = [(pred, value) for pred, value in phi_inputs(code, cursor).items()
                                      if pred != label]
        first = loops[ordinary]
        ordinary_right, = re.findall(
            rf'{ordinary_next} = getelementptr inbounds nuw i8, ptr ({SSA}), {word} {stride}\b', first)
        (predecessor, initial_right), = [(pred, value) for pred, value in phi_inputs(first, ordinary_right).items()
                                        if pred != ordinary]
        initial = loops[predecessor]
        handoff = ()
        for block_label, block, right, read, backedge in (
            (ordinary, first, ordinary_right, ordinary_right, ordinary), (label, code, cursor, choice, label),
        ):
            left, base, count = re.findall(
                rf'({SSA}) = getelementptr inbounds nuw \[{stride} x i8\], ptr ({SSA}), {word} ({SSA})', block)[0]
            next_cursor, = re.findall(rf'({SSA}) = getelementptr inbounds nuw i8, ptr {right}, {word} {stride}\b', block)
            inc, offset = re.findall(rf'({SSA}) = add {word} {count}, ({SSA})', block)[0]
            bit, = re.findall(rf'{offset} = zext i1 ({SSA}) to {word}', block)
            if not re.search(rf'{bit} = icmp u(?:lt|ge) i64', block):
                raise ValueError('partition count no longer advances by the comparison bit')
            copies = re.findall(
                rf'@llvm\.(memmove|memcpy)\.p0\.p0\.{word}\(ptr [^,]+ ({SSA}), ptr [^,]+ ({SSA}), {word} {stride}, i1 false\)', block)
            (move, gap, source), (copy, dest, value) = copies
            if (move, source, copy, dest, value) != ('memmove', left, 'memcpy', left, read):
                raise ValueError('cyclic copy operands or order changed')
            for value, following in ((gap, right), (right, next_cursor), (count, inc)):
                if phi_inputs(block, value).get(backedge) != following:
                    raise ValueError('partition backedge changed the gap, cursor, or comparison count')
            if block_label == ordinary:
                handoff = (base, right, inc)
                more, = re.findall(rf'({SSA}) = icmp ult ptr {next_cursor}, {end}\b', block)
                if not re.search(rf'br i1 {more}, label %{ordinary}, label %{label}\b', block):
                    raise ValueError('ordinary scan no longer hands off to cleanup at its end')
                pivot, = re.findall(rf'{base} = getelementptr inbounds nuw i8, ptr ({SSA}), {word} {stride}\b', initial)
                if (phi_inputs(block, gap).get(predecessor), phi_inputs(block, count).get(predecessor)) != (base, '0'):
                    raise ValueError('partition no longer starts with a gap at the first tail cell and count zero')
                if not re.search(rf'{initial_right} = getelementptr inbounds nuw i8, ptr {pivot}, {word} {2*stride}\b', initial):
                    raise ValueError('partition cursor no longer starts at the second tail cell')
                if not re.search(rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]+ {saved}, ptr [^,]+ {base}, {word} {stride}, i1 false\)', initial):
                    raise ValueError('first cell is no longer saved before the scan')
            elif (base, phi_inputs(block, gap).get(ordinary), phi_inputs(block, count).get(ordinary)) != handoff:
                raise ValueError('normal cleanup uses a different base, gap, or comparison count')


def check_merge(body, stride, bits):
    word = f'i{bits}'
    blocks = llvm_blocks(body)
    (loop_label, loop), = [(label, block) for label, block in blocks.items()
                           if re.search(r'%left_rev[\w.]* = phi ptr', block)]
    copy = rf'@llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]+ ({SSA}), ptr [^,]+ ({{source}}), {word} {stride}, i1 false\)'
    rounds, = re.findall(rf'({SSA}) = lshr {word} %v\.1, 1\b', body)
    stop, progress = re.findall(rf'({SSA}) = icmp eq {word} ({SSA}), {re.escape(rounds)}\b', loop)[0]
    count, = re.findall(rf'{re.escape(progress)} = add nuw nsw {word} ({SSA}), 1\b', loop)
    start, = [value for pred, value in phi_inputs(loop, count).items() if pred != loop_label]
    finish, = re.findall(rf'br i1 {re.escape(stop)}, label %([\w.]+), label %{re.escape(loop_label)}\b', loop)
    if start != '0' or phi_inputs(loop, count).get(loop_label) != progress:
        raise ValueError('merge loop does not take exactly len / 2 rounds')
    advances = []
    destinations = []
    for backward in (False, True):
        suffix = '_rev' if backward else ''
        left, = re.findall(rf'(%left{suffix}\.sroa[\w.]*) = phi ptr', loop)
        right, = re.findall(rf'(%right{suffix}\.sroa[\w.]*) = phi ptr', loop)
        lhs, = re.findall(rf'({SSA}) = load i64, ptr {re.escape(left)},', loop)
        rhs, = re.findall(rf'({SSA}) = load i64, ptr {re.escape(right)},', loop)
        less, = re.findall(rf'({SSA}) = icmp ult i64 {re.escape(lhs)}, {re.escape(rhs)}\b', loop)
        yes, no = (left, right) if backward else (right, left)
        picked, = re.findall(rf'({SSA}) = select i1 {re.escape(less)}, ptr {re.escape(yes)}, ptr {re.escape(no)}\b', loop)
        (dst, _), = re.findall(copy.format(source=re.escape(picked)), loop)
        step = -stride if backward else stride
        next_dst, = re.findall(rf'({SSA}) = getelementptr inbounds (?:nuw )?i8, ptr {re.escape(dst)}, {word} {step}\b', loop)
        if phi_inputs(loop, dst).get(loop_label) != next_dst:
            raise ValueError('merge destination no longer advances one record')
        destinations.append(next_dst)
        if backward:
            opposite, = re.findall(rf'({SSA}) = xor i1 {re.escape(less)}, true', loop)
            left_offset, = re.findall(rf'({SSA}) = sext i1 {re.escape(less)} to {word}', loop)
            right_offset, = re.findall(rf'({SSA}) = sext i1 {re.escape(opposite)} to {word}', loop)
            gep = rf'\[{stride} x i8\]'
        else:
            left_offset, = re.findall(rf'({SSA}) = select i1 {re.escape(less)}, {word} 0, {word} {stride}\b', loop)
            right_offset, = re.findall(rf'({SSA}) = select i1 {re.escape(less)}, {word} {stride}, {word} 0\b', loop)
            gep = 'inbounds nuw i8'
        updated = []
        for cursor, offset in ((left, left_offset), (right, right_offset)):
            moved, = re.findall(rf'({SSA}) = getelementptr {gep}, ptr {re.escape(cursor)}, {word} {re.escape(offset)}\b', loop)
            if phi_inputs(loop, cursor).get(loop_label) != moved:
                raise ValueError('merge source does not advance on its selected arm')
            updated.append(moved)
        advances.append(updated)
    (left_front, right_front), (left_back, right_back) = advances
    left_end, = re.findall(rf'({SSA}) = getelementptr i8, ptr {re.escape(left_back)}, {word} {stride}\b', body)
    right_end, = re.findall(rf'({SSA}) = getelementptr i8, ptr {re.escape(right_back)}, {word} {stride}\b', body)
    parity, = re.findall(rf'({SSA}) = and {word} %v\.1, 1\b', blocks[finish])
    even, = re.findall(rf'({SSA}) = icmp eq {word} {re.escape(parity)}, 0\b', blocks[finish])
    terminal, odd = re.findall(rf'br i1 {re.escape(even)}, label %([\w.]+), label %([\w.]+)', blocks[finish])[0]
    odd_block = blocks[odd]
    odd_pick, = re.findall(rf'({SSA}) = icmp ult ptr {re.escape(left_front)}, {re.escape(left_end)}\b', odd_block)
    odd_src, = re.findall(rf'({SSA}) = select i1 {re.escape(odd_pick)}, ptr {re.escape(left_front)}, ptr {re.escape(right_front)}\b', odd_block)
    (odd_dst, _), = re.findall(copy.format(source=re.escape(odd_src)), odd_block)
    if odd_dst != destinations[0]:
        raise ValueError('odd merge does not write the middle record')
    differences = []
    for front, end, on_left in ((left_front, left_end, True), (right_front, right_end, False)):
        yes, no = (stride, 0) if on_left else (0, stride)
        offset, = re.findall(rf'({SSA}) = select i1 {re.escape(odd_pick)}, {word} {yes}, {word} {no}\b', odd_block)
        moved, = re.findall(rf'({SSA}) = getelementptr inbounds nuw i8, ptr {re.escape(front)}, {word} {re.escape(offset)}\b', odd_block)
        mismatch, cursor = re.findall(rf'({SSA}) = icmp ne ptr ({SSA}), {re.escape(end)}\b', blocks[terminal])[0]
        if phi_inputs(blocks[terminal], cursor) != {finish: front, odd: moved}:
            raise ValueError('terminal cursor check uses a different merge cursor')
        differences.append(mismatch)
    first, second = map(re.escape, differences)
    bad, = re.findall(rf'({SSA}) = select i1 {first}, i1 true, i1 {second}\b', body)
    panic, = re.findall(rf'br i1 {re.escape(bad)}, label %([\w.]+), label %', body)
    if '22panic_on_ord_violation' not in blocks[panic]:
        raise ValueError('terminal cursor check no longer controls the ordering panic')


def check_budget(body, quicksort, bits):
    word = f'i{bits}'
    nonzero, = re.findall(rf'({SSA}) = or {word} %v\.1, 1\b', body)
    zeros, = re.findall(rf'({SSA}) = [^\n]*@llvm\.ctlz\.{word}\({word} {re.escape(nonzero)}, i1 true\)', body)
    if bits == 64:
        zeros, = re.findall(rf'({SSA}) = trunc nuw nsw i64 {re.escape(zeros)} to i32', body)
    doubled, = re.findall(rf'({SSA}) = shl nuw nsw i32 {re.escape(zeros)}, 1\b', body)
    limit, = re.findall(rf'({SSA}) = xor i32 {re.escape(doubled)}, {2*(bits-1)}\b', body)
    calls, = re.findall(rf'\bcall [^\n]*@{re.escape(quicksort)}\(([^\n]+)', body)
    if not re.search(rf'ptr [^\n]* null, i32 noundef {re.escape(limit)},', calls):
        raise ValueError('ipnsort did not pass the checked budget and an empty ancestor')


def check_median(body, name, stride, bits):
    word = f'i{bits}'
    blocks = llvm_blocks(body)
    test, = re.findall(rf'({SSA}) = icmp samesign ugt {word} %n, 7\b', blocks['start'])
    recurse, select = re.findall(rf'br i1 {re.escape(test)}, label %([\w.]+), label %([\w.]+)', blocks['start'])[0]
    branch = blocks[recurse]
    step, = re.findall(rf'({SSA}) = lshr {word} %n, 3\b', branch)
    four, = re.findall(rf'({SSA}) = shl nuw nsw {word} {re.escape(step)}, 2\b', branch)
    seven, = re.findall(rf'({SSA}) = mul nuw nsw {word} {re.escape(step)}, 7\b', branch)
    selection = blocks[select]
    ptrs = []
    weights = []
    for region in ('%0', '%1', '%2'):
        b, = re.findall(rf'({SSA}) = getelementptr inbounds nuw \[{stride} x i8\], ptr {region}, {word} {re.escape(four)}\b', branch)
        c, = re.findall(rf'({SSA}) = getelementptr inbounds nuw \[{stride} x i8\], ptr {region}, {word} {re.escape(seven)}\b', branch)
        result, = re.findall(rf'({SSA}) = [^\n]*@{re.escape(name)}\(ptr [^,]* {region}, ptr [^,]* {re.escape(b)}, ptr [^,]* {re.escape(c)}, {word} noundef {re.escape(step)}\)', branch)
        pointer, = [value for value in re.findall(rf'({SSA}) = phi ptr', selection)
                    if phi_inputs(selection, value) == {recurse: result, 'start': region}]
        weight, = re.findall(rf'({SSA}) = load i64, ptr {re.escape(pointer)},', selection)
        ptrs.append(re.escape(pointer))
        weights.append(re.escape(weight))
    a, b, c = ptrs
    wa, wb, wc = weights
    x, = re.findall(rf'({SSA}) = icmp ult i64 {wb}, {wa}\b', selection)
    y, = re.findall(rf'({SSA}) = icmp ult i64 {wc}, {wa}\b', selection)
    z, = re.findall(rf'({SSA}) = icmp ult i64 {wc}, {wb}\b', selection)
    first, = re.findall(rf'({SSA}) = xor i1 {re.escape(x)}, {re.escape(y)}\b', selection)
    second, = re.findall(rf'({SSA}) = xor i1 {re.escape(x)}, {re.escape(z)}\b', selection)
    other, = re.findall(rf'({SSA}) = select i1 {re.escape(second)}, ptr {c}, ptr {b}\b', selection)
    middle, = re.findall(rf'({SSA}) = select i1 {re.escape(first)}, ptr {a}, ptr {re.escape(other)}\b', selection)
    if not re.search(rf'ret ptr {re.escape(middle)}\b', selection):
        raise ValueError('pseudomedian does not return its selected address')


def check_quicksort(body, name, functions, stride, bits):
    word = f'i{bits}'
    blocks = llvm_blocks(body)
    limit, = re.findall(rf'(%limit\.sroa[\w.]*) = phi i32', body)
    reduced, = re.findall(rf'({SSA}) = add nsw i32 {re.escape(limit)}, -1\b', body)
    (loop, decrement), = [(label, block) for label, block in blocks.items() if f'{reduced} = add' in block]
    back, = [pred for pred, value in phi_inputs(decrement, limit).items() if value == reduced]
    if not re.search(rf'icmp eq i32 {re.escape(reduced)}, 0\b', blocks[back]):
        raise ValueError('quicksort right continuation does not test the decreased budget')
    eighth, length = re.findall(rf'({SSA}) = lshr {word} ({SSA}), 3\b', decrement)[0]
    small, = re.findall(rf'({SSA}) = icmp samesign ult {word} {re.escape(length)}, 64\b', decrement)
    _, recursive = re.findall(rf'br i1 {re.escape(small)}, label %([\w.]+), label %([\w.]+)', decrement)[0]
    median, = re.findall(rf'\bcall [^\n]*@([\w.]*11median3_rec[\w.]*)\([^\n]*{word} noundef {re.escape(eighth)}\)', blocks[recursive])
    check_median(functions[median], median, stride, bits)
    ancestor, = re.findall(rf'(%ancestor_pivot\.sroa[\w.]*) = phi ptr', decrement)
    (compare_label, compare), = [(label, block) for label, block in blocks.items()
                                 if re.search(rf'load i64, ptr {re.escape(ancestor)},', block)]
    old, = re.findall(rf'({SSA}) = load i64, ptr {re.escape(ancestor)},', compare)
    (test, candidate), = re.findall(rf'({SSA}) = icmp ult i64 ({SSA}), {re.escape(old)}\b', compare)
    candidate_ptr, = re.findall(rf'{re.escape(candidate)} = load i64, ptr ({SSA}),', compare)
    if not re.search(rf'{re.escape(candidate_ptr)} = getelementptr inbounds nuw i8, ptr {SSA}, {word} {SSA}\b', compare):
        raise ValueError('quicksort ancestor test does not load the selected record weight')
    ordinary, equal = re.findall(rf'br i1 {re.escape(test)}, label %([\w.]+), label %([\w.]+)', compare)[0]
    empty, = re.findall(rf'({SSA}) = icmp eq ptr {re.escape(ancestor)}, null', body)
    if not re.search(rf'br i1 {re.escape(empty)}, label %{re.escape(ordinary)}, label %{re.escape(compare_label)}\b', body):
        raise ValueError('a missing ancestor no longer defaults to ordinary partition')
    if ordinary == equal or f'label %{loop}' not in blocks[back]:
        raise ValueError('ordinary and equal-key partition routes changed')
    left, = [label for label, block in blocks.items() if re.search(rf'\bcall [^\n]*@{re.escape(name)}\([^\n]*ptr [^\n]* {re.escape(ancestor)}, i32 noundef {re.escape(reduced)},', block)]
    inherited, = [value for pred, value in phi_inputs(decrement, ancestor).items() if pred == back]
    (join_label, joined), = [(label, block) for label, block in blocks.items() if f'{inherited} = phi ptr' in block]
    next_ancestors = phi_inputs(joined, inherited)
    equal_exit, = [label for label, value in next_ancestors.items() if value == 'null']
    if left not in next_ancestors or not next_ancestors[left].startswith('%') or 'split_at_mut' not in left:
        raise ValueError('quicksort did not pass the placed pivot only on the ordinary right route')
    if not re.search(rf'= add nuw nsw {word} {SSA}, 1\b', blocks[equal_exit]):
        raise ValueError('equal-key partition no longer skips its pivot')

    # Stop at either completed partition or the common right continuation.
    # A bounds-check abort may terminate the path before reaching a producer.
    def producers(start):
        pending = [start]
        seen = set()
        found = set()
        while pending:
            label = pending.pop()
            if label in seen:
                continue
            seen.add(label)
            if label in (left, equal_exit, join_label):
                found.add(label)
            else:
                pending.extend(re.findall(r'\blabel %([\w.]+)', blocks[label]))
        return found

    if producers(ordinary) != {left} or producers(equal) != {equal_exit}:
        raise ValueError('ancestor branches reach the wrong right continuations')


def check(target, path, callbacks=None, initializers=None, native_callers=None, *,
          apple_runtime_sha3=False, digest_binding=None):
    llvm = path.read_text()
    functions = dict(re.findall(r'(?m)^define [^\n@]*@([\w.]+)\([^\n]*\{\n([\s\S]*?)^}', llvm))
    CELL_RESERVATIONS['check'](functions, target)
    digests, sponge, digest_callers = PURE_DIGEST(functions, target)
    if digest_binding is not None:
        digest_binding.update(digests=digests, sponge=sponge, callers=digest_callers)
    PUBLICATION_SET['check_packed_helpers'](llvm, functions, target)
    headers = PUBLICATION_SET['check_packed_headers'](llvm, functions, target)
    # The alternate Apple layouts are checked directly in the native hash and node replays.
    if not apple_runtime_sha3:
        PUBLICATION_SET['check_packed_hashes'](llvm, functions, target, headers)
        PUBLICATION_SET['check_packed_nodes'](llvm, functions, target, headers)
    aliases = dict(re.findall(r'(?m)^@([\w.]+) = [^\n]*\balias [^\n]*, ptr @([\w.]+)$', llvm))
    sorts = set()
    lifetime = ["import Parallel.CacheSlotLifetime", "open ParallelCached.SlotLifetime"]
    setters = set()
    backends = set()
    stride, bits = (24, 32) if target.startswith('i686-') else (32, 64)
    for family in ('8sha2_ops', '9shake_ops'):
        for n in ('10', '18', '20'):
            caller_name, = [name for name, body in functions.items()
                            if f'{family}16sign_from_digestKj{n}_' in name and '\n' in body]
            caller = functions[caller_name]
            check_job_collect(caller, stride, bits)
            initialized = check_publication_stores(caller, target, int(n, 16))
            lifetime.extend(check_publication_reads(caller, target, int(n, 16), initialized, family))
            setter = PUBLICATION_SET['arguments'](caller_name, functions, family, n, target, native_callers)
            if setter not in setters:
                backends.add(PUBLICATION_SET['check'](llvm, functions, setter, target, int(n, 16), callbacks, initializers))
                setters.add(setter)
            if not re.search(rf'icmp (?:samesign )?ult i{bits} {SSA}, 21\b', caller) or '11insert_tail' not in caller:
                raise ValueError(f'{target}: {family} insertion dispatch changed')
            calls = set(re.findall(r'\b(?:call|invoke) [^\n@]*@([\w.]*7ipnsort[\w.]*13sign_parallel3Job[\w.]*)\(', caller))
            sort, = calls
            sorts.add(aliases.get(sort, sort))
    checked = set()
    for sort in sorts:
        quicksort, = set(re.findall(r'\b(?:call|invoke) [^\n@]*@([\w.]*9quicksort9quicksort[\w.]*)\(', functions[sort]))
        check_budget(functions[sort], quicksort, bits)
        checked.add(aliases.get(quicksort, quicksort))
    for quicksort in checked:
        body = functions[quicksort]
        check_quicksort(body, quicksort, functions, stride, bits)
        check_partition(body, stride, bits)
        heap, = set(re.findall(r'\b(?:call|invoke) [^\n@]*@([\w.]*8heapsort8heapsort[\w.]*)\(', body))
        small, = set(re.findall(r'\b(?:call|invoke) [^\n@]*@([\w.]*18small_sort_general[\w.]*)\(', body))
        heap = functions[aliases.get(heap, heap)]
        small = functions[aliases.get(small, small)]
        if f'@llvm.umin.i{bits}' not in heap or '9sift_down' not in heap:
            raise ValueError(f'{target}: heapsort prefix or sift dispatch changed')
        if (not re.search(rf'icmp (?:samesign )?ult i{bits} {SSA}, 33\b', body)
                or not re.search(rf'icmp (?:samesign )?ugt i{bits} {SSA}, 7\b', small)
                or f'alloca [{48*stride} x i8]' not in small):
            raise ValueError(f'{target}: small-sort threshold, four-item seed, or scratch geometry changed')
        check_merge(small, stride, bits)
    # The ELF artifact checkers also call this function directly.
    FACADE["run"](["lake", "build", "Parallel.CacheSlotLifetime"], LEAN, stdout=subprocess.DEVNULL)
    FACADE["run"](["lake", "env", "lean", "--stdin"], LEAN, input="\n".join(lifetime), text=True)
    backend, = backends
    return backend


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', action='append', choices=TARGETS)
    parser.add_argument('--artifacts', type=Path, help='target-named release LLVM files emitted by the current gate')
    parser.add_argument('--stdlib-artifacts', type=Path, help='target-named LLVM files and optional objects from the pinned libstd archives')
    parser.add_argument('--callback-artifacts', type=Path, help='target-named native objects from the cached signer build')
    parser.add_argument('--apple-runtime-sha3', '--apple-runtime-hashes', action='store_true',
                        help='check the Apple release with target-feature=-sha3 and runtime SHA-3 dispatch')
    args = parser.parse_args()
    apple_runtime_sha3 = args.apple_runtime_sha3
    if apple_runtime_sha3:
        if args.target and args.target != ['aarch64-apple-darwin']:
            parser.error('--apple-runtime-sha3 requires aarch64-apple-darwin')
        targets = ('aarch64-apple-darwin',)
        rustc_options = ('-C', 'target-feature=-sha3')
        FACADE['run'](['python3', str(ROOT / 'scripts/check-apple-hybrid.py')], ROOT)
        FACADE['audit_theorems']('Cachepath.AppleHybrid', [
            'slhdsa.AppleHybrid.active_correct', 'slhdsa.AppleHybrid.permutation_correct',
        ])
    else:
        targets = args.target or TARGETS
        rustc_options = ()
    check_source()
    FACADE['run'](['lake', 'build', 'Parallel.CacheSlotLifetime', 'Parallel.CacheClaimFrames', 'Parallel.CacheCopyRegisters', 'Parallel.CachePublicRuntime', 'Parallel.CacheJobCollect',
                   'Parallel.CacheReadbackGeometry', 'Parallel.CacheArmTickets'], LEAN)
    FACADE['audit_theorems']('Parallel.CacheCopyRegisters', [f'ParallelCached.CopyProgram.{name}'
        for name in ('covers', 'operands_sound', 'store_value', 'transfers_sound', 'accepted_stores')])
    FACADE['audit_theorems']('Parallel.CacheClaimFrames', [
        'ParallelCached.ClaimOrder.Dispatch.' + name for name in ('machine', 'returned_queue', 'joined_count')
    ])
    FACADE['audit_theorems']('Parallel.CacheArmTickets', [
        'ParallelCached.ArmTickets.' + name for name in ('source_precedes', 'source_index', 'history', 'returned_queue', 'prefix_order', 'retirement')
    ])
    FACADE['audit_theorems']('Parallel.CacheClaimMachine', [
        'ParallelCached.ClaimOrder.Run.' + name for name in ('holds_current', 'counter_word', 'history', 'returned_queue')
    ])
    FACADE['audit_theorems']('Parallel.CacheClaimOrder', [
        'ParallelCached.ClaimOrder.' + name for name in ('ticket', 'distinct', 'exhausted_prefix',
                                                     'count_le', 'returned_exhausts_once')
    ])
    FACADE['audit_theorems']('Parallel.CacheSlotLifetime', [
        'ParallelCached.SlotLifetime.' + name for name in
        ('checked_walk', 'access_live', 'closed_suffix', 'checked_return')
    ])
    if any(target in ('i686-unknown-linux-gnu', 'powerpc64-unknown-linux-gnu') for target in targets):
        FACADE['run'](['lake', 'build', 'Parallel.ScalarSponge', 'Cachepath.ParallelFillPlan'], LEAN)
        FACADE['audit_theorems']('Cachepath.ParallelFillPlan', [
            'slhdsa.cache.builder.workers.fill.runtimePlan_spec',
            'slhdsa.cache.builder.workers.fill.bounds',
            'slhdsa.cache.builder.workers.fill.assemble_join',
            'slhdsa.cache.builder.workers.fill.assemble_rows',
        ])
        FACADE['audit_theorems']('Parallel.PoolRetirement', [
            'ParallelPool.Lease.Worker.Interleaving.native_decrement',
            'ParallelPool.Lease.Worker.Interleaving.native_mark_failed',
        ])
        FACADE['audit_theorems']('Parallel.PoolJoinHandoff', [
            'ParallelPool.JoinWake.futex_sequence_changed',
            'ParallelPool.JoinWake.fair_guard_completion',
        ])
        FACADE['audit_theorems']('Parallel.ScalarSponge', [
            'Spec.Keccak.feed_below_rate', 'Spec.Keccak.feed_fills_rate',
            'Spec.Keccak.feed_split_rate', 'Spec.Keccak.finalize_padding',
            'Spec.Keccak.feed_aligned_word', 'Spec.Keccak.feed_word_suffix',
            'Spec.Keccak.squeeze_step_below_rate', 'Spec.Keccak.squeeze_step_at_rate',
        ])
        FACADE['audit_theorems']('Parallel.ScalarForsGeometry', [
            'slhdsa.ParallelScalarFors.native_fors_leaf',
            'slhdsa.ParallelScalarFors.native_fors_parent',
            'slhdsa.Shake.fors_node_spec',
        ])
        FACADE['audit_theorems']('Parallel.CacheXmssTicket', [
            'CacheopsRust.cache.parallelSign.native_xmss_leaf',
            'CacheopsRust.cache.parallelSign.native_xmss_parent',
            'CacheopsRust.cache.parallelSign.native_wots_chain',
            'CacheopsRust.cache.parallelSign.native_wots_public_key',
            'slhdsa.Shake.wots_pk_gen_spec', 'slhdsa.Shake.xmss_node_spec', 'slhdsa.Shake.chain_spec',
        ])
        PUBLICATION_INITIALIZER['KECCAK']['check_projection'](LEAN)
    FACADE['audit_theorems']('Parallel.CacheJobCollect', [
        'ParallelCached.JobCollect.collect_bytes', 'ParallelCached.JobCollect.collect_records',
        'ParallelCached.JobCollect.iteration_ranges',
        'ParallelCached.JobCollect.allocation_and_len', 'ParallelCached.JobCollect.publication_group_ranges',
        'ParallelCached.JobCollect.xmss_nonempty', 'ParallelCached.JobCollect.fors_empty',
        'ParallelCached.JobCollect.publication_rows',
    ])
    FACADE['audit_theorems'](PROOF, [f'ParallelCached.SortPartition.{name}' for name in
                                   ('advance_ranges', 'comparisons_read_unmoved', 'partition_perm', 'place_pivot_perm')])
    FACADE['audit_theorems']('Shakebatch.ForsNodes', [
        'slhdsa.ShakeBatch.header_spec',
        'slhdsa.ShakeBatch.addressWord_eq',
        'slhdsa.ShakeBatch.short_layout',
        'slhdsa.ShakeBatch.short_fips',
        'slhdsa.ShakeBatch.pair_fips',
        'slhdsa.ShakeBatch.fors_secrets',
        'slhdsa.ShakeBatch.left_indices',
        'slhdsa.ShakeBatch.right_indices',
        'slhdsa.ShakeBatch.fors_nodes',
    ])
    FACADE['audit_theorems']('Parallel.CacheShakeValues', [
        'slhdsa.ShakeBatch.sibling_eq',
        'CacheopsRust.cache.parallelSign.shakePlan.group_level_values',
        'CacheopsRust.cache.parallelSign.shakePlan.group_secrets_values',
    ])
    FACADE['audit_theorems']('Parallel.CacheShakeWrites', [
        'CacheopsRust.cache.parallelSign.shakePlan.packed_small_writes',
        'CacheopsRust.cache.parallelSign.shakePlan.scalar_level_writes',
        'CacheopsRust.cache.parallelSign.shakePlan.scalar_small_writes',
    ])
    FACADE['audit_theorems']('Parallel.ScalarForsGeometry', [
        'slhdsa.ParallelScalarFors.sibling_room',
    ])
    FACADE['audit_theorems']('Parallel.CacheXmssTicket', [
        'CacheopsRust.cache.parallelSign.xmss_table_ticket_fips',
        'CacheopsRust.cache.parallelSign.xmss_ticket_fips',
    ])
    FACADE['audit_theorems']('Parallel.CachePublicRuntime', [
        'ParallelCached.SortFallback.heapsort_perm', 'ParallelCached.SortFallback.heap_word_bounds',
        'ParallelCached.SortFallback.insertRange_perm', 'ParallelCached.SortFallback.shift_copy_bounds',
        'ParallelCached.SortSmall.sort4_perm', 'ParallelCached.SortSmall.prepared_merge_perm',
        'ParallelCached.SortSmall.merge_round_bounds', 'ParallelCached.SortSmall.meeting_counts',
        'ParallelCached.SortMerge.terminal_cursors', 'ParallelCached.SortOrder.prepare_ordered',
        'ParallelCached.SortOrder.prepared_cursors', 'ParallelCached.SortDriver.small_returns',
        'ParallelCached.SortPivot.choose_bound', 'ParallelCached.SortDriver.partitionAt_returns',
        'ParallelCached.SortPivot.choose_record_bounds',
        'ParallelCached.SortDriver.release_budget_32', 'ParallelCached.SortDriver.release_budget_64',
        'ParallelCached.SortDriver.quickAt_returns', 'ParallelCached.SortDriver.sortAt_returns',
        'ParallelCached.SortDriver.Execution.perm', 'CacheopsRust.cache.parallelSign.CacheRuntime.ofObservedSort',
        'CacheopsRust.cache.parallelSign.modeled_weighted_sort_observed',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.publication_start',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.PostJoin.Observation.read_cell',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.trace_publication',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.trace_cell_persists',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.ObservedExecution.returned_with_publications',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.ReturnedPublications.writes',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.PublicationMove.actor_unique',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.ReturnedPublications.publication_unique',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.ReturnedPublications.unique_writer',
        'CacheopsRust.cache.parallelSign.CachePoolHeap.returned_publication',
        'CacheopsRust.cache.parallelSign.CellArray.Valid.row_ranges',
        'CacheopsRust.cache.parallelSign.PhysicalObservation.cells_disjoint',
        'CacheopsRust.cache.parallelSign.PhysicalObservation.readHeap_eq',
        'CacheopsRust.Public.parallel_physical_digest_correct',
        'CacheopsRust.Public.parallel_sign_cached', 'CacheopsRust.Public.parallel_sign_internal',
        'CacheopsRust.Public.parallel_sign_internal_mut',
        'ParallelOnceRead.Uncontended.Step.projects', 'ParallelOnceRead.Uncontended.get_projects',
        'ParallelOnceRead.Uncontended.retry_then_publish', 'ParallelOnceRead.Uncontended.Trace.visible_after_release',
        'ParallelOnceRead.Uncontended.exclusive_retries_publish',
        'ParallelOnceRead.Uncontended.Initialize.effects', 'ParallelOnceRead.Uncontended.Initialize.uncontended',
        'ParallelOnceRead.stack_option_disjoint',
        'ParallelOnceRead.cached_squeeze_prefix',
        'ParallelOnceRead.grouped_fors_cell',
        'ParallelOnceRead.scalar_fors_cell_span',
        'ParallelOnceRead.Uncontended.Initialize.tagged_digest',
        'ParallelOnceRead.Uncontended.Initialize.from_written_bytes',
        'CacheopsRust.Public.parallel_observed_sort_digest_correct', 'CacheopsRust.Public.parallel_modeled_sort_digest_correct',
    ])
    FACADE['audit_theorems']('Cachepath.RawProgram', [
        'CacheopsRust.Public.raw_digest_spec',
        'CacheopsRust.Public.source_sign_internal', 'CacheopsRust.Public.source_sign_internal_mut',
        'CacheopsRust.Public.scalar_sign_internal_spec', 'CacheopsRust.Public.scalar_sign_internal_mut_spec',
    ])
    FACADE['audit_theorems']('Cachepath.Public', [
        'CacheopsRust.Public.compatible', 'CacheopsRust.Public.layer_lookup', 'CacheopsRust.Public.sign_cached_spec',
        'slhdsa.cache.endtoend.layer_d2_tree_index_spec',
        'slhdsa.cache.endtoend.lookup_hit_built', 'slhdsa.cache.endtoend.lookup_d2_spec',
    ])
    FACADE['audit_theorems']('Cachesearch.Proof', ['slhdsa.cache.lookup'])
    FACADE['audit_theorems']('Cachepath.Mutation', ['CacheopsRust.cache.mutation.lookup_or_populate_safe'])
    FACADE['audit_theorems']('Parallel.CacheReadbackGeometry', [
        'CacheopsRust.cache.parallelSign.' + name for name in (
            'fors_empty_cursor', 'fors_cursor_step', 'xmss_slot_bound', 'xmss_index_fits',
            'PhysicalReturn.xmss_cell', 'PhysicalReturn.fors_cell', 'signature_payload_append',
            'fors_recovery_slice', 'cached_root_address', 'xmss_recovery_slice', 'layer_cursor_readback',
            'layer_producer_step', 'layer_producer_capacity', 'cached_auth_machine_index',
            'digest_byte_fold', 'digest_two_bytes', 'digest_tree_mask', 'pure_digest_frame', 'short_pure_frame_capacity',
            'scalar_shake_digest_segments', 'penultimate_digest_bits', 'penultimate_row_equal',
            'penultimate_scan_step', 'penultimate_move_ranges', 'builder_leaf_step', 'builder_parent_ranges',
            'builder_pool_route', 'builder_cold_pool_route', 'builder_failed_worker_probe',
            'builder_allocation_fits', 'builder_zero_vec_bytes',
            'builder_chunk_count_bound', 'builder_chunk_max', 'builder_worker_handoff', 'builder_notify_fold',
            'builder_chunk_allocation_bytes', 'builder_chunk_leaf_geometry',
            'builder_joined_slot', 'builder_joined_leaf', 'builder_joined_array',
            'builder_notify_sequence', 'builder_claim_counter_bound', 'builder_chunk_range', 'builder_slot_flag_span',
            'builder_ticket_projection', 'builder_slot_array_deallocation', 'builder_unwind_suffix',
            'builder_missing_slot_advance', 'builder_copy_endpoint', 'builder_chunk_option',
        )
    ])
    FACADE['audit_theorems']('Cachepath.PublicDigest', [
        'CacheopsRust.Public.sha2_digest_spec', 'CacheopsRust.Public.shake_digest_spec',
    ])
    FACADE['audit_theorems']('Parallel.CacheHypertree', [
        'slhdsa.ParallelCachedRead.layer_wots_fips',
        'slhdsa.ParallelCachedRead.recover_layer_fips',
        'CacheopsRust.cache.parallelSign.hypertree_fips',
        'CacheopsRust.cache.parallelSign.layer_table',
        'slhdsa.cache.root',
        'slhdsa.cache.path',
        'slhdsa.cache.cached_xmss',
    ])
    with tempfile.TemporaryDirectory(prefix='cached-sort-partition-') as tmp:
        work = Path(tmp)
        crate = None
        sysroot = Path(subprocess.check_output(['rustc', '+' + TOOLCHAIN, '--print', 'sysroot'], text=True).strip())
        version = subprocess.check_output(['rustc', '+' + TOOLCHAIN, '-vV'], text=True)
        host, = re.findall(r'(?m)^host: (\S+)$', version)
        stdlib = work / 'stdlib'
        stdlib.mkdir()
        geometry = DIGEST_DECODER['parameter_sets'](ROOT / 'rust/src/params.rs')
        for target in targets:
            check_readback_layout(target, work)
            path = (args.artifacts or work) / f'{target}.ll'
            if args.artifacts is None:
                crate = crate or prepare(work)
                emit(crate, target, path, rustc_options)
            callbacks = {}
            initializers = {}
            native_callers = {}
            digest_binding = {}
            backend = check(target, path, callbacks, initializers, native_callers,
                            apple_runtime_sha3=apple_runtime_sha3, digest_binding=digest_binding)
            if (sorted(callbacks.values()) != [16,16,24,24,32,32]
                    or sorted(entry[0] for entry in initializers.values()) != [16,24,32]
                    or len(native_callers)!=12):
                raise ValueError(f'{target}: expected a native initializer and both callback symbols at each payload width')
            native_signer = (args.callback_artifacts or path.parent) / f'{target}.o'
            if not native_signer.exists():
                crate = crate or prepare(work)
                fresh_path = work / f'{target}.ll'
                emit(crate, target, fresh_path, rustc_options)
                fresh_callbacks = {}
                fresh_initializers = {}
                fresh_callers = {}
                fresh_digest_binding = {}
                if (check(target, fresh_path, fresh_callbacks, fresh_initializers, fresh_callers,
                          apple_runtime_sha3=apple_runtime_sha3, digest_binding=fresh_digest_binding) != backend
                        or fresh_callbacks != callbacks or fresh_initializers != initializers
                        or fresh_callers != native_callers or fresh_digest_binding != digest_binding):
                    raise ValueError('rebuilt cached signer changed the selected digest or Once symbols')
                native_signer = fresh_path.with_suffix('.o')
            objdump = sysroot / 'lib/rustlib' / host / 'bin/llvm-objdump'
            POOL_READBACK['check'](sysroot, host, target, native_signer, path, work, PUBLICATION_CALLBACK)
            PUBLICATION_INITIALIZER['check'](objdump,objdump.with_name('llvm-readobj'),target,native_signer,
                                              initializers,native_callers, geometry=geometry,
                                              digest_binding=(digest_binding['digests'], digest_binding['sponge'],
                                                              digest_binding['callers']))
            if target in ('i686-unknown-linux-gnu', 'powerpc64-unknown-linux-gnu'):
                print(f'{target}: scalar SHAKE digest, Sponge, Keccak, FORS, XMSS, WOTS public key and publications checked',
                      flush=True)
            if target.startswith(('aarch64-', 'x86_64-')):
                names = set(re.findall(r'(?m)^define [^\n@]*@([\w.]+)\(', path.read_text()))
                PUBLICATION_NATIVE_NODES['check'](objdump, native_signer, target, names,
                                                  apple_runtime_sha3=apple_runtime_sha3)
                if apple_runtime_sha3:
                    PUBLICATION_NATIVE_HASHES['check_apple_runtime'](objdump, native_signer, names)
                    print(f'{target}: native packed hashes checked with cold and warm SHA-3 detection', flush=True)
                else:
                    PUBLICATION_NATIVE_HASHES['check'](objdump, native_signer, target, names)
                PUBLICATION_NATIVE_HEADER['check'](objdump, native_signer, target, names)
                PUBLICATION_NATIVE_GROUP['check'](objdump, native_signer, target, names)
                if target == 'aarch64-unknown-linux-gnu':
                    symbol = PUBLICATION_NATIVE_WORKER_ARGS['LINUX_FETCH_ADD']
                    helpers = PUBLICATION_AARCH64['linux_helpers'](sysroot, host, work, (symbol,))
                    PUBLICATION_NATIVE_WORKER_ARGS['check_linux_claim_helper'](*helpers[symbol])
                setters = {width: setter for setter, (width, _, _) in initializers.items()}
                PUBLICATION_NATIVE_WORKER_ARGS['check'](objdump, native_signer, target, names, setters,
                                                        apple_runtime_sha3=apple_runtime_sha3)
                print(f'{target}: native packed SHAKE headers, FORS node paths and mixed worker loop checked',
                      flush=True)
            copy_checks = ["import Parallel.CacheCopyRegisters", "open ParallelCached.CopyProgram"]
            for member,width in callbacks.items():
                replay = PUBLICATION_CALLBACK['check'](objdump,target,member,native_signer,width)
                copy_checks.extend(PUBLICATION_CALLBACK['coverage'](width, replay))
            FACADE['run'](['lake','env','lean','--stdin'], LEAN, input='\n'.join(copy_checks), text=True)
            if args.stdlib_artifacts is None:
                std_ir = PUBLICATION_BACKEND['extract'](sysroot, host, target, stdlib)
            else:
                std_ir = args.stdlib_artifacts / f'{target}.ll'
            PUBLICATION_BACKEND['check'](std_ir.read_text(), target, backend)
            obj = std_ir.with_suffix('.o')
            if not obj.exists():
                std_ir = PUBLICATION_BACKEND['extract'](sysroot, host, target, stdlib)
                obj = std_ir.with_suffix('.o')
            if target in ('i686-unknown-linux-gnu', 'powerpc64-unknown-linux-gnu'):
                PUBLICATION_SCALAR_PARK['check_target'](objdump.with_name('llvm-readobj'),target,native_signer,obj,std_ir)
                PUBLICATION_SCALAR_GUARD['check_target'](objdump,objdump.with_name('llvm-readobj'),target,native_signer,obj)
                PUBLICATION_SCALAR_VEC['check_backend'](objdump,objdump.with_name('llvm-readobj'),target,native_signer,obj,backend)
            if target.startswith('aarch64-'):
                PUBLICATION_AARCH64['check'](sysroot, host, target, backend, obj, stdlib)
            else:
                objdump = sysroot / 'lib/rustlib' / host / 'bin/llvm-objdump'
                if target.startswith(('x86_64-', 'i686-')):
                    PUBLICATION_X86['check'](objdump, target, backend, obj)
                elif target.startswith('powerpc64-'):
                    PUBLICATION_POWERPC['check'](objdump, backend, obj)
                else:
                    raise ValueError(f'no native Once projection for {target}')
            call_count = sum(count for _,count in native_callers.values())
            print(f'{target}: six cached signers and {call_count} native calls checked from option writes through Once return',
                  flush=True)


if __name__ == '__main__':
    main()
