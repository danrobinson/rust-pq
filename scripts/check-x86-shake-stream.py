#!/usr/bin/env python3
"""Replay the x86 SHAKE streaming backend and check its compiled memory accesses."""
import argparse
import ast
import difflib
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE / 'check-cache-native-hash.py'))
facade = shared['common']['facade']
ROOT, LEAN = facade['ROOT'], facade['LEAN']
TARGETS = facade['X86_HOSTS']
PREFIX = 'crate::shake256::stream_x86::'
PROBES = {'sha256.x86.avx512_available'}
RC_SUFFIX = '_75a70565bc9cfa894c627d92cf244a9f'
RC_PREFIX = {'x86_64-apple-darwin': 'l_alloc', 'x86_64-unknown-linux-gnu': '.Lalloc',
             'x86_64-pc-windows-msvc': 'alloc'}
RAW = {'core.core_arch.x86.__m512i'}
BULK = RAW | PROBES | {
    'core.core_arch.x86.avx512f._mm512_' + s for s in ('maskz_loadu_epi64', 'xor_si512')
} | {
    'core.ptr.const_ptr.RawPtrConstT.add', 'core.ptr.const_ptr.RawPtrConstT.cast',
    'core.slice.Slice.as_ptr', 'shake256.stream_x86.even', 'shake256.stream_x86.odd',
    'shake256.stream_x86.write_row',
}
DIAGONAL = RAW | {'core.array.Array.map', 'core.intrinsics.transmute'} | {
    'core.core_arch.x86.avx512f._mm512_' + s for s in (
        'mask_blend_epi64', 'mask_xor_epi64', 'permutexvar_epi64', 'rol_epi64', 'rolv_epi64',
        'set1_epi64', 'ternarylogic_epi64', 'xor_si512',
    )
}


def source(target, folder):
    rust = (ROOT / 'rust/src/shake256/stream_x86.rs').read_text()
    row = re.search(r'(?ms)^unsafe fn write_row\(.*?^\}', rust)
    if row is None or ' '.join(row[0].split()) != (
        'unsafe fn write_row(state: &mut [u64; 25], y: usize, row: V) { '
        'unsafe { _mm512_mask_storeu_epi64(state.as_mut_ptr().add(5 * y).cast(), 31, row) } }'
    ):
        raise ValueError('the masked state update changed')
    for pkg, ns, roots, cuts, externs in (
        ('Kgridbulk', 'KgridbulkRust', ('blocks',),
         (*[PREFIX + sym for sym in ('even', 'odd', 'write_row')], 'crate::sha256::x86::avx512_available'), BULK),
        ('Kdiag', 'KdiagRust', ('even', 'odd'), (), DIAGONAL),
    ):
        fresh = shared['extract'](target, folder / pkg, tuple(PREFIX + fn for fn in roots), cuts,
                                  features='parallel')
        for name in ('Types.lean', 'Funs.lean'):
            shared['same'](fresh, pkg, ns, name)
        actual = {name for path in fresh.glob('*External_Template.lean') for name in
                  re.findall(r'^axiom ([\w.]+)', path.read_text(), re.M)}
        if actual != externs:
            raise ValueError(f'{target} {pkg}: changed external bindings {actual ^ externs}')
        print(f'{target}: matched {pkg} and its primitive boundary', flush=True)


def projection(assembly):
    body = re.search(r'(?m)^_\w+stream_x866absorb:\n([\s\S]*?)(?=^\s*\.(?:cfi_endproc|seh_endproc))', assembly)
    if not body:
        raise ValueError('missing worker SHAKE absorber assembly')
    result = []
    for raw in body[1].splitlines():
        line = ' '.join(raw.split())
        if not line or re.match(r'^(?:\.(?!LBB)|Lfunc_)', line):
            continue
        if line.startswith('v') and not line.startswith('vmovdqu64 '):
            # Keep other non-stack/non-constant memory accesses and vector
            # instructions with a GPR or opmask destination.
            dest = line.rsplit(', ', 1)[-1]
            ordinary_vector = re.match(r'^[xyz]mm\d+$', dest.lstrip('%')) or ' {%k' in dest
            memory = '(' in line and '%rip' not in line and '%rsp' not in line
            if not memory and (ordinary_vector or line == 'vzeroupper' or '%rsp' in line):
                continue
        result.append(re.sub(r'\.?LBB\d+_', 'L', line))
    return result


def expected_projection(target):
    windows, apple = 'windows' in target, 'apple' in target
    state, data, mask_byte, mask_source = ('rcx', 'r8', 'r9b', 'r9d') if windows else ('rdi', 'rsi', 'cl', 'ecx')
    rows = ('rcx', 'r10', 'r11', 'rsi', 'rdi') if windows else ('rdi', 'r8', 'r9', 'r10', 'r11')
    values = (9, 10, 11, 13, 12) if windows else (25, 26, 27, 29, 28)
    loop, rounds, restore = (3, 4, 5) if windows else (2, 3, 6)
    pre = (['pushq %rsi', 'pushq %rdi', 'pushq %rbx', 'subq $160, %rsp',
            'movq %r8, %rax', 'movq %rdx, %r8'] if windows else ['movq %rdx, %rax'])
    pre.extend([f'movb $31, %{mask_byte}', f'kmovw %{mask_source}, %k1'])
    for index, (row, value) in enumerate(zip(rows, values)):
        offset = 40 * index
        if index:
            pre.append(f'leaq {offset}(%{state}), %{row}')
        pre.append(f'vmovdqu64 {offset if offset else ""}(%{state}), %zmm{value} {{%k1}} {{z}}')
    pre.extend(['movabsq $-1085102592571150095, %rdx', 'mulq %rdx', 'movq %rdx, %rax',
                'shrq $7, %rax', 'andq $-128, %rdx', 'leaq (%rdx,%rax,8), %rax',
                'cmpq $136, %rax', f'jb L{restore}'])
    if apple:
        pre.extend(['pushq %rbp', 'movq %rsp, %rbp'])
    if not windows:
        pre.append('pushq %rbx')
    rc = RC_PREFIX[target] + RC_SUFFIX
    pre.extend([f'kmovw %{mask_source}, %k1', 'movb $3, %dl', 'kmovw %edx, %k2',
                f'leaq {rc}(%rip), %rdx',
                'movb $2, %bl', 'kmovw %ebx, %k3', 'movb $4, %bl', 'kmovw %ebx, %k4',
                'movb $1, %bl', 'kmovw %ebx, %k5', f'L{loop}:'])
    temp = 14 if windows else 2
    for offset in (0, 40, 80, 120):
        mask_reg = 1 if offset < 120 else 2
        if offset == 120:
            pre.append('addq $-136, %rax')
        pre.append(f'vmovdqu64 {offset if offset else ""}(%{data}), %zmm{temp} {{%k{mask_reg}}} {{z}}')
    pre.extend([f'addq $136, %{data}', 'movl $8, %ebx', f'L{rounds}:',
                f'vmovq -8(%rbx,%rdx), %xmm{3 if windows else 7}', 'vmovq (%rbx,%rdx), %xmm2',
                'addq $16, %rbx', 'cmpq $200, %rbx', f'jne L{rounds}', 'cmpq $135, %rax', f'ja L{loop}'])
    if not windows:
        pre.append('popq %rbx')
    if apple:
        pre.append('popq %rbp')
    pre.extend([f'L{restore}:', f'kmovw %{mask_source}, %k1'])
    pre.extend(f'vmovdqu64 %zmm{value}, (%{row}) {{%k1}}' for row, value in zip(rows, values))
    if windows:
        pre.extend(['addq $160, %rsp', 'popq %rbx', 'popq %rdi', 'popq %rsi'])
    return [*pre, 'retq']


def check_assembly(assembly, target):
    actual = projection(assembly)
    expected = expected_projection(target)
    if actual != expected:
        raise ValueError(f'{target}: absorber memory and branch projection changed\n' +
                         '\n'.join(difflib.unified_diff(expected, actual)))
    symbol = re.escape(RC_PREFIX[target] + RC_SUFFIX)
    table = re.search(rf'(?m)^{symbol}:\n\s*\.ascii\s+("[^\n]+")$', assembly)
    rust = (ROOT / 'rust/src/shake256.rs').read_text()
    constants = re.search(r'(?s)const RC: \[u64; 24\] = \[(.*?)\];', rust)
    if not table or not constants:
        raise ValueError(f'{target}: missing round constant table')
    values = re.findall(r'0x[0-9a-fA-F_]+', constants[1])
    expected_bytes = b''.join(int(v, 16).to_bytes(8, 'little') for v in values)
    if len(values) != 24 or ast.literal_eval('b' + table[1]) != expected_bytes:
        raise ValueError(f'{target}: round constant table changed')


def check_assembly_file(path, target):
    asm = path.read_text()
    check_assembly(asm, target)
    start = re.search(r'(?m)^_\w+stream_x866absorb:\n', asm).end()
    for before, after in (('$31, %', '$63, %'), ('$3, %dl', '$7, %dl'),
                          ('addq\t$-136, %rax', 'addq\t$-128, %rax'), ('leaq\t160(', 'leaq\t168(')):
        changed = asm[start:].replace(before, after, 1)
        if changed == asm[start:]:
            raise ValueError(f'{target}: missing mutation site {before}')
        try:
            check_assembly(asm[:start] + changed, target)
        except ValueError:
            continue
        raise ValueError(f'{target}: mutation survived: {before}')
    print(f'{target}: checked absorber memory and branch operands and four negative controls', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', action='append', choices=TARGETS)
    parser.add_argument('--assembly', type=Path, help='replay release assembly from target-named .s files')
    parser.add_argument('--assembly-only', action='store_true')
    parser.add_argument('--toolchain', default='nightly-2026-09-17')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='x86-shake-stream-') as directory:
        temp = Path(directory)
        for target in args.target or TARGETS:
            if not args.assembly_only:
                source(target, temp / target)
            if args.assembly:
                assembly = args.assembly / (target + '.s')
            else:
                assembly = temp / (target + '.s')
                subprocess.run(['cargo', '+' + args.toolchain, 'rustc', '--release', '--locked', '--lib',
                                '--features', 'parallel', '--target', target, '--', f'--emit=asm={assembly}'],
                               cwd=ROOT / 'rust', env={**os.environ, 'CARGO_TARGET_DIR': str(temp / 'cargo')}, check=True)
            check_assembly_file(assembly, target)
    facade['run'](['lake', 'build', 'Kgridbulk.MachineMemory', 'Kxouter.Top'], LEAN)
    facade['audit_theorems']('Kgridbulk.MachineMemory', [f'slhdsa.Kgridbulk.MachineMemory.{name}' for name in
                             ('state_access', 'block_access', 'quotient', 'loop_budget', 'input_access_at', 'round_table_access')])
    facade['audit_theorems']('Kxouter.Top', ['slhdsa.Kgridbulk.blocks_fips', 'slhdsa.PlatformShake.X86.absorb'])
    print('Lean checked the x86 SHAKE absorber, memory bounds and loop arithmetic.')


if __name__ == '__main__':
    main()
