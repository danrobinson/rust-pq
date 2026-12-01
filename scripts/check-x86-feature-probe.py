#!/usr/bin/env python3
"""Check the AVX-512 detector and its SHAKE consumer on each hosted x86 ABI."""
import argparse
import difflib
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
facade = runpy.run_path(str(HERE / 'check-platform-facade.py'))
ROOT, LEAN, TARGETS = (facade[key] for key in ('ROOT', 'LEAN', 'X86_HOSTS'))
INIT = '10has_avx5128init_get10init_inner'
CACHE = '10has_avx5127STORAGE'
READ = '7__xgetbv'
ABSORB = '10stream_x866absorb'


def symbol(asm, suffix):
    names = re.findall(rf'(?m)^(_{{1,2}}RN\w*{suffix}):$', asm)
    if len(names) != 1:
        raise ValueError(f'expected one {suffix} label')
    return names[0]


def body(asm, name):
    rest = asm.split(f'\n{name}:\n', 1)[1]
    text = re.split(r'(?m)^\s*\.(?:cfi_endproc|seh_endproc|def)\b', rest, maxsplit=1)[0]
    lines = [' '.join(row.split()) for row in text.splitlines()]
    return [re.sub(r'\.?LBB\d+_2', 'skip', row) for row in lines if row and
            not row.startswith(('#', '.cfi', '.seh', '.size', '.Lfunc_', 'Lfunc_'))]


def check_asm(asm, target):
    init, cache, read = (symbol(asm, name) for name in (INIT, CACHE, READ))
    windows, apple = 'windows' in target, 'apple' in target
    read_frame = ['pushq %rbp', 'movq %rsp, %rbp'] if apple else []
    read_body = [*read_frame, 'xorl %ecx, %ecx', 'xgetbv', 'shlq $32, %rdx', 'orq %rdx, %rax',
                 *(['popq %rbp'] if apple else []), 'retq']
    if body(asm, read) != read_body:
        raise ValueError(f'{target}: XGETBV no longer reads XCR0 with index 0')
    if not re.search(rf'(?m)^{cache}:\n\s*\.byte\s+255$', asm):
        raise ValueError(f'{target}: changed detector cache sentinel')
    if windows:
        entry = ['pushq %rsi', 'pushq %rdi', 'subq $40, %rsp']
        save, emit = ('edi', 'dil'), ('esi', 'sil')
        xsave, temps = 'r8d', ('r8', 'rsi', 'r9')
        leave = ['addq $40, %rsp', 'popq %rdi', 'popq %rsi']
    else:
        entry = [*read_frame, 'pushq %r14', 'pushq %rbx'] if apple else ['pushq %rbp', 'pushq %rbx', 'pushq %rax']
        save, emit = ('r14d', 'r14b') if apple else ('ebp', 'bpl'), ('ebx', 'bl')
        xsave, temps = 'esi', ('rsi', 'rbx', 'rdi')
        leave = ['popq %rbx', 'popq %r14', 'popq %rbp'] if apple else ['addq $8, %rsp', 'popq %rbx', 'popq %rbp']
    def cpuid(temp):
        return [f'movq %rbx, %{temp}', 'cpuid', f'xchgq %rbx, %{temp}']
    def xcr0(destination):
        return [f'callq {read}', 'notl %eax', 'testb $-26, %al', f'sete %{destination}']
    store = ([f'movq {cache}@GOTPCREL(%rip), %rax', f'movb %{emit[1]}, (%rax)'] if not apple and not windows
             else [f'movb %{emit[1]}, {cache}(%rip)'])
    expected = [*entry, f'xorl %{save[0]}, %{save[0]}', 'movl $1, %eax', 'xorl %ecx, %ecx', *cpuid(temps[0]),
                f'movl %ecx, %{xsave}', f'notl %{xsave}', 'xorl %ecx, %ecx', 'movl $7, %eax', *cpuid(temps[1]),
                'movl $1, %ecx', 'movl $7, %eax', *cpuid(temps[2]), 'movl $0, %eax',
                f'testl $201326592, %{xsave}', 'jne skip', *xcr0(save[1]), *xcr0('al'), 'skip:',
                f'movl %{emit[0]}, %ecx', 'shrl $16, %ecx', f'andb %{save[1]}, %cl', f'shrl $30, %{emit[0]}',
                f'andb %al, %{emit[1]}', f'andb %cl, %{emit[1]}', *store, f'movl %{emit[0]}, %eax', *leave, 'retq']
    actual = body(asm, init)
    if expected != actual:
        raise ValueError(f'{target}: changed CPUID or XCR0 projection\n' + '\n'.join(difflib.unified_diff(expected, actual)))
    return init.lstrip('_'), cache.lstrip('_')


def check_consumers(ir, target, init, cache):
    # Assembly prefixes one extra underscore on Mach-O. LLVM uses the same
    # Rust mangled names on all three targets.
    init = '@_' + init
    cache = '@_' + cache
    def load(reg):
        return f'%{reg} = load atomic i8, ptr {cache} monotonic, align 1'
    def detect(reg):
        return f'%{reg} = tail call noundef zeroext i1 {init}()'
    for function in re.finditer(r'(?m)^define [^\n]+\{\n([\s\S]*?)^\}', ir):
        text = function[1]
        calls = list(re.finditer(rf'(?m)^[ \t]*tail call fastcc void @\w+{ABSORB}\(', text))
        if not calls:
            continue
        if len(calls) != 1:
            raise ValueError(f'{target}: expected one streaming accelerator call per function')
        prefix = text[:calls[0].start()].splitlines()
        label = next(row.split(':', 1)[0] for row in reversed(prefix) if re.match(r'^\w[^ ]*:', row))
        if not label.endswith('10stream_x866blocks.exit'):
            raise ValueError(f'{target}: unchecked entry to native absorber')
        # Require the guards to be actual predecessor branches into the
        # call block. Model all edges into this block, including mutations.
        blocks = {}
        name = 'entry'
        for row in text.splitlines():
            if re.match(r'^\w[^ ]*:', row):
                name = row.split(':', 1)[0]
            code = re.sub(r', ![\w.]+ !\d+.*$', '', row.split(';', 1)[0].strip())
            if code:
                blocks.setdefault(name, []).append(code)
        def predecessors(dest):
            pattern = rf'\blabel %{re.escape(dest)}(?:$|[ ,])'
            return {pc for pc, rows in blocks.items() if any(re.search(pattern, r) for r in rows)}
        parents = predecessors(label)
        if '%used)' in text[calls[0].start():].splitlines()[0]:
            (choice,) = parents
            args = ('%res.sroa.0.0.in.i.i.i = phi i1 [ %8, %bb1.i.i.i ], [ %9, %bb2.i.i.i ]',
                    '%_4.i = urem i64 %used, 136', '%10 = icmp eq i64 %_4.i, 0',
                    '%or.cond.i = and i1 %10, %res.sroa.0.0.in.i.i.i')
            if (tuple(blocks[choice][1:]) != (*args, f'br i1 %or.cond.i, label %{label}, label %bb5.i') or
                    predecessors(choice) != {'bb1.i.i.i', 'bb2.i.i.i'} or
                    any(predecessors(pc) != {'bb54'} for pc in ('bb1.i.i.i', 'bb2.i.i.i'))):
                raise ValueError(f'{target}: streaming caller uses an unchecked feature or block length')
            needed = {'bb54': (load(6), '%7 = icmp eq i8 %6, -1', 'br i1 %7, label %bb1.i.i.i, label %bb2.i.i.i'),
                      'bb1.i.i.i': (detect(8), f'br label %{choice}'),
                      'bb2.i.i.i': ('%9 = icmp eq i8 %6, 1', f'br label %{choice}')}
        else:
            if (parents != {'bb2', 'bb1.i.i.i'} or predecessors('bb1.i.i.i') != {'bb2'} or
                    not re.search(r', i64 noundef 136\),', text[calls[0].start():].splitlines()[0])):
                raise ValueError(f'{target}: unchecked singleton streaming caller')
            needed = {'bb2': (load(26), 'switch i8 %26, label %bb5.i [', 'i8 -1, label %bb1.i.i.i', f'i8 1, label %{label}', ']'),
                      'bb1.i.i.i': (detect(27), f'br i1 %27, label %{label}, label %bb5.i')}
        for pc, rows in needed.items():
            actual = [line for line in blocks[pc][1:] if 'llvm.experimental.noalias.scope.decl' not in line]
            if pc == 'bb54':
                actual = actual[-3:]
            if tuple(actual) != rows:
                raise ValueError(f'{target}: detector cache or fallback operands changed in {pc}: {actual}')
        yield label


def check_cache(ir, target, init, cache):
    address, entry = '@_' + cache, '@_' + init
    rows = [row.strip() for row in ir.splitlines() if address in row]
    definition = rf'{address} = local_unnamed_addr global \[1 x i8\] c"\\FF", align 1, !guid !\d+'
    stores = [r for r in rows if r.startswith('store atomic i8 ')]
    if len(stores) != 1 or not re.fullmatch(rf'store atomic i8 %\w+, ptr {address} monotonic, align 1', stores[0]):
        raise ValueError(f'{target}: unexpected AVX-512 cache writer')
    emitter = re.search(rf'(?m)^define [^\n]* {entry}\([^\n]*\{{\n([\s\S]*?)^\}}', ir)
    if not emitter or stores[0] not in emitter[1] or sum(bool(re.fullmatch(definition, r)) for r in rows) != 1:
        raise ValueError(f'{target}: unbound AVX-512 cache writer or initializer')
    import_alias = f'@"\\01__imp__{cache}" = global ptr {address}'
    for row in rows:
        if (row in stores or re.fullmatch(definition, row) or
                re.match(rf'%[\w.]+ = load atomic i8, ptr {address} monotonic, align 1(?:,|$)', row)):
            continue
        if 'windows' in target and row == import_alias:
            continue
        raise ValueError(f'{target}: unchecked reference to detector storage: {row}')


def check(directory, target):
    asm = (directory / (target + '.s')).read_text()
    ir = (directory / (target + '.ll')).read_text()
    init, cache = check_asm(asm, target)
    check_cache(ir, target, init, cache)
    if len(list(check_consumers(ir, target, init, cache))) != 2:
        raise ValueError(f'{target}: expected two guarded SHAKE absorber sites')
    start = asm.index(symbol(asm, INIT) + ':\n')
    for old, changed in (('$201326592', '$134217728'), ('$-26', '$-30'), ('shrl\t$30', 'shrl\t$31')):
        mutant = asm[:start] + asm[start:].replace(old, changed, 1)
        if mutant == asm:
            raise ValueError(f'{target}: detector mutation did not apply')
        try:
            check_asm(mutant, target)
        except ValueError:
            continue
        raise ValueError(f'{target}: detector mutation survived')
    print(f'{target}: checked CPUID, XCR0, cached dispatch and both compiled SHAKE guards', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, help='replay target-named optimized assembly and LLVM IR')
    parser.add_argument('--toolchain', default='nightly-2026-09-17')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='x86-feature-probe-') as temp:
        dest = Path(temp)
        for target in TARGETS:
            if not args.artifacts:
                subprocess.run(['cargo', '+' + args.toolchain, 'rustc', '--release', '--locked', '--lib',
                                '--features', 'parallel', '--target', target, '--',
                                f'--emit=llvm-ir={dest / target}.ll,asm={dest / target}.s'], cwd=ROOT / 'rust',
                               env={**os.environ, 'CARGO_TARGET_DIR': str(dest / 'cargo')}, check=True)
            check(args.artifacts or dest, target)
    facade['run'](['lake', 'build', 'Kxdispatch.Availability'], LEAN)
    facade['audit_theorems']('Kxdispatch.Availability', ['slhdsa.Kxdispatch.' + name for name in
                             ('detector_true', 'cache_history', 'stable_cache', 'machineWith_original', 'machineWith_correct')])
    print('Lean checked the detector and the parameterized dispatch.')


if __name__ == '__main__':
    main()
