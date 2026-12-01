#!/usr/bin/env python3
"""Check the volatile wipe loop and stack-relative addresses in production release code."""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
FACADE = runpy.run_path(str(ROOT / 'scripts/check-platform-facade.py'))
TARGETS = (
    'aarch64-apple-darwin', 'aarch64-unknown-linux-gnu', 'x86_64-unknown-linux-gnu',
    'x86_64-apple-darwin', 'x86_64-pc-windows-msvc', 'i686-unknown-linux-gnu',
    'powerpc64-unknown-linux-gnu',
)
SIZE = 65536
LABEL = r'\.?LBB\d+_\d+'


def require(got, expected, context):
    if got != expected:
        raise ValueError(f'{context} changed:\nexpected {expected}\nfound    {got}')


def instructions(text):
    return [' '.join(line.split()) for line in text.splitlines() if line.strip() and
            (not line.lstrip().startswith('.') or re.fullmatch(LABEL + ':', line.strip())) and
            not line.lstrip().startswith(('#', '//', 'Ltmp', 'Lfunc_', '.Ltmp', '.Lfunc_'))]


def assembly_body(asm, symbol, ppc):
    match = re.search(rf'(?m)^(_\w*4pool{len(symbol)}{symbol}):\n([\s\S]*)', asm)
    if not match:
        raise ValueError(f'missing assembly for {symbol}')
    name, text = match.groups()
    if ppc:
        descriptor = re.match(r'\s*\.p2align\s+3, 0x0\s+\.quad\s+(\.Lfunc_begin\d+)\s+\.quad\s+\.TOC\.@tocbase\s+\.quad\s+0\s+\.section[^\n]*\n(\.Lfunc_begin\d+):\n', text)
        if not descriptor or descriptor[1] != descriptor[2]:
            raise ValueError(f'changed ELFv1 entry descriptor for {symbol}')
        text = text[descriptor.end():]
    text = re.split(r'(?m)^\s*\.(?:cfi_endproc|seh_endproc|def)\b', text, maxsplit=1)[0]
    ops = instructions(text)
    labels = {line[:-1]: f'L{i}' for i, line in enumerate(line for line in ops if re.fullmatch(LABEL + ':', line))}
    return name, [re.sub(LABEL, lambda m: labels[m[0]], line) for line in ops]


def ir_body(ir, target):
    match = re.search(r'(?m)^define [^\n]*4pool18scrub_worker_stack\([^\n]*\{\n([\s\S]*?)^\}', ir)
    if not match:
        raise ValueError(f'{target}: missing wipe IR')
    text = match[1]
    lines = [line.split(';', 1)[0].strip() for line in text.splitlines() if line.strip()]
    align, ty = (4, 'i32') if target.startswith('i686') else (8, 'i64')
    lanes = 8 if target.startswith('x86_64') else 1
    subgroup = '.7' if lanes == 8 else ''
    exit_label = re.fullmatch(r'br i1 %_10\.i(?:\.7)?, label %([\w.]+), label %bb8\.i', lines[-4])
    if not exit_label:
        raise ValueError(f'{target}: the wipe loop branch changed')
    label = exit_label[1]
    def store(name):
        return rf'store volatile i64 0, ptr %{re.escape(name)}, align {align}, !alias\.scope !\d+, !noalias !\d+'
    base = f'getelementptr inbounds nuw i8, ptr %scratch, {ty} %_1613.i.idx'
    incoming = ['[ 0, %start ]', f'[ %_1613.i.add{subgroup}, %bb8.i ]']
    if lanes == 1:
        incoming.reverse()
    expected = ['start:', f'%scratch = alloca [65536 x i8], align {align}',
                'call void @llvm.lifetime.start.p0(ptr nonnull %scratch)', 'br label %bb8.i', 'bb8.i:',
                f'%_1613.i.idx = phi {ty} {", ".join(incoming)}',
                f'%_1613.i.ptr = {base}']
    if lanes == 8:
        for lane in range(7):
            pointer = '_1613.i.ptr' if lane == 0 else f'_1613.i.ptr.{lane}'
            expected.extend([store(pointer), f'%{lane} = {base}',
                             f'%_1613.i.ptr.{lane+1} = getelementptr inbounds nuw i8, ptr %{lane}, {ty} {8*(lane+1)}'])
    expected.extend([f'%_1613.i.add{subgroup} = add nuw nsw {ty} %_1613.i.idx, {8*lanes}',
                     store(f'_1613.i.ptr{subgroup}'), f'%_10.i{subgroup} = icmp eq {ty} %_1613.i.add{subgroup}, 65536',
                     f'br i1 %_10.i{subgroup}, label %{label}, label %bb8.i', f'{label}:',
                     'call void @llvm.lifetime.end.p0(ptr nonnull %scratch)', 'ret void'])
    expected = [row if row.startswith('store ') else re.escape(row) for row in expected]
    require(len(lines), len(expected), f'{target} volatile scratch IR length')
    for pat, line in zip(expected, lines):
        if not re.fullmatch(pat, line):
            raise ValueError(f'{target}: volatile scratch IR changed at {line!r}; expected {pat}')


def layout(asm, target):
    ppc = target.startswith('powerpc64')
    scrub_name, scrub = assembly_body(asm, 'scrub_worker_stack', ppc)
    run_name, runner = assembly_body(asm, 'run_worker_job', ppc)
    if target.startswith('aarch64'):
        apple = 'apple' in target
        save = 'stp x28, x27, [sp, #-16]!' if apple else 'str x30, [sp, #-16]!'
        restore = 'ldp x28, x27, [sp], #16' if apple else 'ldr x30, [sp], #16'
        loop = (['mov x9, #0', 'mov x8, sp', 'L1:', 'str xzr, [x8, x9]', 'add x9, x9, #8', 'cmp x9, #16, lsl #12'] if apple else
                ['mov x8, xzr', 'mov x9, sp', 'L1:', 'mov x10, x8', 'add x8, x8, #8', 'cmp x8, #16, lsl #12', 'str xzr, [x9, x10]'])
        expected = [save, 'sub x9, sp, #16, lsl #12', 'L0:', 'sub sp, sp, #1, lsl #12',
                    'ldr xzr, [sp]', 'cmp sp, x9', 'b.ne L0', *loop, 'b.ne L1',
                    'add sp, sp, #16, lsl #12', restore, 'ret']
        expected_runner = ['mov x2, x0', 'mov x0, x1', 'br x2']
        parameters = (16, 0, 8192, 1, 8)
        call, skip = 'bl', r'tbz w\d+, #0, (?P<skip>' + LABEL + ')'
    elif target.startswith('x86_64'):
        apple, windows = 'apple' in target, 'windows' in target
        probe = ['movq %rsp, %r11', 'subq $61440, %r11', 'L0:', 'subq $4096, %rsp',
                 'movq $0, (%rsp)', 'cmpq %r11, %rsp', 'jne L0', 'subq $3968, %rsp']
        head = ['pushq %rbp', 'movq %rsp, %rbp'] if apple else []
        frame, base, restored = ('rbp', -65536, 65408) if apple else ('rsp', -128, 65408)
        if windows:
            probe = ['movl $65536, %eax', 'callq __chkstk', 'subq %rax, %rsp']
            base, restored = 0, 65536
        label = 'L0' if windows else 'L1'
        stores = [f'movq $0, {offset if offset else ""}(%{frame},%rax)' for offset in range(base, base+64, 8)]
        expected = [*head, *probe, 'xorl %eax, %eax', f'{label}:', *stores, 'addq $64, %rax',
                    'cmpq $65536, %rax', f'jne {label}', f'addq ${restored}, %rsp',
                    *(['popq %rbp'] if apple else []), 'retq']
        registers = ['movq %rcx, %rax', 'movq %rdx, %rcx'] if windows else ['movq %rdi, %rax', 'movq %rsi, %rdi']
        expected_runner = [*head, *registers, *(['popq %rbp'] if apple else []),
                           'rex64 jmpq *%rax' if windows else 'jmpq *%rax']
        parameters = (8 if apple else 0, 0, 1024, 8, 8)
        call, skip = 'callq', r'testb \$1, [%\w()\-]+\nje (?P<skip>' + LABEL + ')'
    elif target.startswith('i686'):
        expected = ['movl %esp, %eax', 'subl $65536, %eax', 'L0:', 'subl $4096, %esp',
                    'movl $0, (%esp)', 'cmpl %eax, %esp', 'jne L0', 'movl $-65536, %eax', 'L1:',
                    'movl $0, 65540(%esp,%eax)', 'movl $0, 65536(%esp,%eax)', 'addl $8, %eax',
                    'jne L1', 'addl $65536, %esp', 'retl']
        expected_runner = ['subl $12, %esp', 'movl %edx, (%esp)', 'calll *%ecx', 'addl $12, %esp', 'retl']
        parameters = (0, 16, 8192, 2, 4)
        call, skip = 'calll', r'testb \$1, \d+\(%esp\)\nje (?P<skip>' + LABEL + ')'
    elif ppc:
        expected = ['mr 0, 1', 'stdu 0, -48(1)', 'li 12, 16', 'mtctr 12', 'L0:', 'stdu 0, -4096(1)',
                    'bdnz L0', 'li 3, 8192', 'li 4, 0', 'mtctr 3', 'addi 3, 1, 40', 'L1:',
                    'stdu 4, 8(3)', 'bdnz L1', 'ld 1, 0(1)', 'blr']
        expected_runner = ['mflr 0', 'stdu 1, -112(1)', 'std 0, 128(1)', 'ld 5, 0(3)', 'std 2, 40(1)',
                           'mtctr 5', 'ld 11, 16(3)', 'ld 2, 8(3)', 'mr 3, 4', 'bctrl', 'ld 2, 40(1)',
                           'addi 1, 1, 112', 'ld 0, 16(1)', 'mtlr 0', 'blr']
        parameters = (0, 112, 8192, 1, 8)
        call, skip = 'bl', r'andi\. 3, \d+, 1\nbc 4, 1, (?P<skip>' + LABEL + ')'
    else:
        raise ValueError(f'unsupported target {target}')
    require(scrub, expected, f'{target} scrub worker')
    require(runner, expected_runner, f'{target} callback runner')

    # The normal runner return reaches the scrub call with no intervening
    # stack-pointer adjustment. Require that the flag's branch skips it.
    site = list(re.finditer(rf'(?m)^\s*{call}\s+{run_name}\s*$', asm))
    if len(site) != 1:
        raise ValueError(f'{target}: expected one worker callback call site')
    at = site[0].end()
    following = '\n'.join(instructions(asm[at:at+400]))
    if not re.match(rf'(?:nop\n)?(?:{LABEL}:\n)?{skip}\n(?:{LABEL}:\n)?{call} {scrub_name}\n(?P=skip):', following):
        raise ValueError(f'{target}: worker changes call-site stack or scrub branch: {following}')
    return parameters


def check(target, directory):
    ir = (directory / f'{target}.ll').read_text()
    asm = (directory / f'{target}.s').read_text()
    ir_body(ir, target)
    gap, delta, turns, lanes, width = layout(asm, target)
    require(turns*lanes*width, SIZE, f'{target} wipe width')
    stop = delta - gap
    start = stop - SIZE
    scrub = re.search(r'(?m)^_\w*4pool18scrub_worker_stack:\n', asm).end()
    # Corrupt an actual wipe instruction, leaving the prologue, loop branch
    # and symbols intact. Each replacement preserves the instruction shape.
    if target.startswith('aarch64'):
        bad_store = (r'(\bstr\s+)xzr(, \[x\d+, x\d+\])', r'\g<1>x8\2')
    elif target.startswith('powerpc64'):
        bad_store = (r'(\bstdu\s+4, )8(\(3\))', r'\g<1>16\2')
    else:
        bad_store = (r'(\bmov[ql]\s+)\$0(, -?\d*\(%\w+,%\w+\))', r'\g<1>$1\2')
    mutated, edits = re.subn(*bad_store, asm[scrub:], count=1)
    require(edits, 1, f'{target} wipe mutation site count')
    for broken, validate in (
        (ir.replace('store volatile i64 0, ptr %_1613.i.ptr', 'store volatile i64 1, ptr %_1613.i.ptr', 1), ir_body),
        (asm[:scrub] + mutated, layout),
    ):
        try:
            validate(broken, target)
        except ValueError:
            continue
        raise ValueError(f'{target}: wipe mutation survived')
    print(f'{target}: zero stores cover [{start:+d}, {stop:+d}) from callback entry SP', flush=True)
    return f'''example (sp address : Int) :
  Zeroed (sp + {delta}) address {gap} {turns} {lanes} {width} ↔
    sp + ({start}) ≤ address ∧ address < sp + ({stop}) := by
  rw [zeroed_iff _ _ _ _ _ _ (by decide) (by decide)]
  omega'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, help='replay existing target-named release .ll and .s outputs')
    parser.add_argument('--toolchain', default='nightly-2026-09-17')
    args = parser.parse_args()
    module = 'Parallel.PoolStackWipe'
    FACADE['run'](['lake', 'build', module], ROOT / 'lean-hw')
    with tempfile.TemporaryDirectory(prefix='pool-stack-wipe-') as temp:
        tmp = Path(temp)
        cert = [f'import {module}', 'open ParallelPool.StackWipe']
        for target in TARGETS:
            if args.artifacts is None:
                emit = f'--emit=llvm-ir={tmp / target}.ll,asm={tmp / target}.s'
                subprocess.run(['cargo', '+'+args.toolchain, 'rustc', '--release', '--lib', '--locked',
                                '--features', 'parallel', '--target', target, '--', emit], cwd=ROOT / 'rust',
                               env={**os.environ, 'CARGO_TARGET_DIR': str(tmp / 'cargo')}, check=True)
            cert.append(check(target, args.artifacts or tmp))
    FACADE['run'](['lake', 'env', 'lean', '--stdin'], ROOT / 'lean-hw', input='\n'.join(cert), text=True)
    FACADE['audit_theorems'](module, ['ParallelPool.StackWipe.writes_iff', 'ParallelPool.StackWipe.zeroed_iff'])
    print('Seven optimized stack intervals passed the Lean check and axiom audit.')


if __name__ == '__main__':
    main()
