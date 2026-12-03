#!/usr/bin/env python3
"""Check pinned, optimized OnceLock getter and constructor probes for signer cell types."""

import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
facade = runpy.run_path(str(HERE / "check-platform-facade.py"))
ROOT, LEAN = facade["ROOT"], facade["LEAN"]
TYPES = {
    **{f"array{n}": (f"[u8;{n}]", n) for n in (16, 24, 32)},
    "bytes": ("Vec<u8>", 24),
    **{f"rows{n}": (f"Vec<[u8;{n}]>", 24) for n in (16, 24, 32)},
}
TARGETS = (
    "aarch64-apple-darwin",
    "aarch64-unknown-linux-gnu",
    "x86_64-unknown-linux-gnu",
    "x86_64-apple-darwin",
    "x86_64-pc-windows-msvc",
    "i686-unknown-linux-gnu",
    "powerpc64-unknown-linux-gnu",
)
TOOLCHAIN = "nightly-2026-09-17"


def layout(target, name, size):
    apple = target.endswith("apple-darwin")
    intel32 = target.startswith("i686-")
    array = name.startswith("array")
    width = 8 if apple else 4
    if intel32 and not array:
        size = 12
    flag, payload = (0, width) if (apple and size == 24) or (intel32 and not array) else (size, 0)
    align = 8 if not array and not intel32 else width
    return size, width, align, flag, payload


def body(ir, symbol):
    alias = re.search(rf"^@{symbol} = .*? alias .*?ptr @(\w+)$", ir, re.M)
    if alias:
        symbol = alias[1]
    match = re.search(
        rf"^define [^\n]* @{symbol}\([^\n]*\{{\nstart:\n(.*?)^\}}", ir, re.M | re.S
    )
    if not match:
        raise ValueError(f"missing probe {symbol}")
    return match[1].strip()


def check(ir, target, name, size):
    size, width, align, flag, payload = layout(target, name, size)
    scalar, zero = ("ptr", "null") if width == 8 else ("i32", "0")
    index = "i32" if target.startswith("i686-") else "i64"

    # Recognize every instruction and its SSA operands. Constructor and getter
    # use independent LLVM values for their pointers; bind each in its own body.
    def gep(base, offset):
        return rf"(?P<addr>%[\w.]+) = getelementptr inbounds nuw i8, ptr {base}, {index} {offset}\s+"

    fptr = r"(?P=addr)" if flag else "%x"
    pptr = r"(?P=addr)" if payload else "%x"
    load = rf"(?P<tag>%[\w.]+) = load atomic {scalar}, ptr {fptr} acquire, align {align}\s+"
    cmp = rf"(?P<eq>%[\w.]+) = icmp eq {scalar} (?P=tag), {zero}\s+"
    select = rf"(?P<ref>%[\w.]+) = select i1 (?P=eq), ptr {pptr}, ptr null\s+ret ptr (?P=ref)"
    getter = (
        (gep("%x", flag) if flag else "")
        + load
        + cmp
        + (gep("%x", payload) if payload else "")
        + select
    )
    empty = (
        (gep("%_0", flag) if flag else "")
        + rf"store i{8 * width} 3, ptr {fptr.replace('%x', '%_0')}, align {align}\s+ret void"
    )
    init = (
        gep("%_0", flag) if flag else ""
    ) + rf"store i{8 * width} 0, ptr {fptr.replace('%x', '%_0')}, align {align}\s+"
    init += gep("%_0", payload) if payload else ""
    init += (
        rf"tail call void @llvm\.memcpy\.p0\.p0\.{index}\(ptr noundef nonnull align \d+ dereferenceable\({size}\) {pptr.replace('%x', '%_0')}, "
        rf"ptr noundef nonnull align \d+ dereferenceable\({size}\) %x, {index} {size}, i1 false\)\s+ret void"
    )
    for prefix, pattern in (("get_", getter), ("empty_", empty), ("full_", init)):
        if not re.fullmatch(pattern, body(ir, prefix + name)):
            raise ValueError(
                f"{target} {prefix}{name} does not match the checked instructions"
            )
    return (
        f"example : (Layout.mk {flag} {width} {payload} {size}).separate := by decide"
    )


def allocation_proof(ir, target, name, payload_size):
    size, width, _, flag, payload = layout(target, name, payload_size)
    abi = re.fullmatch(r"ret i64 (\d+)", body(ir, "abi_" + name))
    if not abi:
        raise ValueError(f"{target} {name}: expected constant OnceLock allocation layout")
    align, stride = divmod(int(abi[1]), 1 << 32)
    if not align or align % width or not stride or stride % align:
        raise ValueError(f"{target} {name}: invalid cell alignment or stride")
    return f"""example : checkCellABI (Layout.mk {flag} {width} {payload} {size}) {stride} {size} {align} = true := by decide
example : checkCellABI (Layout.mk {flag} {width} {payload} {size}) 0 {size} {align} = false := by decide
example (base count : Nat) (aligned : base % {align}=0)
        (allocated : base+count*{stride}≤Aeneas.Std.Usize.max+1) :
        (CellArray.mk base {stride} (Layout.mk {flag} {width} {payload} {size})).Valid count {size} := by
      refine ⟨rfl, ?_, ?_, ?_, allocated, ?_, ?_, ?_⟩
      · change (Layout.mk {flag} {width} {payload} {size}).separate
        decide
      · change {flag}+{width}≤{stride}
        decide
      · change {payload}+{size}≤{stride}
        decide
      · change {width}=4 ∨ {width}=8
        decide
      · change (base+{flag})%{width}=0
        omega
      · change {stride}%{width}=0
        decide"""


def check_getter_assembly(assembly, target, name, size):
    _, _, _, flag, payload = layout(target, name, size)
    symbol = ("_" if "apple" in target else "") + "get_" + name
    alias = re.search(rf"^{symbol} = (\w+)$", assembly, re.M)
    if alias:
        symbol = alias[1]
    if target.startswith("powerpc64-"):
        descriptor = re.search(
            rf"^{symbol}:\n\s*\.p2align[^\n]*\n\s*\.quad\s+(\.Lfunc_begin\d+)\s*\n"
            r"\s*\.quad\s+\.TOC\.@tocbase\s*\n\s*\.quad\s+0$", assembly, re.M)
        if not descriptor:
            raise ValueError(f"missing PPC64 function descriptor for {symbol}")
        symbol = descriptor[1]
    match = re.search(rf"^{re.escape(symbol)}:\n(.*?)^[\t ]*(ret[ql]?|blr)[\t ]*$", assembly, re.M | re.S)
    if not match:
        raise ValueError(f"missing getter instructions for {target} {symbol}")
    lines = [
        line.strip()
        for line in match[1].splitlines()
        if line.strip() and not line.strip().startswith(".cfi_")
    ]
    if target == "aarch64-apple-darwin":
        if payload:
            ops = [
                "ldapr x8, [x0]",
                "add x9, x0, #8",
                "cmp x8, #0",
                "csel x0, x9, xzr, eq",
            ]
        else:
            ops = [f"ldapur x8, [x0, #{flag}]", "cmp x8, #0", "csel x0, x0, xzr, eq"]
        ret = "ret"
    elif target.startswith("aarch64"):
        ops = [
            f"add x8, x0, #{flag}",
            "ldar w8, [x8]",
            "cmp w8, #0",
            "csel x0, x0, xzr, eq",
        ]
        ret = "ret"
    elif target == "x86_64-apple-darwin":
        loaded = f"{flag}(%rdi)" if flag else "(%rdi)"
        ops = ["pushq %rbp", "movq %rsp, %rbp", f"movq {loaded}, %rcx"]
        if payload:
            ops.append(f"leaq {payload}(%rdi), %rdx")
        ops += ["xorl %eax, %eax", "testq %rcx, %rcx",
                f"cmoveq {'%rdx' if payload else '%rdi'}, %rax", "popq %rbp"]
        ret = "retq"
    elif target.startswith("x86_64-"):
        base, data = ("%rcx", "%edx") if target.endswith("windows-msvc") else ("%rdi", "%ecx")
        ops = [
            f"movl {flag}({base}), {data}",
            "xorl %eax, %eax",
            f"testl {data}, {data}",
            f"cmoveq {base}, %rax",
        ]
        ret = "retq"
    elif target.startswith("i686-"):
        loaded = f"{flag}(%ecx)" if flag else "(%ecx)"
        ops = ["movl 4(%esp), %ecx", "xorl %eax, %eax", f"movl {loaded}, %edx"]
        if payload:
            ops.append(f"addl ${payload}, %ecx")
        ops += ["testl %edx, %edx", "cmovel %ecx, %eax"]
        ret = "retl"
    else:
        ops = [f"lwz 4, {flag}(3)", "cmplwi 4, 0", "cmpd 7, 4, 4", "bne- 7, .+4",
               "isync", "beqlr 0", "li 3, 0"]
        ret = "blr"
    if [" ".join(line.split()) for line in lines] != ops or match[2] != ret:
        raise ValueError(f"unexpected getter instructions on {target} for {symbol}")


def main():
    os.environ["PATH"] = os.pathsep.join(
        [
            str(Path.home() / ".cargo/bin"),
            str(Path.home() / ".elan/bin"),
            os.environ["PATH"],
        ]
    )
    module = "Parallel.OnceRead"
    facade["run"](["lake", "build", "Parallel.CacheLiveArrays"], LEAN)
    examples = ["import Parallel.CacheLiveArrays", "open ParallelOnceRead CacheopsRust.cache.parallelSign"]
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp, "once.rs")
        definitions = ["use std::sync::OnceLock;"]
        for name, (ty, _) in TYPES.items():
            definitions.extend(
                [
                    f"#[no_mangle] pub fn abi_{name}()->u64 {{ "
                    f"((std::mem::align_of::<OnceLock<{ty}>>() as u64) << 32) | std::mem::size_of::<OnceLock<{ty}>>() as u64 }}",
                    f"#[no_mangle] pub fn get_{name}(x:&OnceLock<{ty}>)->Option<&{ty}> {{ x.get() }}",
                    f"#[no_mangle] pub fn empty_{name}()->OnceLock<{ty}> {{ OnceLock::new() }}",
                    f"#[no_mangle] pub fn full_{name}(x:{ty})->OnceLock<{ty}> {{ OnceLock::from(x) }}",
                ]
            )
        src.write_text("\n".join(definitions))
        for target in TARGETS:
            out = Path(tmp, target + ".ll")
            asm = out.with_suffix(".s")
            subprocess.run(
                [
                    "rustc",
                    "+" + TOOLCHAIN,
                    "-O",
                    "--crate-type=lib",
                    f"--emit=llvm-ir={out},asm={asm}",
                    "--target",
                    target,
                    src,
                ],
                cwd=tmp,
                check=True,
            )
            ir, assembly = out.read_text(), asm.read_text()
            for name, (_, size) in TYPES.items():
                examples.append(check(ir, target, name, size))
                examples.append(allocation_proof(ir, target, name, size))
                check_getter_assembly(assembly, target, name, size)
            for old, new in (
                (" acquire,", " monotonic,"),
                ("ret ptr %", "ret ptr null ; %"),
                (" 16, i1 false", " 15, i1 false"),
            ):
                try:
                    check(ir.replace(old, new), target, "array16", 16)
                except ValueError:
                    continue
                raise ValueError(f"undetected OnceLock mutation on {target}: {old}")
    facade["run"](
        ["lake", "env", "lean", "--stdin"], LEAN, input="\n".join(examples), text=True
    )
    facade["audit_theorems"]("Parallel.CacheLiveArrays", [f"CacheopsRust.cache.parallelSign.{name}" for name in
        ("Allocations.disjoint", "VectorAllocation.valid", "CapturedArrays.geometry")])
    facade["audit_theorems"](
        module,
        [f"ParallelOnceRead.{n}" for n in ("get_empty", "get_complete", "other_state")],
    )
    print(
        f"Checked {len(TARGETS) * len(TYPES)} hosted OnceLock allocation, getter and constructor layouts, "
        f"with {len(TARGETS) * len(TYPES)} rejected zero strides and {3 * len(TARGETS)} getter/constructor mutations."
    )


if __name__ == "__main__":
    main()
