#!/usr/bin/env python3
"""Verify hardware and software dispatch, including RustCrypto's forced soft builds."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

facade = runpy.run_path(str(Path(__file__).with_name("check-platform-facade.py")))
common = facade["common"]
ROOT, LEAN, run = common["ROOT"], common["LEAN"], common["run"]
TARGETS = facade["X86_HOSTS"]


def extract(scratch, target, package, namespace, root_names, boundary_names, flags="", manifest=None,
            *, features="platform-sha2"):
    out = scratch / package
    filename = scratch / (package.lower() + ".llbc")
    environment = dict(os.environ, CARGO_TARGET_DIR=str(scratch / "target"), RUSTFLAGS=flags)
    run([ROOT / ".tools/aeneas/charon/bin/charon", "cargo", "--preset=aeneas",
         *(arg for name in root_names for arg in ("--start-from", name)),
         *(arg for name in boundary_names for arg in ("--opaque", name)),
         "--dest-file", filename, "--", "--locked", "--target", target,
         *(["--manifest-path", manifest] if manifest else ["--features", features])],
        ROOT / "rust", env=environment)
    run([ROOT / ".tools/aeneas/bin/aeneas", "-backend", "lean", "-sequential", "-abort-on-error",
         "-no-progress-bar", "-namespace", namespace, "-split-files", "-dest", out, filename], ROOT)
    return out


def equal(text, expected, description):
    if text != expected:
        raise ValueError(description)


def detector(source, module, features):
    expression = r'cpufeatures::new!\(' + module + r',\s*([^;]+)\);'
    match, = re.findall(expression, source)
    equal(re.findall(r'"([^"]+)"', match), features, f"unexpected feature guard {module}")


def forced_proof(scratch, source, forced):
    declarations = ['import X86stream.Top', 'open Aeneas Aeneas.Std Result ControlFlow slhdsa',
                    'open slhdsa.X86.Stream',
                    'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0',
                    'namespace FreshRemainder', 'open X86RemainderRust', source['X86remainder'],
                    'end FreshRemainder', 'namespace FreshStream', 'open X86StreamRust',
                    *[f'abbrev sha{n}.stream.remainder := FreshRemainder.sha{n}.stream.remainder' for n in (256,512)],
                    source['X86stream']]
    for n in forced:
        width, word, math = (64, 'U32', 'slhdsa') if n == 256 else (128, 'U64', 'slhdsa.S512')
        aligned = '(aligned : pre.val % 64 = 0)' if n == 256 else ''
        limit = 'Room (pre.val+msg.length) 72' if n == 256 else 'pre.val+msg.length+144 ≤ Usize.max'
        declarations.append(f'''
theorem stream{n} (st : Array {word} 8#usize) (pre : Usize) (msg : Slice U8)
    {aligned} (space : {limit}) :
    sha{n}.sha{n}_from st pre msg ⦃ out => bytes out.val =
      {math}.ser ({math}.hashFrom ({math}.wv st.val) ({math}.padFrom pre.val (bytes msg.val))) ⦄ := by
  have ready (state : Array {word} 8#usize) (blocks : Slice (Array U8 {width}#usize)) :
      sha{n}.stream.prefix state blocks = ok (blocks, state) := by
    simp [sha{n}.stream.prefix,sha{n}.stream.FORCE_SOFT]
  have scalar : FreshRemainder.sha{n}.stream.remainder = StreamScalarRust.sha{n}.stream.scalar := by
    funext state blocks
    simp [FreshRemainder.sha{n}.stream.remainder,FreshRemainder.sha{n}.stream.FORCE_SOFT]
  change continueWith sha{n}.stream.prefix FreshRemainder.sha{n}.stream.remainder
    slhdsa.sha{n}.pad slhdsa.sha{n}.digest st pre msg ⦃ _ => _ ⦄
  apply continued{n}With
  · rw [ready]; simp [step_simps]
  · rw [scalar]; exact scalar{n}
  {'· exact aligned' if n == 256 else ''}
  · exact space
#print axioms stream{n}''')
    check = scratch / 'Forced.lean'
    check.write_text('\n'.join([*declarations, 'end FreshStream', '']))
    result = subprocess.run(['lake', 'env', 'lean', check], cwd=LEAN, capture_output=True, text=True)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    for n in forced:
        if f"'FreshStream.stream{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.stdout.splitlines():
            raise ValueError(f'unexpected forced SHA-{n} axiom audit: {result.stdout}')


def check(target, features):
    meta = json.loads(run(["cargo", "metadata", "--locked", "--format-version", "1",
                           "--features", features, "--filter-platform", target],
                          ROOT / "rust", capture_output=True).stdout)
    root, = (node for node in meta["resolve"]["nodes"] if node["id"] == meta["resolve"]["root"])
    dep, = (dep for dep in root["deps"] if dep["name"] == "sha2_platform")
    pkg, = (pkg for pkg in meta["packages"] if pkg["id"] == dep["pkg"])
    manifest = Path(pkg["manifest_path"])
    detector((manifest.parent / "src/sha256.rs").read_text(), "shani_cpuid", ["sha", "sse4.1"])
    detector((manifest.parent / "src/sha512.rs").read_text(), "avx2_cpuid", ["avx2"])
    for bits, required in ((256, ["sha", "ssse3", "sse4.1"]), (512, ["avx2"])):
        src = (ROOT / f"rust/src/sha{bits}/stream.rs").read_text()
        detector(src, "hardware_backend", required)
        detector(src, "has_bmi2", ["bmi2"])
        detector(src, "dedicated", ["sha"])
        detector(src, "available", ["avx512f", "avx512bw", "avx512vl", "avx2", "bmi2"] if bits == 256
                 else ["avx512f", "avx512bw", "bmi2"])

    with tempfile.TemporaryDirectory(prefix="slh-sha-dispatch-") as tmp:
        scratch = Path(tmp)
        bits = (256, 512)
        roots = [f"crate::sha{n}::compress{n}" for n in bits]
        opaque = [f"crate::sha{n}::{path}" for n, path in (
            (256, "x86_sha::compress"), (512, "x86_avx2::compress"), (256, "shani_cpuid::get"),
            (512, "avx2_cpuid::get"), (256, "soft::unroll::compress"), (512, "soft::unroll::compress"))]
        result = extract(scratch, target, "Rcdispatch", "RcDispatchRust", roots, opaque, manifest=manifest)
        for file in ("Types.lean", "Funs.lean"):
            equal((result / file).read_text(), (LEAN / "Rcdispatch" / file).read_text(), file)

        roots = [f"crate::sha{n}::compress" for n in bits]
        opaque = [f"crate::sha{n}::stream::{f}" for n in bits for f in
                  ("scalar", "has_bmi2::get", "dedicated::get", "hardware_backend::get")]
        opaque += [f"sha2::sha{n}::compress{n}" for n in bits] + ["core::core_arch"]
        stream_roots = [f"crate::sha{n}::sha{n}_from" for n in bits]
        stream_cuts = [f"crate::sha{n}::stream::{f}" for n in bits for f in
                       ("remainder", "prescheduled", "available::get")]
        stream_cuts += ["crate::sha256::stream::dedicated::get", "core::core_arch"]
        for flag, forced in (("", ()), ("sha2_backend", bits), ("sha2_256_backend", (256,)),
                             ("sha2_512_backend", (512,))):
            bodies = {}
            for package, ns, rs, cuts in (
                ("X86remainder", "X86RemainderRust", roots, opaque),
                ("X86stream", "X86StreamRust", stream_roots, stream_cuts),
            ):
                result = extract(scratch, target, package, ns, rs, cuts, f'--cfg {flag}="soft"' if flag else "",
                                 features=features)
                actual = (result / "Funs.lean").read_text()
                expected = (LEAN / package / "Funs.lean").read_text()
                for n in forced:
                    prefix = f"def sha{n}.stream.FORCE_SOFT : Bool := "
                    expected = expected.replace(prefix + "false", prefix + "true")
                spans = r"(?m)^(\s*Source: .*?)lines \d+:\d+-\d+:\d+"
                equal(re.sub(spans, r"\1lines <span>", actual), re.sub(spans, r"\1lines <span>", expected),
                      f"{target}: {package} extraction for {flag}")
                bodies[package] = actual.split(f"namespace {ns}\n", 1)[1].rsplit("end " + ns, 1)[0]
            if forced:
                forced_proof(scratch, bodies, forced)
            print(f'{target}: matched x86 SHA-2 selection for {flag or "default"} with {features}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', action='append', choices=TARGETS)
    parser.add_argument('--features', choices=('platform-sha2', 'parallel'), default='platform-sha2')
    args = parser.parse_args()
    run(['lake', 'build', 'X86stream.Top'], LEAN)
    facade['audit_theorems']('X86stream.Top', ['slhdsa.X86.Stream.' + name for name in
                             ('continued256With', 'continued512With', 'stream256', 'stream512')])
    for target in args.target or TARGETS:
        check(target, args.features)


if __name__ == "__main__":
    main()
