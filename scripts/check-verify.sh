#!/bin/sh
# One check for what a verifier runs: `verify` of the six SLH-DSA SHA-2 parameter
# sets, as the crate verify/ builds it for Linux on x86-64 and on AArch64.
#
# Passing means, for each of the two targets:
#
#   - the six functions `sets::sha2_*::verify` were translated afresh from rust/
#     by Charon and Aeneas, for that target and the feature verify/ selects, and
#     Lean checked for the fresh translation that `verify` returns exactly what
#     FIPS 205 `slh_verify` returns and does not panic, for every message shorter
#     than 2^61 bytes, with no axioms beyond propext, Classical.choice, Quot.sound;
#   - every other translated file those six functions reach was also compared
#     with a fresh translation for that target (step 3 fails on one that was not);
#   - what is left to trust is the list in verify/proof/<target>.txt, and it has
#     not changed: the hand-written models of processor instructions, the
#     processor-feature constants, and the FIPS 205 specification in lean/Spec.
#
# It does not cover signing, key generation, the SHAKE sets, macOS or Windows:
# scripts/check.sh does. It also trusts what every such proof trusts: Lean,
# Charon and Aeneas, rustc, and the Aeneas model of the Rust core library.
#
# Needs Rust, Lean and Aeneas as README.md describes under Reproducing. The Lean
# proofs are built first; the checks then run at the same time, one per processor
# (CHECK_JOBS sets another number, CHECK_LOGS a directory to keep their output in).
# With the proofs built it takes as long as its slowest check, the translation of
# the SHA-512 block driver: 8 minutes on a 36-core machine, where the same checks
# one after another took 41. With nothing built yet it took 15. Every check runs
# even after one has failed.
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
x86=x86_64-unknown-linux-gnu

# The NIST vectors through verify/, and the build of slhdsa each target gets.
job_tests() {
  (cd verify && cargo test --release --locked)
  python3 - <<'PY'
import re, subprocess
from pathlib import Path
locked = dict(re.findall(r'\[\[package\]\]\nname = "([^"]+)"\nversion = "([^"]+)"', Path("rust/Cargo.lock").read_text()))
for target, wanted in (("x86_64-unknown-linux-gnu", "hw-sha2,platform-sha2"), ("aarch64-unknown-linux-gnu", "hw-sha2")):
    subprocess.run(["cargo", "check", "--quiet", "--release", "--locked", "--target", target,
                    "--manifest-path", "verify/Cargo.toml"], check=True)
    tree = subprocess.run(["cargo", "tree", "--locked", "--target", target, "--edges", "normal", "--prefix", "none",
                           "--format", "{p} [{f}]", "--manifest-path", "verify/Cargo.toml"],
                          check=True, capture_output=True, text=True).stdout
    for name, version, features in set(re.findall(r"^(\S+) v(\S+).*\[([^\]]*)\]", tree, re.MULTILINE)):
        if name == "slhdsa" and features != wanted:
            raise SystemExit(f"{target}: slhdsa is built with [{features}], the proofs are of [{wanted}]")
        # The proofs translate slhdsa's dependencies at the versions rust/Cargo.lock names.
        if name not in ("slhdsa", "slhdsa-verify") and locked.get(name) != version:
            raise SystemExit(f"{target}: {name} {version} is not the proved {locked.get(name)}")
    print(f"{target}: compiles; slhdsa with [{wanted}]; dependencies at the proved versions")
PY
}
if [ "${1:-}" = --job ] && [ "$#" -eq 2 ]; then
  "job_$2"
  exit 0
fi
[ "$#" -eq 0 ] || { echo "usage: scripts/check-verify.sh" >&2; exit 2; }

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
logs=${CHECK_LOGS:-$scratch/logs}
bound="$scratch/bound"
: > "$bound"
export KERNEL_SCOPE=sha2 BOUND_TRANSLATIONS="$bound"
step() { printf '\n== %s\n' "$1"; }
# The Lean build directories, which nothing may write while the checks of step 2 run.
frozen="--frozen lean/.lake/build --frozen lean-hw/.lake/build --frozen .tools/aeneas/backends/lean/.lake/build"

step "1. Lean: the proofs build"
# Everything a check below imports. Lake does not stop two builds from compiling
# the same module at once, so the checks must find nothing left to build:
# scripts/parallel.py --frozen fails the run if one of them built anything.
kernels_lean=$(./scripts/check-platform-proof.sh --modules lean)
kernels_hw=$(./scripts/check-platform-proof.sh --modules lean-hw)
{
  (cd lean && lake build $kernels_lean) &&
  (cd lean-hw && lake build Slhdsa X86platform.Public Rcni.Top Rcavx.Top X86stream.Top Segmented.Instances \
     Segmentedapi.Top Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers Paired.Wrappers \
     $kernels_hw)
} > "$scratch/lean.log" 2>&1 || { tail -40 "$scratch/lean.log"; echo "FAILED: the Lean build"; exit 1; }
echo "lean and lean-hw: every module the checks import is built"

step "2. the checks, at the same time"
# binding      both targets: the six verify theorems against a fresh translation, and what
#              they rest on (verify/proof/<target>.txt)
# kernel-*     x86-64 and AArch64: each SHA-2 kernel against a fresh translation
# Rcni ... Segmentedapi
#              x86-64: the RustCrypto compression functions it falls back to, and the
#              message digest. Each compares the stored translation named after it with
#              a fresh one for x86_64-unknown-linux-gnu, and stops if they differ.
# tests        verify/: the NIST vectors, and the build of slhdsa each target gets
# wrappers     AArch64: the hand-written model of the wrappers, on the cases recorded
#              from a processor
# The slow ones are listed first so that they start first.
{
  printf 'binding\tpython3 scripts/check-verify-binding.py --needs "%s"\n' "$scratch/needs"
  for name in $(./scripts/check-platform-proof.sh --list); do
    printf 'kernel-%s\tsh scripts/check-platform-proof.sh --job %s\n' "$name" "$name"
  done
  printf 'Rcni\tpython3 scripts/check-rustcrypto-shani.py && echo "Rcni %s" >> "%s"\n' "$x86" "$bound"
  printf 'Rcavx\tpython3 scripts/check-rustcrypto-avx2.py && echo "Rcavx %s" >> "%s"\n' "$x86" "$bound"
  printf 'Rcdispatch\tpython3 scripts/check-x86-sha-dispatch.py --target %s && echo "Rcdispatch %s" >> "%s"\n' "$x86" "$x86" "$bound"
  printf 'Segmented\t./scripts/check-segmented-continuation.py && echo "Segmented %s" >> "%s"\n' "$x86" "$bound"
  printf 'Segmentedapi\t./scripts/check-segmented-api-proof.py && echo "Segmentedapi %s" >> "%s"\n' "$x86" "$bound"
  printf 'tests\tsh scripts/check-verify.sh --job tests\n'
  printf 'wrappers\tcd lean-hw && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt\n'
} | python3 scripts/parallel.py $frozen "$logs"

step "3. what the checks covered"
grep "test result\|compiles;" "$logs/tests.log"
echo "$(sort -u "$bound" | wc -l | tr -d ' ') translations compared with fresh ones, $(cat "$logs"/kernel-*.log | grep -c "^'.*' depends on axioms: \[propext, Classical.choice, Quot.sound\]$") kernel theorems on the standard axioms"
grep -E "^[a-z0-9_]+-unknown-linux-gnu: " "$logs/binding.log"
python3 scripts/check-verify-binding.py --covered "$scratch/needs" --bound "$bound"
tail -1 "$logs/wrappers.log"

printf '\nverify: all checks passed. What is trusted: verify/proof/*.txt\n'
