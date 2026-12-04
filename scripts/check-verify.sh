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
#     with a fresh translation for that target (step 5 fails on one that was not);
#   - what is left to trust is the list in verify/proof/<target>.txt, and it has
#     not changed: the hand-written models of processor instructions, the
#     processor-feature constants, and the FIPS 205 specification in lean/Spec.
#
# It does not cover signing, key generation, the SHAKE sets, macOS or Windows:
# scripts/check.sh does. It also trusts what every such proof trusts: Lean,
# Charon and Aeneas, rustc, and the Aeneas model of the Rust core library.
#
# Needs Rust, Lean and Aeneas as README.md describes under Reproducing. 30 to 45 minutes.
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
bound="$scratch/bound"
: > "$bound"
x86=x86_64-unknown-linux-gnu

step() { printf '\n== %s\n' "$1"; }
# Run a check quietly; on failure show the end of its output and stop.
quiet() {
  name=$1; shift
  "$@" > "$scratch/$name.log" 2>&1 || { tail -40 "$scratch/$name.log"; echo "FAILED: $name"; exit 1; }
}

step "1. verify/: the NIST vectors, and the build of slhdsa each target gets"
quiet tests sh -c 'cd verify && cargo test --release --locked'
grep "test result" "$scratch/tests.log"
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

step "2. Lean: the proofs build"
quiet lean sh -c 'cd lean-hw && lake build Slhdsa X86platform.Public'
echo "lean-hw: Slhdsa and X86platform.Public built"

step "3. x86-64 and AArch64: each SHA-2 kernel against a fresh translation"
quiet kernels env BOUND_TRANSLATIONS="$bound" KERNEL_SCOPE=sha2 ./scripts/check-platform-proof.sh
echo "$(sort -u "$bound" | wc -l | tr -d ' ') translations compared, $(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$scratch/kernels.log") theorems on standard axioms"

step "4. x86-64: the RustCrypto compression functions it falls back to, and the message digest"
# Each of these compares the stored translation named after it with a fresh one
# for x86_64-unknown-linux-gnu, and stops if they differ.
quiet shani python3 scripts/check-rustcrypto-shani.py;                   echo "Rcni $x86" >> "$bound"
quiet avx2 python3 scripts/check-rustcrypto-avx2.py;                     echo "Rcavx $x86" >> "$bound"
quiet dispatch python3 scripts/check-x86-sha-dispatch.py --target "$x86"; echo "Rcdispatch $x86" >> "$bound"
quiet continued ./scripts/check-segmented-continuation.py;               echo "Segmented $x86" >> "$bound"
quiet digest ./scripts/check-segmented-api-proof.py;                     echo "Segmentedapi $x86" >> "$bound"
echo "Rcni, Rcavx, Rcdispatch, Segmented, Segmentedapi compared"

step "5. both targets: the six verify theorems against a fresh translation, and what they rest on"
python3 scripts/check-verify-binding.py --bound "$bound"

step "6. AArch64: the hand-written model of the wrappers, on the cases recorded from a processor"
quiet wrappers sh -c 'cd lean-hw && lake build Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers Paired.Wrappers && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt'
tail -1 "$scratch/wrappers.log"

printf '\nverify: all checks passed. What is trusted: verify/proof/*.txt\n'
