#!/bin/sh
# Re-run every check of the repository except the quantum one
# (quantum/scripts/check-integration.sh): the Rust tests in every build (NIST
# ACVP vectors for all twelve sets, interoperability with RustCrypto, the
# interface tests, the hash kernels against the `sha2`
# crate), both re-extractions with Charon + Aeneas and their opaque/axiom
# checks, the refinement proofs of the default build (lean/Slhdsa/Proofs, the
# headline files Theorems, ApiTheorems, EncodingTheorems, Compat128 and AdapterTheorems) with a
# check that every headline theorem depends only on propext, Classical.choice
# and Quot.sound, the same proofs for the hw-sha2 build (lean-hw, over its
# instruction model, with the model's test on the recorded processor outputs
# and the same placeholder and axiom checks), the Lean specification against
# the NIST verification vectors, the constant-time proofs of both builds, the
# security theorems over both builds (security/, security-hw/), and the
# RustCrypto-style adapter (compat/).
#
#   scripts/check.sh          everything except the slow spec runs
#   scripts/check.sh full     also runs the spec on keygen and signing vectors
#
# The checks run in four steps. Inside a step they run at the same time, one per
# processor (CHECK_JOBS sets another number, CHECK_LOGS a directory to keep their
# output in); each job_* function below is one of them.
#   1. the two translations of the crate
#   2. the Lean sources generated from the translations, and the placeholder greps
#   3. the Lean build of lean/ and of lean-hw/ (Lake uses every processor itself)
#   4. everything else: the Rust tests, and the checks that only read what steps
#      1 to 3 wrote
# A check that fails does not stop the others in its step; the script stops after
# the step. With the proofs built it takes about 9 minutes on a 36-core machine,
# as long as its slowest check (the translation of the SHA-512 block driver);
# the same checks one after another took 86.
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
standard="depends on axioms: [propext, Classical.choice, Quot.sound]"

# The crate's tests in one build; the arguments select it.
job_rust_tests() {
  (cd rust && cargo test --release "$@")
}

# The adapter crate's tests in one build.
job_compat_tests() {
  (cd compat && cargo test --release "$@")
}

# The default build: no opaque function, no axiom.
job_extract() {
  ./scripts/extract.sh > /dev/null 2>&1 || { echo "extraction FAILED"; exit 1; }
  if ls lean/Slhdsa | grep -q External; then
    echo "FOUND opaque/external declarations in the extraction"; exit 1
  fi
  if grep -nE "^(axiom|opaque|noncomputable opaque)|sorry" lean/Slhdsa/Funs.lean lean/Slhdsa/Types.lean; then
    echo "FOUND an axiom or opaque declaration in the extraction"; exit 1
  fi
}

# The hw-sha2 build: everything but the intrinsic wrappers of sha256::hw::arm and
# sha512::hw::arm, which are defined by the model in lean-hw (Arm.lean,
# Slhdsa/FunsExternal.lean).
job_extract_hw() {
  out=$(./scripts/extract-hw.sh 2>&1) || { echo "$out"; echo "hw-sha2 extraction FAILED"; exit 1; }
  if grep -nE "^(axiom|opaque|noncomputable opaque)|sorry" lean-hw/Slhdsa/Funs.lean lean-hw/Slhdsa/Types.lean; then
    echo "FOUND an axiom or opaque declaration in the hw-sha2 extraction"; exit 1
  fi
  echo "$out" | grep "declarations left"
}

# Every `#print axioms` of one headline or constant-time file reports the three
# standard axioms. $1 is lean or lean-hw, $2 the file under it without `.lean`.
job_axioms() {
  case "$1" in lean) label="" ;; lean-hw) label="lean-hw " ;; esac
  shown=${2#Slhdsa/}
  n=$(grep -c "^#print axioms" "$1/$2.lean")
  out=$(cd "$1" && lake env lean "$2.lean" 2>&1) || { echo "$out" | tail -40; echo "axiom check FAILED for $label$shown.lean"; exit 1; }
  good=$(echo "$out" | grep -Fc "$standard" || true)
  if [ "$good" -ne "$n" ] || echo "$out" | grep -q "error"; then
    echo "$out" | grep -E "error|axioms" | head -20
    echo "axiom check FAILED for $label$shown.lean ($good of $n)"; exit 1
  fi
  echo "$label$shown.lean: $n theorems, each $standard"
}

# The hardware-specific statements: the three top-level hand-offs, the
# kernels, and the guard theorems for a processor without the instructions.
job_hw_theorems() {
  hwthms="slhdsa.chain_blocks_spec slhdsa.compress_spec slhdsa.hw_chain_all_spec
    slhdsa.hw_compress_block_spec slhdsa.compress_block_undef slhdsa.chain_all_undef
    slhdsa.compress_block_no_spec slhdsa.chain_all_no_spec
    slhdsa.S512.compress_spec slhdsa.hw_compress512_spec slhdsa.hw_compress_block512_spec
    slhdsa.compress_block512_undef slhdsa.compress_block512_no_spec"
  n=0
  prog="import Slhdsa.Proofs.ChainTop
import Slhdsa.Proofs.CompressTop
import Slhdsa.Proofs.Compress512Top"
  for t in $hwthms; do n=$((n + 1)); prog="$prog
#print axioms $t"; done
  out=$(cd lean-hw && echo "$prog" | lake env lean --stdin 2>&1) || { echo "$out" | tail -40; echo "hw-sha2 axiom check FAILED for the kernel and guard theorems"; exit 1; }
  good=$(echo "$out" | grep -Fc "$standard" || true)
  if [ "$good" -ne "$n" ] || echo "$out" | grep -q "error"; then
    echo "$out" | head -20
    echo "hw-sha2 axiom check FAILED for the kernel and guard theorems ($good of $n)"; exit 1
  fi
  echo "lean-hw kernel and guard theorems: $n, each $standard"
}

# `sha256::hw_active` and `sha512::hw_active` return the feature tests' answers (by `rfl`;
# they use a subset of the three standard axioms: [propext, Quot.sound]).
job_hw_active() {
  out=$(cd lean-hw && printf 'import Slhdsa.Proofs.Compress512Top\n#print axioms slhdsa.sha256_hw_active_eq\n#print axioms slhdsa.sha512_hw_active_eq\n' | lake env lean --stdin 2>&1)
  [ "$(echo "$out" | grep -c "depends on axioms: \[propext, Quot.sound\]$")" -eq 2 ] || { echo "$out"; echo "hw_active check FAILED"; exit 1; }
  echo "lean-hw hw_active theorems: 2, each depends on axioms: [propext, Quot.sound]"
}

# The model of the wrappers on the cases recorded from a processor
# (vectors/arm-wrappers.txt).
job_wrappers() {
  (cd lean-hw && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt)
}

# Missing, empty and incomplete verification groups must fail before running any hash cases.
job_spectest_malformed() {
  tmp_vectors=$(mktemp)
  for invalid in '{}' '{"sigVer":[]}' '{"sigVer":[{},{}]}'; do
    printf '%s\n' "$invalid" > "$tmp_vectors"
    if (cd lean && .lake/build/bin/spectest 128f ver "$tmp_vectors") >/dev/null 2>&1; then
      rm -f "$tmp_vectors"
      echo "spec test accepted malformed vectors" >&2
      exit 1
    fi
  done
  rm -f "$tmp_vectors"
}

# The Lean specification on the NIST vectors of one parameter set.
job_spectest() {
  (cd lean && .lake/build/bin/spectest "$1" "$2") || { echo "spec test FAILED"; exit 1; }
}

# Security link, both builds: each one's own check, of which this prints the last
# line; on failure, its last 40 lines. One after the other, because the two
# workspaces build the same dependencies in the same place.
job_security() {
  for d in security security-hw; do
    out=$(cd "$d" && scripts/check.sh 2>&1) || { echo "$out" | tail -40; echo "$d check FAILED"; exit 1; }
    echo "$d: $(echo "$out" | grep "headline theorems reported") $(echo "$out" | tail -1)"
  done
}

if [ "${1:-}" = --job ] && [ "$#" -ge 2 ]; then
  name=$2
  shift 2
  "job_$name" "$@"
  exit 0
fi
case "${1:-}" in
  "") mode=ver ;;
  full) mode=all ;;
  *) echo "usage: scripts/check.sh [full]" >&2; exit 2 ;;
esac
[ "$#" -le 1 ] || { echo "usage: scripts/check.sh [full]" >&2; exit 2; }

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
logs=${CHECK_LOGS:-$scratch/logs}
step() { printf '\n== %s\n' "$1"; }
# The Lean build directories, which nothing may write while the checks of step 4 run.
frozen="--frozen lean/.lake/build --frozen lean-hw/.lake/build --frozen .tools/aeneas/backends/lean/.lake/build"
job() { # name, then the function and its arguments
  name=$1
  shift
  printf '%s\tsh scripts/check.sh --job %s\n' "$name" "$*"
}
headline="Theorems ApiTheorems EncodingTheorems Compat128 AdapterTheorems"
ct="Theorems ShakeEncoding ShakeSets Sets/Sha2_128s Sets/Sha2_128f Sets/Sha2_192s Sets/Sha2_192f Sets/Sha2_256s Sets/Sha2_256f"

step "1. the two translations of the crate"
{
  job extract extract
  job extract-hw extract_hw
} | python3 scripts/parallel.py "$logs/1"
grep "declarations left" "$logs/1/extract-hw.log"

step "2. the generated Lean sources, and no placeholder in any proof"
# Constant time: the instrumented copy of each translation and the per-set headline files.
./scripts/ct-gen.sh
python3 -I scripts/gen/ct_thms.py > /dev/null
./scripts/ct-gen.sh hw
# No sorry, axiom, native_decide or bv_decide anywhere in the Lean sources.
if grep -rnwE "sorry|admit|native_decide|bv_decide" lean/Slhdsa lean/Spec lean/Spec.lean lean/Slhdsa.lean \
   || grep -rnE "^[[:space:]]*(axiom|opaque) " lean/Slhdsa lean/Spec; then
  echo "FOUND sorry/axiom/native_decide/bv_decide in the proofs"; exit 1
fi
# The same in any Lean source the hw-sha2 proofs compile, links followed (the
# generated translation, this package's files, the linked proof files, the
# wrapper model and Arm.lean). (`Arm.haveSha2` and `Arm.haveSha512` are `opaque`
# Booleans by design, see lean-hw/Arm.lean; they are constants, not axioms, and
# the axiom checks below would show one.)
hwsrc=$(find -L lean-hw/Slhdsa lean-hw/Slhdsa.lean lean-hw/ArmTest.lean -name '*.lean')
# shellcheck disable=SC2086
if grep -nwE "sorry|admit|native_decide|bv_decide" $hwsrc lean-hw/Arm.lean \
   || grep -nE "^[[:space:]]*(axiom|opaque) " $hwsrc \
   || grep -nE "^[[:space:]]*axiom " lean-hw/Arm.lean; then
  echo "FOUND sorry/axiom/native_decide/bv_decide in the hw-sha2 proofs"; exit 1
fi
if grep -RnwE "sorry|admit|native_decide|bv_decide" lean/Ct lean/Ct.lean \
   || grep -RnE "^[[:space:]]*(axiom|opaque) " lean/Ct lean/Ct.lean; then
  echo "FOUND sorry/axiom/native_decide/bv_decide in the constant-time proofs"; exit 1
fi
if grep -RnwE "sorry|admit|native_decide|bv_decide" lean-hw/Ct lean-hw/Ct.lean \
   || grep -RnE "^[[:space:]]*(axiom|opaque) " lean-hw/Ct lean-hw/Ct.lean; then
  echo "FOUND sorry/axiom/native_decide/bv_decide in the hw constant-time proofs"; exit 1
fi
echo "none found"

step "3. the Lean build of lean/, then of lean-hw/"
# Everything a check of step 4 imports. Lake does not stop two builds from
# compiling the same module at once, so those checks must find nothing left to
# build: scripts/parallel.py --frozen fails the run, naming the files, if one of
# them built anything. The last lines of each list are what the proof gates of
# step 4 build; a gate that comes to need another module is reported that way.
#
# lean/: the refinement proofs of the default build, the specification and its
# test program, the Apple witnesses, the constant-time proofs, the adapter.
# lean-hw/: the same headline files as lean/ (linked) over the hw-sha2
# translation; the build-independent proof files linked from lean/Slhdsa/Proofs;
# this package's own CompressTop.lean, Compress512Top.lean, ChainTop.lean,
# Hw/*.lean (the SHA-256 wrappers, the single-block kernel, and the chain kernel
# generic in N) and Hw512/*.lean (the SHA-512 wrappers and kernel); the wrapper
# model's test; the constant-time proofs; the adapter.
lean_gates="Spec.ArmPublicReject Spec.ArmVerifyLength Spec.ArmPublicKeygen"
hw_gates="Rcni.Top Rcavx.Top X86stream.Top Segmented.Instances Segmentedapi.Top Platformadapter.Apple Platformadapter.Linux Platformadapter.X86
  Platformadapter.Exports X86key.Sets Xfors.Top X86platform.Hypertree X86platform.Sets X86platform.Public
  Portableplatform.Public Armplatform.Keygen Armplatform.LinuxContext Armplatform.LinuxInternal
  Armplatform.LinuxMessageDigest Armwide.LinuxSignature Buffered.ForsHorizontal.Entry Buffered.Host
  Buffered.Process Buffered.SmallWots Cachepath.NativeVerify.ForsWideRowsLeaves
  Cachepath.NativeVerify.ForsWideRowsPairs ForsDriver.Entry Fused.Entry PeerEquality.CallerComplete
  PeerEquality.CallerFacade PeerEquality.CallerSha2 PeerEquality.ExecutionPrefixes PeerEquality.Library
  PeerEquality.Multipart PeerEquality.Outputs PeerEquality.Slots PeerEquality.Wire PeerEquality.Wots
  PeerEquality.Xmss Shakebatch.AppleApi Shakebatch.AppleFacade Shakebatch.LinuxApi Shakebatch.LinuxFacade
  Shakebatch.PortableApi Shakebatch.WidthEightCoverage Shakebatch.X86Api Shakebatch.X86Facade"
# One after the other: each build already uses every processor, and the two
# workspaces build the Aeneas library they share in the same place.
kernels_lean=$(./scripts/check-platform-proof.sh --modules lean)
kernels_hw=$(./scripts/check-platform-proof.sh --modules lean-hw)
# shellcheck disable=SC2086
(cd lean && lake build Slhdsa Spec spectest Spec.AppleKeccakWitness Spec.ApplePublicRejectWitness \
   Spec.ApplePublicKeygenWitness Ct Facade $lean_gates $kernels_lean) \
  > "$scratch/lean.log" 2>&1 || { tail -40 "$scratch/lean.log"; echo "the Lean build of lean/ FAILED"; exit 1; }
echo "lean/ built"
# shellcheck disable=SC2086
(cd lean-hw && lake build Slhdsa Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers \
   Paired.Wrappers Ct Facade $hw_gates $kernels_hw) \
  > "$scratch/lean-hw.log" 2>&1 || { tail -40 "$scratch/lean-hw.log"; echo "the Lean build of lean-hw/ FAILED"; exit 1; }
echo "lean-hw/ built"

step "4. everything else"
kernels=$(./scripts/check-platform-proof.sh --list)
kernel() { printf 'kernel-%s\tsh scripts/check-platform-proof.sh --job %s\n' "$1" "$1"; }
# Slowest first, so that they start first: the three longest translations (the
# kernel list begins with them), then the proof gates and the Rust tests.
{
  for name in $(echo "$kernels" | head -n 3); do kernel "$name"; done
  # Accelerated streaming and RustCrypto trait proofs, the adapter crate, the
  # x86 and portable interfaces, the SHAKE interfaces, and the peer comparisons.
  printf 'shake-platform-api\tpython3 scripts/check-shake-platform-api.py\n'
  printf 'x86-core-proof\t./scripts/check-x86-core-proof.py\n'
  printf 'platform-facade\t./scripts/check-platform-facade.py\n'
  printf 'portable-sha2-api-proof\t./scripts/check-portable-sha2-api-proof.py\n'
  printf 'segmented-continuation\t./scripts/check-segmented-continuation.py\n'
  printf 'segmented-api-proof\t./scripts/check-segmented-api-proof.py\n'
  printf 'compat-proof\t./scripts/check-compat-proof.sh\n'
  printf 'x86-key-proof\t./scripts/check-x86-key-proof.sh\n'
  printf 'x86-fors-proof\t./scripts/check-x86-fors-proof.sh\n'
  printf 'cross-target-outputs\t./scripts/check-cross-target-outputs.py\n'
  printf 'peer-callers\t./scripts/check-peer-callers.sh\n'
  printf 'platform-peer\tpython3 scripts/check-platform-peer.py\n'
  job security security
  # The Rust tests, one build each. Builds of one crate wait for each other in
  # Cargo; their tests then run at the same time.
  job rust-tests rust_tests
  job rust-tests-hw-sha2 rust_tests --features hw-sha2
  job compat-tests compat_tests
  job compat-tests-hw-sha2 compat_tests --features hw-sha2
  job compat-tests-no-default-features compat_tests --no-default-features
  job compat-tests-alloc compat_tests --no-default-features --features alloc
  job compat-tests-getrandom compat_tests --no-default-features --features getrandom
  # Runtime-dispatched SHA kernels on each supported architecture.
  case "$(uname -m)" in
    x86_64|aarch64|arm64)
      job rust-tests-platform-sha2 rust_tests --locked --features platform-sha2
      job compat-tests-platform-sha2 compat_tests --locked --features platform-sha2 ;;
  esac
  for name in $(echo "$kernels" | tail -n +4); do kernel "$name"; done
  # The Apple release image: no opaque function, no axiom.
  if [ "$(uname -s)-$(uname -m)" = Darwin-arm64 ]; then
    printf 'apple-rejection\tpython3 scripts/apple-binary/current_rejection.py\n'
    printf 'apple-keygen\tpython3 scripts/apple-binary/current_keygen.py\n'
  fi
  for s in 128s 128f 192s 192f 256s 256f shake-128s shake-128f shake-192s shake-192f shake-256s shake-256f; do
    job "spectest-$s" spectest "$s" "$mode"
  done
  job spectest-malformed spectest_malformed
  for f in $headline; do
    job "headline-lean-$f" axioms lean "Slhdsa/$f"
    job "headline-hw-$f" axioms lean-hw "Slhdsa/$f"
  done
  for f in $ct; do
    job "ct-lean-$(echo "$f" | tr / -)" axioms lean "Ct/$f"
    job "ct-hw-$(echo "$f" | tr / -)" axioms lean-hw "Ct/$f"
  done
  job hw-theorems hw_theorems
  job hw-active hw_active
  job wrappers wrappers
} | python3 scripts/parallel.py $frozen "$logs/4"

step "what the checks reported"
for log in "$logs"/4/rust-tests*.log "$logs"/4/compat-tests*.log; do
  echo "$(basename "$log" .log): $(awk '/^test result: ok/ { n += $4 } END { print n + 0 }' "$log") tests passed"
done
for f in $headline; do tail -n 1 "$logs/4/headline-lean-$f.log"; done
for f in $headline; do tail -n 1 "$logs/4/headline-hw-$f.log"; done
tail -n 1 "$logs/4/hw-theorems.log" "$logs/4/hw-active.log" | grep -v "^==>" | grep .
for f in $ct; do tail -n 1 "$logs/4/ct-lean-$(echo "$f" | tr / -).log"; done
for f in $ct; do tail -n 1 "$logs/4/ct-hw-$(echo "$f" | tr / -).log"; done
tail -n 2 "$logs/4/security.log"
echo "$(cat "$logs"/4/kernel-*.log | grep -Fc "' $standard") kernel theorems on the standard axioms"

echo "All checks passed."
