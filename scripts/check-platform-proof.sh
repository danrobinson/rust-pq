#!/bin/sh
# Re-extract the production architecture-specific functions and kernel-check their lane specifications.
#
# Each job_* function below is one independent check: it translates some functions
# afresh, compares the translation with the stored one, and has Lean print the
# axioms of the theorems that rest on it. With no argument this script builds the
# Lean modules the jobs import and then runs the jobs at the same time
# (scripts/parallel.py; CHECK_JOBS sets how many at once, CHECK_LOGS keeps their
# output). KERNEL_SCOPE=sha2 leaves out Keccak, the SHAKE parameter sets and the
# wider interfaces.
#
#   --list          print the names of the jobs
#   --modules DIR   print the Lean modules the jobs import from DIR (lean or lean-hw)
#   --job NAME      run one job; the Lean modules must already be built
#
# scripts/check.sh and scripts/check-verify.sh use these three to run the jobs in
# one pool with their own.
set -eu
cd "$(dirname "$0")/.."
root=$PWD
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
same_translation() {
  # Source positions move when an unrelated function changes size. Compare
  # every declaration, type, term, source path and macro origin.
  for side in 1 2; do
    case $side in 1) input=$1 ;; 2) input=$2 ;; esac
    sed -E "/^[[:space:]]+Source: '/s/lines [0-9]+:[0-9]+-[0-9]+:[0-9]+/lines <span>/g" "$input" > "$scratch/translation-$side"
  done
  cmp "$scratch/translation-1" "$scratch/translation-2" || {
    echo "Translation changed: $1 versus $2" >&2
    return 1
  }
}
extract() {
  package=$1
  namespace=$2
  llbc=$3
  shift 3
  arch=${platform_arch:-x86_64-unknown-linux-gnu}
  opaque=core::core_arch
  proofdir=lean
  if [ "$package" = Paired ]; then
    arch=aarch64-unknown-linux-gnu
    opaque=slhdsa::sha512::hw::arm
    proofdir=lean-hw
  fi
  case "$package" in
    Parent512|Gather512|Keypadding|Store256|Digest256|Parentblock|Parentx86|Parentarm|Leaf256|Parent256|Chainni|Chainvectors|Chainwrite|Chainwide|Chainavx2|Chainportable|Chainx86|Wots|Wotsx86|Wotswide|Wotsapi|Treehash|Keccakscalar|S8word|S8table|S8driver|S512driver|S512schedule|Kdiag|Kgridbulk|Kxouter|Kmixed|Kmixedperm|Kavx|Ksha3|Kneon|Kavxperm|Kappleperm|Kappleone|Kapplebulk|Kappleouter|Kneonperm|Kxdispatch|Kadisp|Koriented|Kbulk|Kspongel|Shakeabs|Xmssroot|Xmsskeys|Streamround|Armstream|Streamstep|Streamscalar|Streamvector|X86remainder|X86stream) proofdir=lean-hw ;;
  esac
  mkdir "$scratch/$package"
  (cd rust && CARGO_TARGET_DIR="$root/rust/target/charon" "$root/.tools/aeneas/charon/bin/charon" cargo --preset=aeneas "$@" \
    --opaque "$opaque" --dest-file "$scratch/$llbc.llbc" -- \
    --locked --features platform-sha2 --target "$arch")
  # -sequential: Aeneas otherwise starts two threads per processor, which made a
  # translation two to four times slower even on an idle machine, and far slower
  # with several running. The output is the same.
  .tools/aeneas/bin/aeneas -backend lean -sequential -abort-on-error -no-progress-bar -namespace "$namespace" \
    -split-files -dest "$scratch/$package" "$scratch/$llbc.llbc"
  if [ "$package" = Armstream ] && [ "$arch" = aarch64-apple-darwin ]; then
    # Apple uses a separate SHA-512 single-block implementation. All definitions
    # reachable from both streaming entry points must match the Linux proof.
    same_translation "$scratch/$package/Types.lean" "$proofdir/$package/Types.lean"
    sed '/^\/-- \[slhdsa::sha512::compress\]:$/,/^$/d' "$proofdir/$package/Funs.lean" > "$scratch/shared-arm-stream"
    same_translation "$scratch/$package/Funs.lean" "$scratch/shared-arm-stream"
  else
    for name in Types Funs; do
      same_translation "$scratch/$package/$name.lean" "$proofdir/$package/$name.lean"
    done
  fi
  # scripts/check-verify.sh reads which translations this run compared.
  [ -z "${BOUND_TRANSLATIONS:-}" ] || echo "$package $arch" >> "$BOUND_TRANSLATIONS"
  if [ "$package" = Keypadding ] || [ "$package" = Parentblock ] || [ "$package" = Streamround ] || [ "$package" = Keccakscalar ] || [ "$package" = Koriented ]; then
    # All operations in this extraction are implemented by Aeneas.
    for template in "$scratch/$package/"*External_Template.lean; do
      test ! -e "$template"
    done
    return
  fi
  if [ "$package" = Xmsskeys ]; then
    # Charon wraps the long mutable-chunk iterator declaration after the keyword.
    awk '/^axiom$/ { getline; print $1; next } /^axiom / { print $2 }' "$scratch/$package/"*External_Template.lean | LC_ALL=C sort > "$scratch/actual"
    return
  fi
  sed -n 's/^axiom \([^ :]*\).*/\1/p' "$scratch/$package/"*External_Template.lean | LC_ALL=C sort > "$scratch/actual"
}

job_Platform() {
extract Platform PlatformRust platform --start-from 'crate::sha256::x86::avx512::compress' \
  --start-from 'crate::sha512::x86::compress'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_add_epi32
core.core_arch.x86.avx512f._mm512_add_epi64
core.core_arch.x86.avx512f._mm512_ror_epi32
core.core_arch.x86.avx512f._mm512_ror_epi64
core.core_arch.x86.avx512f._mm512_set1_epi32
core.core_arch.x86.avx512f._mm512_set1_epi64
core.core_arch.x86.avx512f._mm512_srli_epi32
core.core_arch.x86.avx512f._mm512_srli_epi64
core.core_arch.x86.avx512f._mm512_ternarylogic_epi32
core.core_arch.x86.avx512f._mm512_ternarylogic_epi64
NAMES
cmp "$scratch/actual" "$scratch/expected"
extract Avx2 Avx2Rust avx2 --start-from 'crate::sha256::x86::avx2::compress8'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m256i
core.core_arch.x86.__m256i.Insts.CoreCloneClone.clone
core.core_arch.x86.avx._mm256_set1_epi32
core.core_arch.x86.avx._mm256_set_epi32
core.core_arch.x86.avx._mm256_setzero_si256
core.core_arch.x86.avx2._mm256_add_epi32
core.core_arch.x86.avx2._mm256_and_si256
core.core_arch.x86.avx2._mm256_andnot_si256
core.core_arch.x86.avx2._mm256_or_si256
core.core_arch.x86.avx2._mm256_slli_epi32
core.core_arch.x86.avx2._mm256_srli_epi32
core.core_arch.x86.avx2._mm256_xor_si256
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean && lake build Platform && lake env lean --stdin > "$scratch/axioms" <<'LEAN'
import Platform
#print axioms slhdsa.X86.round_spec
#print axioms slhdsa.X86.compress_spec
#print axioms slhdsa.X86.S512.compress_spec
LEAN
)
for name in round_spec compress_spec S512.compress_spec; do
  grep -Fx "'slhdsa.X86.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/axioms"
done
(cd lean-hw && lake build Slhdsa.Proofs.Platform && lake env lean Slhdsa/Proofs/Platform.lean > "$scratch/blocks")
for name in X86 X86.S512 Avx2; do
  grep -Fx "'slhdsa.$name.compress_block_spec' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/blocks"
done
}

job_Paired() {
extract Paired PairedRust paired --start-from 'crate::sha512::paired::compress_parents'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.arm_shared.neon.uint64x2_t
core.hint.black_box
sha512.hw.arm.add
sha512.hw.arm.ext1
sha512.hw.arm.load_be
sha512.hw.arm.load_words
sha512.hw.arm.sha512h
sha512.hw.arm.sha512h2
sha512.hw.arm.sha512su0
sha512.hw.arm.sha512su1
sha512.hw.arm.store_be
NAMES
cmp "$scratch/actual" "$scratch/expected"
# `store_be` is the one wrapper only this build has. Paired/Wrappers.lean ties its
# definition to the plain function ArmTest.lean runs on the recorded cases.
(cd lean-hw && lake build Paired.Proof Paired.Wrappers && lake env lean --stdin > "$scratch/paired-axioms.log" <<'LEAN'
import Paired.Proof
import Paired.Wrappers
#print axioms slhdsa.H512.Paired.parents_spec
#print axioms slhdsa.H512.Paired.rounds_spec
#print axioms slhdsa.wr512_store_be
#print axioms slhdsa.wr512_store_be_undef
LEAN
)
for name in H512.Paired.parents_spec H512.Paired.rounds_spec wr512_store_be wr512_store_be_undef; do
  grep -Fx "'slhdsa.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/paired-axioms.log"
done
}

job_Shani() {
extract Shani ShaNiRust shani --start-from 'crate::sha256::x86::compress_pair'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m128i
core.core_arch.x86.sha._mm_sha256msg1_epu32
core.core_arch.x86.sha._mm_sha256msg2_epu32
core.core_arch.x86.sha._mm_sha256rnds2_epu32
core.core_arch.x86.sse2._mm_add_epi32
core.core_arch.x86.sse2._mm_set_epi32
core.core_arch.x86.sse2._mm_shuffle_epi32
core.core_arch.x86.sse41._mm_extract_epi32
core.core_arch.x86.ssse3._mm_alignr_epi8
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Slhdsa.Proofs.ShaNi && lake env lean --stdin > "$scratch/shani-axioms.log" <<'LEAN'
import Slhdsa.Proofs.ShaNi
#print axioms slhdsa.Intel.compress_pair_spec
LEAN
)
grep -Fx "'slhdsa.Intel.compress_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/shani-axioms.log"
}

job_Parent512() {
extract Parent512 ParentsRust parent512 --start-from 'crate::sha512::x86::compress_parents'
cat > "$scratch/expected" <<'NAMES'
Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
core.array.Array.map
core.array.iter.IntoIter
core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_add_epi64
core.core_arch.x86.avx512f._mm512_ror_epi64
core.core_arch.x86.avx512f._mm512_set1_epi64
core.core_arch.x86.avx512f._mm512_srli_epi64
core.core_arch.x86.avx512f._mm512_ternarylogic_epi64
core.intrinsics.transmute
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Parent512.Proof && lake env lean --stdin > "$scratch/parent512-axioms.log" <<'LEAN'
import Parent512.Proof
#print axioms slhdsa.X86.S512.Parents.parents_spec
LEAN
)
grep -Fx "'slhdsa.X86.S512.Parents.parents_spec' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/parent512-axioms.log"
}

job_Gather512() {
extract Gather512 GatherRust gather512 --start-from 'crate::sha512::x86::key_digests' \
  --opaque 'crate::sha256::x86::avx512_available'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m128i
core.core_arch.x86.__m256i
core.core_arch.x86.__m512i
core.core_arch.x86.avx._mm256_set1_epi32
core.core_arch.x86.avx._mm256_set_epi32
core.core_arch.x86.avx2._mm256_mullo_epi32
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_add_epi64
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.avx512f._mm512_mask_i32gather_epi64
core.core_arch.x86.avx512f._mm512_ror_epi64
core.core_arch.x86.avx512f._mm512_set1_epi64
core.core_arch.x86.avx512f._mm512_setzero_si512
core.core_arch.x86.avx512f._mm512_srli_epi64
core.core_arch.x86.avx512f._mm512_ternarylogic_epi64
core.core_arch.x86.sse2._mm_set_epi32
core.intrinsics.transmute
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
sha256.x86.avx512_available
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Gather512.Fips && lake env lean --stdin > "$scratch/gather512-axioms.log" <<'LEAN'
import Gather512.Fips
#print axioms slhdsa.X86.S512.Gather.key_digests_spec
#print axioms slhdsa.X86.S512.Gather.tweakable_digest_spec
LEAN
)
for name in key_digests_spec tweakable_digest_spec; do
  grep -Fx "'slhdsa.X86.S512.Gather.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/gather512-axioms.log"
done
}

job_Keypadding() {
extract Keypadding PadRust keypadding --start-from 'crate::xmss::wide::prepare_message'
(cd lean-hw && lake build Keypadding.Proof && lake env lean --stdin > "$scratch/keypadding-axioms.log" <<'LEAN'
import Keypadding.Proof
#print axioms slhdsa.X86.Keypadding.prepare_message_spec
#print axioms slhdsa.X86.Keypadding.padded_endpoints
LEAN
)
for name in prepare_message_spec padded_endpoints; do
  grep -Fx "'slhdsa.X86.Keypadding.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/keypadding-axioms.log"
done
}

job_Store256() {
extract Store256 StoreRust store256 --start-from 'crate::sha256::x86::avx512::write_words'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m128i
core.core_arch.x86.__m512i
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.avx512f._mm512_unpackhi_epi32
core.core_arch.x86.avx512f._mm512_unpackhi_epi64
core.core_arch.x86.avx512f._mm512_unpacklo_epi32
core.core_arch.x86.avx512f._mm512_unpacklo_epi64
core.core_arch.x86.sse2._mm_set_epi32
core.intrinsics.transmute
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Store256.Proof && lake env lean --stdin > "$scratch/store256-axioms.log" <<'LEAN'
import Store256.Proof
#print axioms slhdsa.X86.Store.write_words_spec
LEAN
)
grep -Fx "'slhdsa.X86.Store.write_words_spec' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/store256-axioms.log"
}

job_Digest256() {
extract Digest256 DigestRust digest256 --start-from 'crate::sha256::x86::key_digests' \
  --opaque 'crate::sha256::x86::avx512_available' --opaque 'crate::sha256::x86::avx512::compress' \
  --opaque 'crate::sha256::x86::avx512::round' --opaque 'crate::sha256::x86::avx512::write_words'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m128i
core.core_arch.x86.__m512i
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32
core.core_arch.x86.avx512f._mm512_mullo_epi32
core.core_arch.x86.avx512f._mm512_set1_epi32
core.core_arch.x86.avx512f._mm512_set_epi32
core.core_arch.x86.avx512f._mm512_setzero_si512
core.core_arch.x86.sse2._mm_set_epi32
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
sha256.x86.avx512.compress
sha256.x86.avx512.round
sha256.x86.avx512.write_words
sha256.x86.avx512_available
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Digest256.Fips && lake env lean --stdin > "$scratch/digest256-axioms.log" <<'LEAN'
import Digest256.Fips
#print axioms slhdsa.X86.Digest.key_digests_spec
#print axioms slhdsa.X86.Digest.tweakable_digest_spec
LEAN
)
for name in key_digests_spec tweakable_digest_spec; do
  grep -Fx "'slhdsa.X86.Digest.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/digest256-axioms.log"
done
}

job_Parentblock() {
# The same parent message constructor is compiled on both architectures.
for platform_arch in x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu; do
  extract Parentblock ParentBlockRust parentblock --start-from 'crate::sha512::parents::parent_block'
  rm -r "$scratch/Parentblock"
done
unset platform_arch
(cd lean-hw && lake build Parentblock.Fips && lake env lean --stdin > "$scratch/parentblock-axioms.log" <<'LEAN'
import Parentblock.Fips
#print axioms slhdsa.PlatformParent.parent_block_spec
#print axioms slhdsa.PlatformParent.x86_parents
#print axioms slhdsa.PlatformParent.arm_parents
LEAN
)
for name in parent_block_spec x86_parents arm_parents; do
  grep -Fx "'slhdsa.PlatformParent.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/parentblock-axioms.log"
done
}

job_Parentdriver() {
for package in Parentx86 Parentarm; do
  case "$package" in
    Parentx86) driver_llbc=parentx86; platform_arch=x86_64-unknown-linux-gnu
      available=sha256.x86.avx512_available
      compress=sha512.x86.compress_parents ;;
    Parentarm) driver_llbc=parentarm; platform_arch=aarch64-unknown-linux-gnu
      available=sha512.hw.arm.available
      compress=sha512.paired.compress_parents ;;
  esac
  extract "$package" "${package}Rust" "$driver_llbc" \
    --start-from 'crate::sha512::parents::parents' --start-from 'crate::sha512::parents::path_parents' \
    --opaque 'crate::address' --opaque 'crate::sha512::parents::parent_block' \
    --opaque 'crate::sha256::x86::avx512_available' --opaque 'crate::sha512::x86::compress_parents' \
    --opaque 'crate::sha512::paired::compress_parents' --opaque 'crate::sha512::hw::arm::available'
  printf '%s\n' address.Adrs address.Adrs.with_word3 sha512.parents.parent_block \
    "$available" "$compress" | LC_ALL=C sort > "$scratch/expected"
  cmp "$scratch/actual" "$scratch/expected"
done
unset platform_arch
(cd lean-hw && lake build Parentdriver.Proof && lake env lean Parentdriver/Proof.lean > "$scratch/driver-axioms.log")
for name in unsupported_width x86_tree_spec arm_tree_spec x86_path_spec arm_path_spec; do
  grep -Fx "'slhdsa.PlatformParent.Driver.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/driver-axioms.log"
done
}

job_Leaf256() {
extract Leaf256 LeafRust leaf256 --start-from 'crate::sha256::x86::fors_leaves' \
  --opaque 'crate::sha256::x86::avx512_available' --opaque 'crate::sha256::x86::avx512::compress' \
  --opaque 'crate::sha256::x86::avx512::round' --opaque 'crate::sha256::x86::avx512::write_words'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_add_epi32
core.core_arch.x86.avx512f._mm512_and_si512
core.core_arch.x86.avx512f._mm512_or_si512
core.core_arch.x86.avx512f._mm512_set1_epi32
core.core_arch.x86.avx512f._mm512_set_epi32
core.core_arch.x86.avx512f._mm512_slli_epi32
core.core_arch.x86.avx512f._mm512_srli_epi32
core.core_arch.x86.avx512f._mm512_xor_si512
sha256.x86.avx512.compress
sha256.x86.avx512.round
sha256.x86.avx512.write_words
sha256.x86.avx512_available
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Leaf256.Fips && lake env lean --stdin > "$scratch/leaf-axioms.log" <<'LEAN'
import Leaf256.Fips
#print axioms slhdsa.X86.Leaf.fors_node_spec
#print axioms slhdsa.X86.Leaf.fors_leaves_spec
#print axioms slhdsa.X86.Leaf.short_block
#print axioms slhdsa.X86.Leaf.words_spec
#print axioms slhdsa.X86.Leaf.initial_spec
#print axioms slhdsa.X86.Leaf.first_two
#print axioms slhdsa.X86.Leaf.pack_words
LEAN
)
for name in fors_node_spec fors_leaves_spec short_block words_spec initial_spec first_two pack_words; do
  grep -Fx "'slhdsa.X86.Leaf.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/leaf-axioms.log"
done
}

job_Parent256() {
extract Parent256 TreeRust parent256 --start-from 'crate::sha256::x86::fors_parents' \
  --opaque 'crate::sha256::x86::avx512_available' --opaque 'crate::sha256::x86::avx512::compress' \
  --opaque 'crate::sha256::x86::avx512::round' --opaque 'crate::sha256::x86::avx512::write_words'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m128i
core.core_arch.x86.__m512i
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_add_epi32
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32
core.core_arch.x86.avx512f._mm512_or_si512
core.core_arch.x86.avx512f._mm512_set1_epi32
core.core_arch.x86.avx512f._mm512_set_epi32
core.core_arch.x86.avx512f._mm512_setzero_si512
core.core_arch.x86.avx512f._mm512_slli_epi32
core.core_arch.x86.avx512f._mm512_srli_epi32
core.core_arch.x86.sse2._mm_set_epi32
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
sha256.x86.avx512.compress
sha256.x86.avx512.round
sha256.x86.avx512.write_words
sha256.x86.avx512_available
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Parent256.Top && lake env lean --stdin > "$scratch/tree-axioms.log" <<'LEAN'
import Parent256.Top
#print axioms slhdsa.X86.Parent.pair_block
#print axioms slhdsa.X86.Parent.words_spec
#print axioms slhdsa.X86.Parent.initial_spec
#print axioms slhdsa.X86.Parent.first_four
#print axioms slhdsa.X86.Parent.gather_pairs
#print axioms slhdsa.X86.Parent.shuffled_pairs
#print axioms slhdsa.X86.Parent.read_child
#print axioms slhdsa.X86.Parent.pack_children
#print axioms slhdsa.X86.Parent.child_word
#print axioms slhdsa.X86.Parent.serialize_children
#print axioms slhdsa.X86.Parent.message_layout
#print axioms slhdsa.X86.Parent.prepare_spec
#print axioms slhdsa.X86.Parent.hash_batch_spec
#print axioms slhdsa.X86.Parent.children_intact
#print axioms slhdsa.X86.Parent.advance
#print axioms slhdsa.X86.Parent.batches_spec
#print axioms slhdsa.X86.Parent.fors_parents_spec
#print axioms slhdsa.X86.Parent.short_count
#print axioms slhdsa.X86.Parent.unsupported_width
LEAN
)
for name in pair_block words_spec initial_spec first_four gather_pairs shuffled_pairs read_child pack_children child_word serialize_children message_layout prepare_spec hash_batch_spec children_intact advance batches_spec fors_parents_spec short_count unsupported_width; do
  grep -Fx "'slhdsa.X86.Parent.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/tree-axioms.log"
done
}

job_Chainni() {
extract Chainni ChainNiRust chainni --start-from 'crate::sha256::x86::chains' \
  --opaque 'crate::hash::chain_blocks_portable' --opaque 'crate::sha256::x86::compress_pair'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m128i
core.core_arch.x86.sse2._mm_set_epi32
core.core_arch.x86.sse2._mm_shuffle_epi32
core.core_arch.x86.sse41._mm_blend_epi16
core.core_arch.x86.ssse3._mm_alignr_epi8
hash.chain_blocks_portable
sha256.x86.compress_pair
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Chainni.Top && lake env lean --stdin > "$scratch/chainni-axioms.log" <<'LEAN'
import Chainni.Top
#print axioms slhdsa.Intel.Chain.chains_spec
#print axioms slhdsa.Intel.Chain.pack_spec
#print axioms slhdsa.Intel.Chain.shared_spec
#print axioms slhdsa.Intel.Chain.group_spec
LEAN
)
for name in chains_spec pack_spec shared_spec group_spec; do
  grep -Fx "'slhdsa.Intel.Chain.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/chainni-axioms.log"
done
}

job_Chainvectors() {
extract Chainvectors ChainVectorRust chainvectors --start-from 'crate::sha256::x86::avx512::chain_address' \
  --start-from 'crate::sha256::x86::avx512::chain_value' --start-from 'crate::sha256::x86::avx512::chain_done'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_and_si512
core.core_arch.x86.avx512f._mm512_mask_mov_epi32
core.core_arch.x86.avx512f._mm512_or_si512
core.core_arch.x86.avx512f._mm512_slli_epi32
core.core_arch.x86.avx512f._mm512_srli_epi32
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Chainvectors.Words && lake env lean --stdin > "$scratch/chainvectors-axioms.log" <<'LEAN'
import Chainvectors.Words
#print axioms slhdsa.X86.Chain.address_spec
#print axioms slhdsa.X86.Chain.value_spec
#print axioms slhdsa.X86.Chain.saved_spec
LEAN
)
for name in address_spec value_spec saved_spec; do
  grep -Fx "'slhdsa.X86.Chain.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/chainvectors-axioms.log"
done
}

job_Chainwrite() {
extract Chainwrite ChainWriteRust chainwrite --start-from 'crate::sha256::x86::avx512::write_finished' \
  --opaque 'crate::sha256::x86::avx512::transpose_rows'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m128i
core.core_arch.x86.__m512i
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.sse2._mm_set_epi32
core.num.U16.trailing_zeros
sha256.x86.avx512.transpose_rows
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Chainwrite.Top && lake env lean --stdin > "$scratch/chainwrite-axioms.log" <<'LEAN'
import Chainwrite.Top
#print axioms slhdsa.X86.Chain.write_finished_spec
#print axioms slhdsa.X86.Chain.write_index_spec
#print axioms slhdsa.X86.Chain.write_chunk_spec
LEAN
)
for name in write_finished_spec write_index_spec write_chunk_spec; do
  grep -Fx "'slhdsa.X86.Chain.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/chainwrite-axioms.log"
done
}

job_Chainwide() {
extract Chainwide ChainWideRust chainwide --start-from 'crate::sha256::x86::avx512::chains' \
  --opaque 'crate::sha256::x86::chains' \
  --opaque 'crate::sha256::x86::avx512::compression_step' \
  --opaque 'crate::sha256::x86::avx512::round' \
  --opaque 'crate::sha256::x86::avx512::write_finished' \
  --opaque 'crate::sha256::x86::avx512::chain_address' \
  --opaque 'crate::sha256::x86::avx512::chain_value' \
  --opaque 'crate::sha256::x86::avx512::chain_done' \
  --opaque 'crate::sha256::x86::sha_ni::get'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m128i
core.core_arch.x86.__m512i
core.core_arch.x86.__m512i.Insts.CoreCloneClone.clone
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_add_epi32
core.core_arch.x86.avx512f._mm512_and_si512
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.avx512f._mm512_cmpeq_epi32_mask
core.core_arch.x86.avx512f._mm512_cmplt_epu32_mask
core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32
core.core_arch.x86.avx512f._mm512_maskz_loadu_epi32
core.core_arch.x86.avx512f._mm512_set1_epi32
core.core_arch.x86.avx512f._mm512_set_epi32
core.core_arch.x86.avx512f._mm512_setzero_si512
core.core_arch.x86.sse2._mm_set_epi32
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
sha256.x86.avx512.chain_address
sha256.x86.avx512.chain_done
sha256.x86.avx512.chain_value
sha256.x86.avx512.compression_step
sha256.x86.avx512.round
sha256.x86.avx512.write_finished
sha256.x86.chains
sha256.x86.sha_ni.get
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Chainwide.Top && lake env lean --stdin > "$scratch/chainwide-axioms.log" <<'LEAN'
import Chainwide.Top
#print axioms slhdsa.X86.Chain.chains_spec
#print axioms slhdsa.X86.Chain.load_ranges_spec
#print axioms slhdsa.X86.Chain.iteration_spec
#print axioms slhdsa.X86.Chain.active_has_budget
#print axioms slhdsa.X86.Chain.compression_step_spec
#print axioms slhdsa.X86.Chain.start_mask
#print axioms slhdsa.X86.Chain.end_mask
#print axioms slhdsa.X86.Chain.input_words
#print axioms slhdsa.X86.Chain.broadcast_spec
#print axioms slhdsa.X86.Chain.prefix_spec
LEAN
)
for name in chains_spec input_words broadcast_spec prefix_spec compression_step_spec start_mask end_mask load_ranges_spec iteration_spec active_has_budget; do
  grep -Fx "'slhdsa.X86.Chain.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/chainwide-axioms.log"
done
}

job_Chainavx2() {
extract Chainavx2 ChainAvx2Rust chainavx2 --start-from 'crate::sha256::x86::avx2::chains' \
  --opaque 'crate::sha256::x86::avx2::compress8' --opaque 'crate::hash::chain_blocks_portable'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m256i
core.core_arch.x86.avx._mm256_set1_epi32
core.intrinsics.transmute
core.slice.Slice.as_chunks_mut
hash.chain_blocks_portable
sha256.x86.avx2.compress8
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Chainavx2.Top && lake env lean --stdin > "$scratch/avx2-chain-axioms" <<'LEAN'
import Chainavx2.Top
#print axioms slhdsa.Avx2.Chain.chains_spec
#print axioms slhdsa.Avx2.Chain.groups_spec
#print axioms slhdsa.Avx2.Chain.batch_steps_spec
#print axioms slhdsa.Avx2.Chain.step_spec
#print axioms slhdsa.Avx2.Chain.store_bytes_spec
#print axioms slhdsa.Avx2.Chain.longest_spec
#print axioms slhdsa.Avx2.Chain.range_lengths_spec
#print axioms slhdsa.Avx2.Chain.addresses_spec
#print axioms slhdsa.Avx2.Chain.broadcast_spec
#print axioms slhdsa.Avx2.Chain.digest_lanes_spec
#print axioms slhdsa.Avx2.Chain.word_store_spec
#print axioms ChainAvx2Rust.chunks_roundtrip
LEAN
)
for name in slhdsa.Avx2.Chain.chains_spec slhdsa.Avx2.Chain.groups_spec slhdsa.Avx2.Chain.batch_steps_spec slhdsa.Avx2.Chain.step_spec slhdsa.Avx2.Chain.store_bytes_spec slhdsa.Avx2.Chain.longest_spec slhdsa.Avx2.Chain.range_lengths_spec slhdsa.Avx2.Chain.addresses_spec slhdsa.Avx2.Chain.broadcast_spec slhdsa.Avx2.Chain.digest_lanes_spec slhdsa.Avx2.Chain.word_store_spec ChainAvx2Rust.chunks_roundtrip; do
  grep -Fx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/avx2-chain-axioms"
done
}

job_Chainx86() {
extract Chainx86 ChainX86Rust chainx86 --start-from 'crate::sha256::x86::chain_blocks' \
  --opaque 'crate::hash::chain_blocks_portable' --opaque 'crate::sha256::x86::avx2::chains' \
  --opaque 'crate::sha256::x86::avx512::chains' --opaque 'crate::sha256::x86::chains' \
  --opaque 'crate::sha256::x86::has_avx512::get' --opaque 'crate::sha256::x86::has_avx2::get' \
  --opaque 'crate::sha256::x86::sha_ni::get'
cat > "$scratch/expected" <<'NAMES'
hash.chain_blocks_portable
sha256.x86.avx2.chains
sha256.x86.avx512.chains
sha256.x86.chains
sha256.x86.has_avx2.get
sha256.x86.has_avx512.get
sha256.x86.sha_ni.get
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Chainx86.Top && lake env lean --stdin > "$scratch/x86-chain-axioms" <<'LEAN'
import Chainx86.Top
#print axioms slhdsa.X86.Dispatch.chains_spec
#print axioms slhdsa.X86.Dispatch.fallback_eq
LEAN
)
for name in chains_spec fallback_eq; do
  grep -Fx "'slhdsa.X86.Dispatch.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/x86-chain-axioms"
done
}

job_Wots() {
extract Wots WotsRust wots --start-from 'crate::sha256::x86::avx512::wots_endpoints' \
  --start-from 'crate::sha256::x86::avx512::recover' --opaque 'crate::sha256::x86::avx512::write_words' \
  --opaque 'crate::sha256::x86::avx512::round' --opaque 'crate::sha256::x86::avx512::compression_step' \
  --opaque 'crate::hash::short_block'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m128i
core.core_arch.x86.__m512i
core.core_arch.x86.__m512i.Insts.CoreCloneClone.clone
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_add_epi32
core.core_arch.x86.avx512f._mm512_and_si512
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.avx512f._mm512_cmpeq_epi32_mask
core.core_arch.x86.avx512f._mm512_cmpge_epi32_mask
core.core_arch.x86.avx512f._mm512_loadu_si512
core.core_arch.x86.avx512f._mm512_mask_add_epi32
core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32
core.core_arch.x86.avx512f._mm512_mask_mov_epi32
core.core_arch.x86.avx512f._mm512_mask_sub_epi32
core.core_arch.x86.avx512f._mm512_mullo_epi32
core.core_arch.x86.avx512f._mm512_or_si512
core.core_arch.x86.avx512f._mm512_set1_epi32
core.core_arch.x86.avx512f._mm512_set_epi32
core.core_arch.x86.avx512f._mm512_setzero_si512
core.core_arch.x86.avx512f._mm512_slli_epi32
core.core_arch.x86.avx512f._mm512_srli_epi32
core.core_arch.x86.avx512f._mm512_xor_si512
core.core_arch.x86.sse2._mm_set_epi32
core.num.U16.trailing_zeros
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
core.slice.SliceArray.as_flattened
hash.short_block
sha256.x86.avx512.compression_step
sha256.x86.avx512.round
sha256.x86.avx512.write_words
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Wots.Slots Wots.Input Wots.Fips Wots.Serialize Wots.Address Wots.Driver Wots.Recovery && lake env lean --stdin > "$scratch/wots-axioms" <<'LEAN'
import Wots.Slots
import Wots.Input
import Wots.Fips
import Wots.Serialize
import Wots.Address
import Wots.Driver
import Wots.Recovery
#print axioms slhdsa.X86.Wots.account_retirement
#print axioms slhdsa.X86.Wots.loop_endpoints
#print axioms slhdsa.X86.Wots.recover_fips
#print axioms slhdsa.X86.Wots.change_chain_word
#print axioms slhdsa.X86.Wots.load_chains
#print axioms slhdsa.X86.Wots.cycle_chains
#print axioms slhdsa.X86.Wots.loaded_chain
#print axioms slhdsa.X86.Wots.advance_chain
#print axioms slhdsa.X86.Wots.recovery_descent
#print axioms slhdsa.X86.Wots.recovery_terminates
#print axioms slhdsa.X86.Wots.run_recovery_entry
#print axioms slhdsa.X86.Wots.recover_total
#print axioms slhdsa.X86.Wots.refill_owns
#print axioms slhdsa.X86.Wots.finish_owned
#print axioms slhdsa.X86.Wots.cycle_body_eq
#print axioms slhdsa.X86.Wots.recovery_f_spec
#print axioms slhdsa.X86.Wots.compress_round_spec
#print axioms slhdsa.X86.Wots.refill_load_spec
#print axioms slhdsa.X86.Wots.retire_spec
#print axioms slhdsa.X86.Wots.finish_spec
#print axioms slhdsa.X86.Wots.pack_high_spec
#print axioms slhdsa.X86.Wots.refill_spec
#print axioms slhdsa.X86.Wots.load_lanes_spec
#print axioms slhdsa.X86.Wots.signature_words
#print axioms slhdsa.X86.Wots.order_spec
#print axioms slhdsa.X86.Wots.order_partition
#print axioms slhdsa.X86.Wots.bypass_spec
#print axioms slhdsa.X86.Wots.preparation_spec
#print axioms slhdsa.X86.Wots.recover_eq
#print axioms slhdsa.X86.Wots.histogram_spec
#print axioms slhdsa.X86.Wots.offsets_spec
#print axioms slhdsa.X86.Wots.endpoints_fips
#print axioms slhdsa.X86.Wots.placed_lane
#print axioms slhdsa.X86.Wots.batch_frame
#print axioms slhdsa.X86.Wots.write_batch_spec
#print axioms slhdsa.X86.Wots.store_batch_eq
#print axioms slhdsa.X86.Wots.entry_spec
#print axioms slhdsa.X86.Wots.batch_body_eq
#print axioms slhdsa.X86.Wots.batch_fips
#print axioms slhdsa.X86.Wots.destination_spec
#print axioms slhdsa.X86.Wots.key_prf_fips
#print axioms slhdsa.X86.Wots.stage_spec
#print axioms slhdsa.X86.Wots.flatten_spec
#print axioms slhdsa.X86.Wots.copy_rows_spec
#print axioms slhdsa.X86.Wots.endpoint_chain_fips
#print axioms slhdsa.X86.Wots.chain_spec
#print axioms slhdsa.X86.Wots.step_spec
#print axioms slhdsa.X86.Wots.pack_spec
#print axioms slhdsa.X86.Wots.slot_regs_spec
#print axioms slhdsa.X86.Wots.words_spec
#print axioms slhdsa.X86.Wots.first_two
#print axioms slhdsa.X86.Wots.recovery_words
LEAN
)
for name in endpoint_chain_fips chain_spec step_spec pack_spec slot_regs_spec words_spec first_two recovery_words stage_spec flatten_spec copy_rows_spec destination_spec key_prf_fips batch_body_eq batch_fips entry_spec endpoints_fips placed_lane batch_frame write_batch_spec store_batch_eq histogram_spec offsets_spec order_spec order_partition bypass_spec preparation_spec recover_eq refill_spec load_lanes_spec signature_words refill_load_spec retire_spec finish_spec pack_high_spec recovery_f_spec compress_round_spec cycle_body_eq refill_owns finish_owned recovery_descent recovery_terminates run_recovery_entry recover_total loaded_chain advance_chain change_chain_word load_chains cycle_chains account_retirement loop_endpoints recover_fips; do
  grep -Fx "'slhdsa.X86.Wots.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/wots-axioms"
done
}

job_Wotsx86() {
extract Wotsx86 WotsX86Rust wotsx86 --start-from 'crate::sha256::x86::wots_endpoints' \
  --start-from 'crate::sha256::x86::recover' --opaque 'crate::sha256::x86::avx512::wots_endpoints' \
  --opaque 'crate::sha256::x86::avx512::recover' --opaque 'crate::sha256::x86::has_avx512::get'
cat > "$scratch/expected" <<'NAMES'
sha256.x86.avx512.recover
sha256.x86.avx512.wots_endpoints
sha256.x86.has_avx512.get
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Wotsx86.Proof && lake env lean --stdin > "$scratch/wots-wrapper-axioms" <<'LEAN'
import Wotsx86.Proof
#print axioms slhdsa.X86.Wots.Checked.endpoints_fips
#print axioms slhdsa.X86.Wots.Checked.recover_fips
#print axioms slhdsa.X86.Wots.Checked.no_cpu
LEAN
)
for name in endpoints_fips recover_fips no_cpu; do
  grep -Fx "'slhdsa.X86.Wots.Checked.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/wots-wrapper-axioms"
done
}

job_Streamround() {
extract Streamround StreamRoundRust streamround --start-from 'crate::sha256::stream::round' \
  --start-from 'crate::sha512::stream::round'
(cd lean-hw && lake build Streamround.Read && lake env lean --stdin > "$scratch/stream-round-axioms" <<'LEAN'
import Streamround.Read
#print axioms slhdsa.X86.Stream.read32
#print axioms slhdsa.X86.Stream.read64
#print axioms slhdsa.X86.Stream.load256
#print axioms slhdsa.X86.Stream.load512
#print axioms slhdsa.X86.Stream.expansion256
#print axioms slhdsa.X86.Stream.expansion512
#print axioms slhdsa.X86.Stream.round256_spec
#print axioms slhdsa.X86.Stream.round512_spec
LEAN
)
for name in round256_spec round512_spec read32 read64 load256 load512 expansion256 expansion512; do
  grep -Fx "'slhdsa.X86.Stream.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/stream-round-axioms"
done
}

job_Armstream() {
platform_arch=aarch64-unknown-linux-gnu
extract Armstream ArmStreamRust armstream --start-from 'crate::sha256::sha256_from' \
  --start-from 'crate::sha512::sha512_from' --start-from 'crate::sha512::compress' \
  --opaque 'sha2::sha256::compress256' --opaque 'sha2::sha512::compress512'
unset platform_arch
cat > "$scratch/expected" <<'NAMES'
core.slice.Slice.as_chunks
core.slice.raw.from_ref
sha2.sha256.compress256
sha2.sha512.compress512
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Armstream.Proof && lake env lean --stdin > "$scratch/arm-stream-axioms" <<'LEAN'
import Armstream.Proof
#print axioms slhdsa.PlatformStream.arm256_from
#print axioms slhdsa.PlatformStream.arm512_from
#print axioms slhdsa.PlatformStream.arm512_block
LEAN
)
for name in arm256_from arm512_from arm512_block; do
  grep -Fx "'slhdsa.PlatformStream.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/arm-stream-axioms"
done

mv "$scratch/Armstream" "$scratch/Armstream-linux"
platform_arch=aarch64-apple-darwin
extract Armstream ArmStreamRust armstream --start-from 'crate::sha256::sha256_from' \
  --start-from 'crate::sha512::sha512_from' --opaque 'sha2::sha256::compress256' \
  --opaque 'sha2::sha512::compress512'
unset platform_arch
sed '/^core.slice.raw.from_ref$/d' "$scratch/expected" > "$scratch/expected-apple-stream"
cmp "$scratch/actual" "$scratch/expected-apple-stream"
}

job_Streamstep() {
extract Streamstep StreamStepRust streamstep --start-from 'crate::sha256::stream::read_word' \
  --start-from 'crate::sha512::stream::read_word' --start-from 'crate::sha256::stream::scalar_step' \
  --start-from 'crate::sha512::stream::scalar_step' --opaque 'crate::sha256::stream::round' \
  --opaque 'crate::sha512::stream::round'
cat > "$scratch/expected" <<'NAMES'
sha256.stream.round
sha512.stream.round
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Streamstep.Transition && lake env lean --stdin > "$scratch/stream-word-axioms" <<'LEAN'
import Streamstep.Transition
#print axioms slhdsa.X86.Stream.read_word256
#print axioms slhdsa.X86.Stream.read_word512
#print axioms slhdsa.X86.Stream.step256
#print axioms slhdsa.X86.Stream.step512
LEAN
)
for name in read_word256 read_word512 step256 step512; do
  grep -Fx "'slhdsa.X86.Stream.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/stream-word-axioms"
done
}

job_Streamscalar() {
extract Streamscalar StreamScalarRust streamscalar --start-from 'crate::sha256::stream::scalar' \
  --start-from 'crate::sha512::stream::scalar' --opaque 'crate::sha256::stream::read_word' \
  --opaque 'crate::sha512::stream::read_word' --opaque 'crate::sha256::stream::scalar_step' \
  --opaque 'crate::sha512::stream::scalar_step'
cat > "$scratch/expected" <<'NAMES'
sha256.stream.read_word
sha256.stream.scalar_step
sha512.stream.read_word
sha512.stream.scalar_step
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Streamscalar.Top && lake env lean --stdin > "$scratch/stream-scalar-axioms" <<'LEAN'
import Streamscalar.Top
#print axioms slhdsa.X86.Stream.scalar256
#print axioms slhdsa.X86.Stream.scalar512
LEAN
)
for name in scalar256 scalar512; do
  grep -Fx "'slhdsa.X86.Stream.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/stream-scalar-axioms"
done
}

job_X86remainder() {
extract X86remainder X86RemainderRust x86remainder --start-from 'crate::sha256::compress' \
  --start-from 'crate::sha512::compress' --opaque 'crate::sha256::stream::scalar' \
  --opaque 'crate::sha512::stream::scalar' --opaque 'crate::sha256::stream::has_bmi2::get' \
  --opaque 'crate::sha512::stream::has_bmi2::get' --opaque 'crate::sha256::stream::dedicated::get' \
  --opaque 'crate::sha512::stream::dedicated::get' --opaque 'crate::sha256::stream::hardware_backend::get' \
  --opaque 'crate::sha512::stream::hardware_backend::get' --opaque 'sha2::sha256::compress256' \
  --opaque 'sha2::sha512::compress512'
cat > "$scratch/expected" <<'NAMES'
core.slice.raw.from_ref
sha2.sha256.compress256
sha2.sha512.compress512
sha256.stream.hardware_backend.get
sha256.stream.has_bmi2.get
sha256.stream.scalar
sha512.stream.dedicated.get
sha512.stream.hardware_backend.get
sha512.stream.has_bmi2.get
sha512.stream.scalar
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build X86remainder.Proof && lake env lean --stdin > "$scratch/x86-rem-axioms" <<'LEAN'
import X86remainder.Proof
#print axioms slhdsa.X86.Stream.remainder256
#print axioms slhdsa.X86.Stream.remainder512
#print axioms slhdsa.X86.Stream.single256
#print axioms slhdsa.X86.Stream.single512
LEAN
)
for name in remainder256 remainder512 single256 single512; do
  grep -Fx "'slhdsa.X86.Stream.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/x86-rem-axioms"
done
}

job_Chainportable() {
# The x86 chain kernels fall back to the portable loop, which calls the x86
# `sha256::compress` just checked. Its text is shared with every other target,
# so it is translated for x86 here and its one call bound to that function.
extract Chainportable ChainPortableRust chainportable --start-from 'crate::hash::chain_blocks_portable' \
  --opaque 'crate::sha256::compress'
echo sha256.compress > "$scratch/expected"
cmp "$scratch/actual" "$scratch/expected"
grep -Fx 'abbrev sha256.compress := X86RemainderRust.sha256.compress' lean-hw/Chainportable/FunsExternal.lean
for package in Chainni Chainavx2 Chainx86; do
  grep -Fx 'abbrev hash.chain_blocks_portable := ChainPortableRust.hash.chain_blocks_portable' "lean-hw/$package/FunsExternal.lean"
done
(cd lean-hw && lake build Chainportable.Proof && lake env lean --stdin > "$scratch/chain-portable-axioms" <<'LEAN'
import Chainportable.Proof
#print axioms ChainPortableRust.chain_blocks_portable_spec
LEAN
)
grep -Fx "'ChainPortableRust.chain_blocks_portable_spec' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/chain-portable-axioms"
}

job_Streamvector() {
(cd lean-hw && lake build Streamvector.Controls Streamvector.Groups Streamscalar.Ordered && lake env lean --stdin > "$scratch/stream-gather-axioms" <<'LEAN'
import Streamvector.Controls
import Streamvector.Groups
import Streamscalar.Ordered
#print axioms slhdsa.X86.Stream.offsets256
#print axioms slhdsa.X86.Stream.offsets512
#print axioms slhdsa.X86.Stream.swap256
#print axioms slhdsa.X86.Stream.swap512
#print axioms slhdsa.X86.Stream.gathered256
#print axioms slhdsa.X86.Stream.gathered512
#print axioms slhdsa.X86.Stream.ordered_round256
#print axioms slhdsa.X86.Stream.ordered_round512
#print axioms slhdsa.X86.Stream.write_ordered256
#print axioms slhdsa.X86.Stream.write_ordered512
#print axioms slhdsa.X86.Stream.prefix_groups256
#print axioms slhdsa.X86.Stream.prefix_groups512
LEAN
)
for name in offsets256 offsets512 swap256 swap512 gathered256 gathered512 ordered_round256 ordered_round512 write_ordered256 write_ordered512 prefix_groups256 prefix_groups512; do
  grep -Fx "'slhdsa.X86.Stream.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/stream-gather-axioms"
done
}

job_X86stream() {
# These separately extracted Rust guards have different feature masks.
grep -Fx 'cpufeatures::new!(available, "avx512f", "avx512bw", "avx512vl", "avx2", "bmi2");' rust/src/sha256/stream.rs
grep -Fx 'cpufeatures::new!(dedicated, "sha");' rust/src/sha256/stream.rs
grep -Fx 'cpufeatures::new!(available, "avx512f", "avx512bw", "bmi2");' rust/src/sha512/stream.rs
extract X86stream X86StreamRust x86stream --start-from 'crate::sha256::sha256_from' \
  --start-from 'crate::sha512::sha512_from' --opaque 'crate::sha256::stream::remainder' \
  --opaque 'crate::sha512::stream::remainder' --opaque 'crate::sha256::stream::prescheduled' \
  --opaque 'crate::sha512::stream::prescheduled' --opaque 'crate::sha256::stream::available::get' \
  --opaque 'crate::sha512::stream::available::get' --opaque 'crate::sha256::stream::dedicated::get'
cat > "$scratch/expected" <<'NAMES'
core.slice.Slice.as_chunks
sha256.stream.available.get
sha256.stream.dedicated.get
sha256.stream.prescheduled
sha256.stream.remainder
sha512.stream.available.get
sha512.stream.prescheduled
sha512.stream.remainder
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build X86stream.Top && lake env lean --stdin > "$scratch/x86-stream-top-axioms" <<'LEAN'
import X86stream.Top
#print axioms slhdsa.X86.Stream.stream256
#print axioms slhdsa.X86.Stream.stream512
#print axioms slhdsa.X86.Stream.continued256
#print axioms slhdsa.X86.Stream.continued512
#print axioms slhdsa.X86.Stream.short256
#print axioms slhdsa.X86.Stream.short512
#print axioms slhdsa.X86.Stream.fallback256
#print axioms slhdsa.X86.Stream.fallback512
LEAN
)
for name in stream256 stream512 continued256 continued512 short256 short512 fallback256 fallback512; do
  grep -Fx "'slhdsa.X86.Stream.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/x86-stream-top-axioms"
done
}

job_Wotswide() {
extract Wotswide WotsWideRust wotswide --start-from 'crate::wots::wide::recover' \
  --opaque 'crate::sha256::x86::recover' --opaque 'crate::sha256::compress' --opaque 'crate::sha512::compress'
cat > "$scratch/expected" <<'NAMES'
sha256.compress
sha256.x86.recover
sha512.compress
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Wotswide.Recovery && lake env lean --stdin > "$scratch/wide-axioms" <<'LEAN'
import Wotswide.Recovery
#print axioms slhdsa.X86.Wots.Wide.thash_eq
#print axioms slhdsa.X86.Wots.Wide.recover_fips
LEAN
)
for name in thash_eq recover_fips; do
  grep -Fx "'slhdsa.X86.Wots.Wide.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/wide-axioms"
done
}

job_Wotsapi() {
extract Wotsapi WotsApiRust wotsapi --start-from 'crate::wots::wots_pk_from_sig' \
  --opaque 'crate::wots::wide::recover' --opaque 'crate::sha256::x86::avx512_available' \
  --opaque 'crate::sha256::x86::chain_blocks' --opaque 'crate::hash::thash_values'
cat > "$scratch/expected" <<'NAMES'
hash.thash_values
sha256.x86.avx512_available
sha256.x86.chain_blocks
wots.wide.recover
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Wotsapi.Fallback && lake env lean --stdin > "$scratch/wotsapi-axioms" <<'LEAN'
import Wotsapi.Fallback
#print axioms slhdsa.X86.Wots.Api.recover_fips
LEAN
)
grep -Fx "'slhdsa.X86.Wots.Api.recover_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/wotsapi-axioms"
}

job_S512driver() {
extract S512schedule S512scheduleRust s512schedule --start-from 'crate::sha512::stream::schedule_table'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_add_epi64
core.core_arch.x86.avx512f._mm512_ror_epi64
core.core_arch.x86.avx512f._mm512_set1_epi64
core.core_arch.x86.avx512f._mm512_srli_epi64
core.core_arch.x86.avx512f._mm512_ternarylogic_epi64
core.intrinsics.transmute
NAMES
cmp "$scratch/actual" "$scratch/expected"
extract S512driver S512driverRust s512driver --start-from 'crate::sha512::stream::prescheduled' --opaque 'crate::sha512::stream::round' --opaque 'crate::sha512::stream::schedule_table'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m128i
core.core_arch.x86.__m256i
core.core_arch.x86.__m512i
core.core_arch.x86.avx._mm256_set_epi32
core.core_arch.x86.avx512bw._mm512_shuffle_epi8
core.core_arch.x86.avx512f._mm512_broadcast_i32x4
core.core_arch.x86.avx512f._mm512_i32gather_epi64
core.core_arch.x86.sse2._mm_set_epi32
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
sha512.stream.round
sha512.stream.schedule_table
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build S512driver.Top && lake env lean --stdin > "$scratch/vector-axioms" <<'LEAN'
import S512driver.Top
#print axioms slhdsa.X86.Stream.Eight512.schedule
#print axioms slhdsa.X86.Stream.Eight512.prescheduled512
LEAN
)
for name in schedule prescheduled512; do
  grep -Fx "'slhdsa.X86.Stream.Eight512.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/vector-axioms"
done
}

job_Xmsskeys() {
extract Xmsskeys XmssKeysRust xmsskeys --start-from 'crate::xmss::wide::keys' \
  --opaque 'crate::xmss::wide::prepare_message' --opaque 'crate::sha256::x86::wots_endpoints' \
  --opaque 'crate::sha256::x86::key_digests' --opaque 'crate::sha512::x86::key_digests'
cat > "$scratch/expected" <<'NAMES'
core.slice.Slice.chunks_mut
core.slice.iter.ChunksMut
core.slice.iter.ChunksMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
sha256.x86.key_digests
sha256.x86.wots_endpoints
sha512.x86.key_digests
xmss.wide.prepare_message
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Xmsskeys.Top && lake env lean --stdin > "$scratch/xmsskeys-axioms" <<'LEAN'
import Xmsskeys.Top
#print axioms slhdsa.X86.Wots.keyBatch_fips
#print axioms slhdsa.X86.Wots.endpoint_payload
#print axioms slhdsa.X86.XmssKeys.keys_fips
#print axioms slhdsa.X86.XmssKeys.tree_leaves
LEAN
)
for name in Wots.keyBatch_fips Wots.endpoint_payload XmssKeys.keys_fips XmssKeys.tree_leaves; do
  grep -Fx "'slhdsa.X86.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/xmsskeys-axioms"
done
}

job_Treehash() {
extract Treehash TreeHashRust treehash --start-from 'crate::xmss::hash2' \
  --opaque 'crate::sha256::compress' --opaque 'crate::sha512::compress'
cat > "$scratch/expected" <<'NAMES'
sha256.compress
sha512.compress
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Treehash.Proof && lake env lean --stdin > "$scratch/treehash-axioms" <<'LEAN'
import Treehash.Proof
#print axioms slhdsa.X86.TreeHash.hash2_fips
LEAN
)
grep -Fx "'slhdsa.X86.TreeHash.hash2_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/treehash-axioms"
}

job_Xmssroot() {
extract Xmssroot XmssRootRust xmssroot --start-from 'crate::xmss::wide::batch_root' \
  --opaque 'crate::xmss::wide::keys' --opaque 'crate::xmss::hash2'
cat > "$scratch/expected" <<'NAMES'
xmss.hash2
xmss.wide.keys
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Xmssroot.Top && lake env lean --stdin > "$scratch/xmssroot-axioms" <<'LEAN'
import Xmssroot.Top
#print axioms slhdsa.X86.XmssRoot.batch_root_fips
LEAN
)
grep -Fx "'slhdsa.X86.XmssRoot.batch_root_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/xmssroot-axioms"
}

job_S8table() {
platform_arch=x86_64-unknown-linux-gnu
extract S8word S8wordRust s8word --start-from 'crate::sha256::stream::expand'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m256i
core.core_arch.x86.avx._mm256_set1_epi32
core.core_arch.x86.avx2._mm256_add_epi32
core.core_arch.x86.avx2._mm256_srli_epi32
core.core_arch.x86.avx512f._mm256_ror_epi32
core.core_arch.x86.avx512f._mm256_ternarylogic_epi32
core.intrinsics.transmute
NAMES
cmp "$scratch/actual" "$scratch/expected"
extract S8table S8tableRust s8table --start-from 'crate::sha256::stream::schedule' --opaque 'crate::sha256::stream::expand'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m128i
core.core_arch.x86.__m256i
core.core_arch.x86.avx._mm256_set_epi32
core.core_arch.x86.avx2._mm256_broadcastsi128_si256
core.core_arch.x86.avx2._mm256_i32gather_epi32
core.core_arch.x86.avx2._mm256_shuffle_epi8
core.core_arch.x86.sse2._mm_set_epi32
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
sha256.stream.expand
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build S8table.Top && lake env lean --stdin > "$scratch/stream8-table-axioms" <<'LEAN'
import S8table.Top
#print axioms slhdsa.X86.Stream.Eight.table_fips
LEAN
)
grep -Fx "'slhdsa.X86.Stream.Eight.table_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/stream8-table-axioms"
}

job_S8driver() {
platform_arch=x86_64-unknown-linux-gnu
extract S8driver S8driverRust s8driver --start-from 'crate::sha256::stream::prescheduled' \
  --opaque 'crate::sha256::stream::round' --opaque 'crate::sha256::stream::schedule'
cat > "$scratch/expected" <<'NAMES'
sha256.stream.round
sha256.stream.schedule
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build S8driver.Top && lake env lean --stdin > "$scratch/stream8-driver-axioms" <<'LEAN'
import S8driver.Top
#print axioms slhdsa.X86.Stream.Eight.prescheduled256
LEAN
)
grep -Fx "'slhdsa.X86.Stream.Eight.prescheduled256' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/stream8-driver-axioms"
}

job_Shakeabs() {
platform_arch=i686-unknown-linux-gnu
extract Keccakscalar KeccakScalarRust keccakscalar --start-from 'crate::shake256::permute'
extract Shakeabs ShakeAbsRust shakeabs --start-from 'crate::shake256::shake256' --opaque 'crate::shake256::permute'
echo 'shake256.permute' > "$scratch/expected"
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Shakeabs.Top && lake env lean --stdin > "$scratch/shakeabs-axioms" <<'LEAN'
import Shakeabs.Top
#print axioms slhdsa.PlatformShake.shake256_fips
LEAN
)
grep -Fx "'slhdsa.PlatformShake.shake256_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/shakeabs-axioms"
}

job_ArmApi() {
python3 "$root/scripts/check-arm-api-proof.py"
}

job_PlatformEncoding() {
python3 "$root/scripts/check-platform-encoding.py"
}

job_PortableShake() {
python3 "$root/scripts/check-portable-shake.py"
}

job_KeccakAssembly() {
sh "$root/scripts/check-keccak-assembly.sh"
}

job_Kavx() {
platform_arch=x86_64-unknown-linux-gnu
extract Kavx KavxRust kavx --start-from 'crate::shake256::parallel::avx512::round'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_rol_epi64
core.core_arch.x86.avx512f._mm512_set1_epi64
core.core_arch.x86.avx512f._mm512_ternarylogic_epi64
core.core_arch.x86.avx512f._mm512_xor_si512
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Ksha3() {
platform_arch=aarch64-apple-darwin
extract Ksha3 Ksha3Rust ksha3 --start-from 'crate::shake256::parallel::sha3::round'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.aarch64.neon.generated.vbcaxq_u64
core.core_arch.aarch64.neon.generated.veor3q_u64
core.core_arch.aarch64.neon.generated.vrax1q_u64
core.core_arch.aarch64.neon.generated.vxarq_u64
core.core_arch.arm_shared.neon.generated.vdupq_n_u64
core.core_arch.arm_shared.neon.generated.veorq_u64
core.core_arch.arm_shared.neon.uint64x2_t
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kneon() {
platform_arch=aarch64-apple-darwin
extract Kneon KneonRust kneon --start-from 'crate::shake256::parallel::neon::round'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.aarch64.neon.generated.vsriq_n_u64
core.core_arch.arm_shared.neon.generated.vbicq_u64
core.core_arch.arm_shared.neon.generated.vdupq_n_u64
core.core_arch.arm_shared.neon.generated.veorq_u64
core.core_arch.arm_shared.neon.generated.vshlq_n_u64
core.core_arch.arm_shared.neon.uint64x2_t
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kgridbulk() {
platform_arch=x86_64-unknown-linux-gnu
# Aeneas does not yet propagate writes through raw pointers. Bind the complete
# store helper to the masked 5-word state update in Kgridbulk.FunsExternal.
sed -n '/^unsafe fn write_row(/,/^}/p' rust/src/shake256/stream_x86.rs > "$scratch/write-row.rs"
cat > "$scratch/expected-write-row.rs" <<'RUST'
unsafe fn write_row(state: &mut [u64; 25], y: usize, row: V) {
    unsafe { _mm512_mask_storeu_epi64(state.as_mut_ptr().add(5 * y).cast(), 31, row) }
}
RUST
cmp "$scratch/write-row.rs" "$scratch/expected-write-row.rs"
extract Kgridbulk KgridbulkRust kgridbulk --start-from 'crate::shake256::stream_x86::blocks' \
  --opaque 'crate::shake256::stream_x86::even' --opaque 'crate::shake256::stream_x86::odd' \
  --opaque 'crate::shake256::stream_x86::write_row' --opaque 'crate::sha256::x86::avx512_available'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_maskz_loadu_epi64
core.core_arch.x86.avx512f._mm512_xor_si512
core.ptr.const_ptr.RawPtrConstT.add
core.ptr.const_ptr.RawPtrConstT.cast
core.slice.Slice.as_ptr
sha256.x86.avx512_available
shake256.stream_x86.even
shake256.stream_x86.odd
shake256.stream_x86.write_row
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Kgridbulk.Restore && lake env lean --stdin > "$scratch/grid-restore" <<'LEAN'
import Kgridbulk.Restore
#print axioms slhdsa.Kgridbulk.restore
LEAN
)
grep -Fx "'slhdsa.Kgridbulk.restore' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/grid-restore"
}

job_Kxouter() {
platform_arch=x86_64-unknown-linux-gnu
extract Kxouter KxouterRust kxouter --start-from 'crate::shake256::shake256' \
  --opaque 'crate::shake256::round' --opaque 'crate::shake256::stream_x86::blocks' \
  --opaque 'crate::sha256::x86::avx512_available'
cat > "$scratch/expected" <<'NAMES'
sha256.x86.avx512_available
shake256.round
shake256.stream_x86.blocks
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Kxouter.Top && lake env lean --stdin > "$scratch/x86-sponge-axioms" <<'LEAN'
import Kxouter.Top
#print axioms slhdsa.Kdiag.even_fips
#print axioms slhdsa.Kdiag.odd_fips
#print axioms slhdsa.Kgridbulk.blocks_fips
#print axioms slhdsa.PlatformShake.X86.absorb
#print axioms slhdsa.PlatformShake.X86.shake256_fips
LEAN
)
for name in Kdiag.even_fips Kdiag.odd_fips Kgridbulk.blocks_fips PlatformShake.X86.absorb PlatformShake.X86.shake256_fips; do
  grep -Fx "'slhdsa.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/x86-sponge-axioms"
done
}

job_Kdiag() {
platform_arch=x86_64-unknown-linux-gnu
extract Kdiag KdiagRust kdiag --start-from 'crate::shake256::stream_x86::even' --start-from 'crate::shake256::stream_x86::odd'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.x86.__m512i
core.core_arch.x86.avx512f._mm512_mask_blend_epi64
core.core_arch.x86.avx512f._mm512_mask_xor_epi64
core.core_arch.x86.avx512f._mm512_permutexvar_epi64
core.core_arch.x86.avx512f._mm512_rol_epi64
core.core_arch.x86.avx512f._mm512_rolv_epi64
core.core_arch.x86.avx512f._mm512_set1_epi64
core.core_arch.x86.avx512f._mm512_ternarylogic_epi64
core.core_arch.x86.avx512f._mm512_xor_si512
core.intrinsics.transmute
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Kdiag.Theta && lake env lean --stdin > "$scratch/row-axioms" <<'LEAN'
import Kdiag.Theta
#print axioms slhdsa.Kdiag.delta_spec
#print axioms slhdsa.Kdiag.move_spec
#print axioms slhdsa.Kdiag.rotate_spec
LEAN
)
for name in move_spec rotate_spec delta_spec; do
  grep -Fx "'slhdsa.Kdiag.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/row-axioms"
done
}

job_Kavxperm() {
platform_arch=x86_64-unknown-linux-gnu
extract Kavxperm KavxpermRust kavxperm --start-from 'crate::shake256::parallel::avx512::permute' --opaque 'crate::shake256::parallel::avx512::round'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.x86.__m512i
core.intrinsics.transmute
shake256.parallel.avx512.round
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kappleperm() {
platform_arch=aarch64-apple-darwin
extract Kappleperm KapplepermRust kappleperm --start-from 'crate::shake256::parallel::sha3::permute'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.aarch64.neon.generated.vbcaxq_u64
core.core_arch.aarch64.neon.generated.veor3q_u64
core.core_arch.aarch64.neon.generated.vrax1q_u64
core.core_arch.aarch64.neon.generated.vxarq_u64
core.core_arch.arm_shared.neon.generated.vdupq_n_u64
core.core_arch.arm_shared.neon.generated.veorq_u64
core.core_arch.arm_shared.neon.uint64x2_t
core.intrinsics.transmute
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kappleone() {
platform_arch=aarch64-apple-darwin
extract Kappleone KappleoneRust kappleone --start-from 'crate::shake256::parallel::single' --opaque 'crate::shake256::parallel::sha3::round'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.arm_shared.neon.generated.vdupq_n_u64
core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
core.core_arch.arm_shared.neon.uint64x2_t
shake256.parallel.sha3.round
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kapplebulk() {
platform_arch=aarch64-apple-darwin
extract Kapplebulk KapplebulkRust kapplebulk --start-from 'crate::shake256::parallel::blocks' --opaque 'crate::shake256::parallel::sha3::round'
cat > "$scratch/expected" <<'NAMES'
core.array.Array.map
core.core_arch.arm_shared.neon.generated.vdupq_n_u64
core.core_arch.arm_shared.neon.generated.veorq_u64
core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
core.core_arch.arm_shared.neon.uint64x2_t
shake256.parallel.sha3.round
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kappleouter() {
platform_arch=aarch64-apple-darwin
extract Kappleouter KappleouterRust kappleouter --start-from 'crate::shake256::shake256' --opaque 'crate::shake256::parallel::blocks' --opaque 'crate::shake256::parallel::single'
cat > "$scratch/expected" <<'NAMES'
shake256.parallel.blocks
shake256.parallel.single
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kneonperm() {
platform_arch=aarch64-apple-darwin
extract Kneonperm KneonpermRust kneonperm --start-from 'crate::shake256::parallel::neon::permute' --opaque 'crate::shake256::parallel::neon::round'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.arm_shared.neon.uint64x2_t
core.intrinsics.transmute
shake256.parallel.neon.round
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kxdispatch() {
platform_arch=x86_64-unknown-linux-gnu
extract Kxdispatch KxdispatchRust kxdispatch --start-from 'crate::shake256::parallel::permute' --opaque 'crate::shake256::parallel::avx512::permute' --opaque 'crate::sha256::x86::avx512_available'
cat > "$scratch/expected" <<'NAMES'
sha256.x86.avx512_available
shake256.parallel.avx512.permute
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_Kadisp() {
platform_arch=aarch64-apple-darwin
extract Kadisp KadispRust kadisp --start-from 'crate::shake256::parallel::permute' --opaque 'crate::shake256::parallel::sha3::permute' --opaque 'crate::shake256::parallel::neon::permute'
cat > "$scratch/expected" <<'NAMES'
shake256.parallel.neon.permute
shake256.parallel.sha3.permute
NAMES
cmp "$scratch/actual" "$scratch/expected"
}

job_ParallelKeccak() {
(cd lean-hw && lake build Kxdispatch.Proof Kadisp.Proof Kneonperm.Proof Kappleone.Proof Kappleouter.Top && lake env lean --stdin > "$scratch/parallel-keccak-axioms" <<'LEAN'
import Kxdispatch.Proof
import Kadisp.Proof
import Kneonperm.Proof
import Kappleone.Proof
import Kappleouter.Top
#print axioms slhdsa.PlatformShake.Apple.shake256_fips
#print axioms slhdsa.Kapplebulk.blocks_fips
#print axioms slhdsa.Kappleone.single_fips
#print axioms slhdsa.Kxdispatch.permutation_correct
#print axioms slhdsa.Kadisp.permutation_correct
#print axioms slhdsa.Kneonperm.permute_fips
LEAN
)
for name in Kxdispatch.permutation_correct Kadisp.permutation_correct Kneonperm.permute_fips Kappleone.single_fips PlatformShake.Apple.shake256_fips Kapplebulk.blocks_fips; do
  grep -Fx "'slhdsa.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/parallel-keccak-axioms"
done
}

job_Koriented() {
platform_arch=aarch64-unknown-linux-gnu
extract Koriented KorientedRust koriented --start-from 'crate::shake256::oriented::permute'
(cd lean-hw && lake build Koriented.Permutation && lake env lean --stdin > "$scratch/oriented-axioms" <<'LEAN'
import Koriented.Permutation
#print axioms slhdsa.Oriented.permute_fips
LEAN
)
grep -Fx "'slhdsa.Oriented.permute_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/oriented-axioms"
}

job_Kbulk() {
platform_arch=aarch64-unknown-linux-gnu
extract Kbulk KbulkRust kbulk --start-from 'crate::shake256::oriented::blocks' --opaque 'crate::shake256::oriented::round'
echo 'shake256.oriented.round' > "$scratch/expected"
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Kbulk.Top && lake env lean --stdin > "$scratch/kbulk-axioms" <<'LEAN'
import Kbulk.Top
#print axioms slhdsa.Oriented.Bulk.blocks_fips
LEAN
)
grep -Fx "'slhdsa.Oriented.Bulk.blocks_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/kbulk-axioms"
}

job_Kmixed() {
platform_arch=aarch64-unknown-linux-gnu
extract Kmixed KmixedRust kmixed --start-from 'crate::shake256::parallel::mixed::round'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.aarch64.neon.generated.vsriq_n_u64
core.core_arch.arm_shared.neon.generated.vbicq_u64
core.core_arch.arm_shared.neon.generated.vdupq_n_u64
core.core_arch.arm_shared.neon.generated.veorq_u64
core.core_arch.arm_shared.neon.generated.vshlq_n_u64
core.core_arch.arm_shared.neon.uint64x2_t
NAMES
cmp "$scratch/actual" "$scratch/expected"
extract Kmixedperm KmixedpermRust kmixedperm --start-from 'crate::shake256::parallel::mixed::permute' \
  --opaque 'crate::shake256::parallel::mixed::round'
cat > "$scratch/expected" <<'NAMES'
core.core_arch.arm_shared.neon.generated.vcombine_u64
core.core_arch.arm_shared.neon.generated.vcreate_u64
core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
core.core_arch.arm_shared.neon.uint64x1_t
core.core_arch.arm_shared.neon.uint64x2_t
shake256.parallel.mixed.round
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Kmixed.Top Kmixedperm.Bridge && lake env lean --stdin > "$scratch/mixed-axioms" <<'LEAN'
import Kmixed.Top
import Kmixedperm.Bridge
open Aeneas Aeneas.Std Result slhdsa
def mixed_permutation (s : Array (Array U64 3#usize) 25#usize) :=
  Kmixedperm.permute_of_native Kmixed.round_fips s
#print axioms mixed_permutation
#print axioms slhdsa.Kmixed.round_fips
LEAN
)
for name in mixed_permutation slhdsa.Kmixed.round_fips; do
  grep -Fx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/mixed-axioms"
done
}

job_Kspongel() {
platform_arch=aarch64-unknown-linux-gnu
extract Kspongel KspongeLRust kspongel --start-from 'crate::shake256::shake256' \
  --opaque 'crate::shake256::oriented::blocks' --opaque 'crate::shake256::oriented::permute'
cat > "$scratch/expected" <<'NAMES'
shake256.oriented.blocks
shake256.oriented.permute
NAMES
cmp "$scratch/actual" "$scratch/expected"
(cd lean-hw && lake build Kspongel.Top && lake env lean --stdin > "$scratch/linux-shake-axioms" <<'LEAN'
import Kspongel.Top
#print axioms slhdsa.PlatformShake.Linux.shake256_fips
LEAN
)
grep -Fx "'slhdsa.PlatformShake.Linux.shake256_fips' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/linux-shake-axioms"
}

job_PeerEquality() {
(cd lean-hw && lake build PeerEquality.Primitives && lake env lean --stdin > "$scratch/peer-equality-axioms" <<'LEAN'
import PeerEquality.Primitives
#print axioms slhdsa.PeerEquality.sha256_scalar_rustcrypto
#print axioms slhdsa.PeerEquality.sha512_scalar_rustcrypto
#print axioms slhdsa.PeerEquality.shake256_apple_linux
LEAN
)
for name in sha256_scalar_rustcrypto sha512_scalar_rustcrypto shake256_apple_linux; do
  grep -Fx "'slhdsa.PeerEquality.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/peer-equality-axioms"
done
}

# The jobs, slowest first so that they start first. On one processor Aeneas takes
# seven and a half minutes on S512driver, four and a half on S8driver and under
# two on Wots; every other job ends within about a minute.
sha2="S512driver S8driver Wots Chainwide Chainavx2 Paired Streamscalar S8table
      Chainni Platform Shani Parent512 Gather512 Keypadding Store256 Digest256
      Parentblock Parentdriver Leaf256 Parent256 Chainvectors Chainwrite
      Chainx86 Wotsx86 Streamround Armstream Streamstep X86remainder
      Chainportable Streamvector X86stream Wotswide Wotsapi Xmsskeys Treehash
      Xmssroot"
# Keccak, the SHAKE parameter sets and the wider interfaces.
others="Shakeabs ArmApi PlatformEncoding PortableShake KeccakAssembly Kavx
        Ksha3 Kneon Kgridbulk Kxouter Kdiag Kavxperm Kappleperm Kappleone
        Kapplebulk Kappleouter Kneonperm Kxdispatch Kadisp ParallelKeccak
        Koriented Kbulk Kmixed Kspongel PeerEquality"
# What the four of those that are scripts of their own (ArmApi, PlatformEncoding,
# PortableShake, KeccakAssembly) build in lean-hw/.
nested="Armplatform.LinuxMessageDigest Armplatform.Replay Armwide.LinuxSignature
        Keccakasm.Proof PeerEquality.Outputs Shakebatch.PortableSegmented
        Slhdsa.Proofs.Sets"
if [ "${KERNEL_SCOPE:-all}" = sha2 ]; then
  selected=$sha2
  nested=""
else
  selected="$sha2 $others"
fi

# The Lean modules the selected jobs build in lean/ or lean-hw/: read from the
# jobs' own `lake build` lines, and `nested`.
lean_modules() {
  awk -v dir="$1" -v jobs=" $(echo $selected) " '
    /^job_[A-Za-z0-9]+\(\) \{$/ { name = substr($1, 5, length($1) - 6) }
    index(jobs, " " name " ") && index($0, "(cd " dir " && lake build ") == 1 {
      sub(/^\(cd [a-z-]+ && lake build /, ""); if (sub(/ && lake env lean.*/, "")) print }' scripts/check-platform-proof.sh
  [ "$1" != lean-hw ] || [ -z "$nested" ] || echo $nested
}
# Lake does not stop two builds from compiling the same module at once, so every
# module is built before the jobs start and they find nothing left to build. A job
# that builds anyway is reported by scripts/parallel.py --frozen.
usage() {
  echo "usage: scripts/check-platform-proof.sh [--list | --modules DIR | --job NAME]" >&2
  exit 2
}
case "${1:-}" in
  "") [ "$#" -eq 0 ] || usage ;;
  --list) [ "$#" -eq 1 ] || usage; printf '%s\n' $selected; exit 0 ;;
  --modules) [ "$#" -eq 2 ] || usage; lean_modules "$2"; exit 0 ;;
  --job) [ "$#" -eq 2 ] || usage; "job_$2"; exit 0 ;;
  *) usage ;;
esac
# Listed here, before changing directory: the list is read from this script.
in_lean=$(lean_modules lean)
in_hw=$(lean_modules lean-hw)
(cd lean && lake build $in_lean)
(cd lean-hw && lake build $in_hw)
frozen="--frozen lean/.lake/build --frozen lean-hw/.lake/build --frozen .tools/aeneas/backends/lean/.lake/build"
logs=${CHECK_LOGS:-$scratch/logs}
for name in $selected; do
  printf '%s\tsh scripts/check-platform-proof.sh --job %s\n' "$name" "$name"
done | python3 scripts/parallel.py $frozen "$logs"
echo "$(cat "$logs"/*.log | grep -c "^'.*' depends on axioms: \[propext, Classical.choice, Quot.sound\]$") theorems on the standard axioms"
[ "${KERNEL_SCOPE:-all}" != sha2 ] || echo "SHA-2 kernels checked."
