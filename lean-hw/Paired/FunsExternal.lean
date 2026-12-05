-- Hand-written: the meaning of the functions this extraction does not translate.
module
public import Paired.Types
public import Slhdsa.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace PairedRust
abbrev sha512.hw.arm.load_be := slhdsa.sha512.hw.arm.load_be
abbrev sha512.hw.arm.load_words := slhdsa.sha512.hw.arm.load_words
abbrev sha512.hw.arm.sha512su1 := slhdsa.sha512.hw.arm.sha512su1
abbrev sha512.hw.arm.sha512su0 := slhdsa.sha512.hw.arm.sha512su0
abbrev sha512.hw.arm.sha512h2 := slhdsa.sha512.hw.arm.sha512h2
abbrev sha512.hw.arm.sha512h := slhdsa.sha512.hw.arm.sha512h
abbrev sha512.hw.arm.ext1 := slhdsa.sha512.hw.arm.ext1
abbrev sha512.hw.arm.add := slhdsa.sha512.hw.arm.add

/-- [core::hint::black_box]: the identity. The compiler treats the result as
unknown when it optimizes; the value is the argument. -/
def core.hint.black_box {T : Type _} (x : T) : Result T := ok x

/-- The eight bytes of a word, most significant first. -/
def sha512.hw.arm.be_word (w : BitVec 64) : List (BitVec 8) :=
  [w.extractLsb' 56 8, w.extractLsb' 48 8, w.extractLsb' 40 8, w.extractLsb' 32 8,
   w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8]

/-- The sixteen bytes `store_be` writes: word 0 then word 1, each big-endian. -/
def sha512.hw.arm.be_bytes (v : Arm.V2) : List Std.U8 :=
  (sha512.hw.arm.be_word v.e0 ++ sha512.hw.arm.be_word v.e1).map (⟨·⟩)

/-- [slhdsa::sha512::hw::arm::store_be]: `vrev64q_u8` then `vst1q_u8` at
`b[at..at + 16]`, after `assert!(b.len() >= 16 && at <= b.len() - 16)`.
Like the wrappers of `Slhdsa/FunsExternal.lean`, it is compiled with the
`neon` and `sha3` features and fails without them. Only the `platform-sha2`
build has this wrapper, so its definition is here and not there. -/
def sha512.hw.arm.store_be (b : Slice Std.U8) (at' : Std.Usize)
  (a : core.core_arch.arm_shared.neon.uint64x2_t) : Result (Slice Std.U8) :=
  if Arm.haveSha512 then
    if 16 ≤ b.length ∧ at'.val ≤ b.length - 16 then
      ok (b.setSlice! at'.val (sha512.hw.arm.be_bytes a))
    else fail .panic
  else fail .undef
end PairedRust
