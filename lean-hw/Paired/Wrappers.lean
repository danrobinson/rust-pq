import Paired.FunsExternal
import Slhdsa.Proofs.Hw.Wrappers
open Aeneas Aeneas.Std Result

/-! # The wrapper only the `platform-sha2` build has

`sha512::hw::arm::store_be` is defined in `Paired/FunsExternal.lean`. As
`Slhdsa/Proofs/Hw/Wrappers.lean` does for the SHA-256 `store_be`, this file
proves that definition, on a processor with the instructions
(`Arm.haveSha512 = true`), to be a plain function on lists behind the bounds
check `wBytesIn`. `ArmTest.lean` runs that plain function and that bounds check
on the cases recorded from a processor. Without the instructions the wrapper
fails. -/

namespace slhdsa

/-- The sixteen bytes of a vector after `REV64`, in memory order. -/
def w64BeBytes (v : Arm.V2) : List (BitVec 8) :=
  PairedRust.sha512.hw.arm.be_word v.e0 ++ PairedRust.sha512.hw.arm.be_word v.e1

/-- `sha512::hw::arm::store_be` without its bounds check. -/
def w64StoreBe (b : List (BitVec 8)) (i : Nat) (v : Arm.V2) : List (BitVec 8) :=
  b.take i ++ w64BeBytes v ++ b.drop (i + 16)

theorem wr512_store_be (hw : Arm.haveSha512 = true) (b : Slice U8) (i : Usize) (v : Arm.V2) :
    (wBytesIn b.length i.val →
      ∃ r, PairedRust.sha512.hw.arm.store_be b i v = ok r ∧
        r.val.map (·.bv) = w64StoreBe (b.val.map (·.bv)) i.val v) ∧
    (¬ wBytesIn b.length i.val → PairedRust.sha512.hw.arm.store_be b i v = fail .panic) := by
  simp only [wBytesIn_iff]
  constructor
  · intro h
    refine ⟨b.setSlice! i.val (PairedRust.sha512.hw.arm.be_bytes v),
      by simp [PairedRust.sha512.hw.arm.store_be, hw, h], ?_⟩
    have hl : b.val.length = b.length := rfl
    have hb : (PairedRust.sha512.hw.arm.be_bytes v).length = 16 := by
      simp [PairedRust.sha512.hw.arm.be_bytes, PairedRust.sha512.hw.arm.be_word]
    have hm : (PairedRust.sha512.hw.arm.be_bytes v).map (·.bv) = w64BeBytes v := by
      simp [PairedRust.sha512.hw.arm.be_bytes, w64BeBytes, PairedRust.sha512.hw.arm.be_word]
    have hi : i.val + 16 ≤ b.val.length := by omega
    have hmin : min 16 (b.val.length - i.val) = 16 := by omega
    rw [Slice.setSlice!_val, w64StoreBe, ← hm]
    simp only [List.setSlice!, hb, hmin, List.map_append, List.map_take, List.map_drop]
    congr 2
  · intro h
    simp [PairedRust.sha512.hw.arm.store_be, hw, h]

theorem wr512_store_be_undef (hw : Arm.haveSha512 = false) (b : Slice U8) (i : Usize) (v : Arm.V2) :
    PairedRust.sha512.hw.arm.store_be b i v = fail .undef := by
  simp [PairedRust.sha512.hw.arm.store_be, hw]

end slhdsa

#print axioms slhdsa.wr512_store_be
#print axioms slhdsa.wr512_store_be_undef
