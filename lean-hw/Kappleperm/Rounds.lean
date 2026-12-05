import Kappleperm.Funs
import Kappleperm.Cells
import Ksha3.Top
import Slhdsa.Proofs.Keccak
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result
open Spec.Keccak
namespace slhdsa.Kappleperm
open Ksha3 (Reg Rows lane)
open KapplepermRust.shake256.parallel
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-! The two round bodies of the eight-way Apple kernel, bound to FIPS 202 from their
Aeneas extraction: `sha3::round_inplace` (two lanes in SHA3 registers) and
`sha3::round_scalar` (one lane in integer registers). Each proof evaluates the
straight-line extraction to explicit output words and compares them with `Cells`. -/

theorem idx {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i = ok a.val[i.val]! := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Array.index_usize, Array.getElem?_Usize_eq, getElem?_pos a.val i.val hi, getElem!_pos a.val i.val hi]

theorem upd {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α) (h : i.val < n.val) :
    a.update i v = ok (a.set i v) := by
  obtain ⟨out,eq,post⟩ := spec_imp_exists (Array.update_spec a i v (by simpa using h))
  simpa [post] using eq

theorem literalAdd (a b : Usize) (h : a.val+b.val ≤ 80) :
    a+b = ok (UScalar.ofNat (a.val+b.val) (by change _ ≤ 4294967295; omega) : Usize) := by
  obtain ⟨v,eq,val⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [eq]; congr 1; exact UScalar.eq_of_val_eq val

theorem setAt {α : Type} [Inhabited α] (a : Array α 25#usize) (k : Usize) (v : α) (i : Nat)
    (h : k.val = i) (hi : i < 25) : (a.set k v).val[i]! = v := by
  rw [Array.set_val_eq,getElem!_pos _ _ (by simp; omega),List.getElem_set,ite_eq_left h]

theorem setOther {α : Type} [Inhabited α] (a : Array α 25#usize) (k : Usize) (v : α) (i : Nat)
    (h : k.val ≠ i) (hi : i < 25) : (a.set k v).val[i]! = a.val[i]! := by
  rw [Array.set_val_eq,getElem!_pos _ _ (by simp; omega),List.getElem_set,
    ite_eq_right h,getElem!_pos _ _ (by simpa using hi)]

theorem rightAsLeft (x : Lane) (r : Nat) (hr : 0 < r ∧ r < 64) :
    x.rotateRight r = x.rotateLeft (64-r) := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  split <;> split <;> (congr 1; omega)

theorem rotzero (x : Lane) : x.rotateLeft 0 = x := by
  simp [BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]

set_option maxHeartbeats 8000000 in
/-- The in-place SHA3-instruction round is one FIPS 202 round on each of its two lanes. -/
theorem round_inplace_fips (a : Rows) (rc : U64) :
    sha3.round_inplace a rc ⦃ out => ∀ j, lane out j = round (lane a j) rc.bv ⦄ := by
  unfold sha3.round_inplace
  simp (config := {maxSteps := 4000000}) (disch := decide) only [bind_ok,
    show 0#usize + 1#usize = ok 1#usize from literalAdd _ _ (by decide), show 0#usize + 2#usize = ok 2#usize from literalAdd _ _ (by decide), show 0#usize + 3#usize = ok 3#usize from literalAdd _ _ (by decide), show 0#usize + 4#usize = ok 4#usize from literalAdd _ _ (by decide),
    show 5#usize + 1#usize = ok 6#usize from literalAdd _ _ (by decide), show 5#usize + 2#usize = ok 7#usize from literalAdd _ _ (by decide), show 5#usize + 3#usize = ok 8#usize from literalAdd _ _ (by decide), show 5#usize + 4#usize = ok 9#usize from literalAdd _ _ (by decide),
    show 10#usize + 1#usize = ok 11#usize from literalAdd _ _ (by decide), show 10#usize + 2#usize = ok 12#usize from literalAdd _ _ (by decide), show 10#usize + 3#usize = ok 13#usize from literalAdd _ _ (by decide), show 10#usize + 4#usize = ok 14#usize from literalAdd _ _ (by decide),
    show 15#usize + 1#usize = ok 16#usize from literalAdd _ _ (by decide), show 15#usize + 2#usize = ok 17#usize from literalAdd _ _ (by decide), show 15#usize + 3#usize = ok 18#usize from literalAdd _ _ (by decide), show 15#usize + 4#usize = ok 19#usize from literalAdd _ _ (by decide),
    show 20#usize + 1#usize = ok 21#usize from literalAdd _ _ (by decide), show 20#usize + 2#usize = ok 22#usize from literalAdd _ _ (by decide), show 20#usize + 3#usize = ok 23#usize from literalAdd _ _ (by decide), show 20#usize + 4#usize = ok 24#usize from literalAdd _ _ (by decide),
    idx,upd,Array.make_val,setAt,setOther,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl,
    show (5#usize).val = 5 from rfl, show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl, show (8#usize).val = 8 from rfl, show (9#usize).val = 9 from rfl,
    show (10#usize).val = 10 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (13#usize).val = 13 from rfl, show (14#usize).val = 14 from rfl,
    show (15#usize).val = 15 from rfl, show (16#usize).val = 16 from rfl, show (17#usize).val = 17 from rfl, show (18#usize).val = 18 from rfl, show (19#usize).val = 19 from rfl,
    show (20#usize).val = 20 from rfl, show (21#usize).val = 21 from rfl, show (22#usize).val = 22 from rfl, show (23#usize).val = 23 from rfl, show (24#usize).val = 24 from rfl,
    show (I32.bv 63#i32).toNat % 64 = 63 from rfl, show (I32.bv 20#i32).toNat % 64 = 20 from rfl, show (I32.bv 44#i32).toNat % 64 = 44 from rfl, show (I32.bv 3#i32).toNat % 64 = 3 from rfl,
    show (I32.bv 25#i32).toNat % 64 = 25 from rfl, show (I32.bv 46#i32).toNat % 64 = 46 from rfl, show (I32.bv 2#i32).toNat % 64 = 2 from rfl, show (I32.bv 21#i32).toNat % 64 = 21 from rfl,
    show (I32.bv 39#i32).toNat % 64 = 39 from rfl, show (I32.bv 56#i32).toNat % 64 = 56 from rfl, show (I32.bv 8#i32).toNat % 64 = 8 from rfl, show (I32.bv 23#i32).toNat % 64 = 23 from rfl,
    show (I32.bv 37#i32).toNat % 64 = 37 from rfl, show (I32.bv 50#i32).toNat % 64 = 50 from rfl, show (I32.bv 62#i32).toNat % 64 = 62 from rfl, show (I32.bv 9#i32).toNat % 64 = 9 from rfl,
    show (I32.bv 19#i32).toNat % 64 = 19 from rfl, show (I32.bv 28#i32).toNat % 64 = 28 from rfl, show (I32.bv 36#i32).toNat % 64 = 36 from rfl, show (I32.bv 43#i32).toNat % 64 = 43 from rfl,
    show (I32.bv 49#i32).toNat % 64 = 49 from rfl, show (I32.bv 54#i32).toNat % 64 = 54 from rfl, show (I32.bv 58#i32).toNat % 64 = 58 from rfl, show (I32.bv 61#i32).toNat % 64 = 61 from rfl,
    List.getElem!_cons_zero,List.getElem!_cons_succ,
    KapplepermRust.core.core_arch.aarch64.neon.generated.vbcaxq_u64,
    KapplepermRust.core.core_arch.aarch64.neon.generated.veor3q_u64,
    KapplepermRust.core.core_arch.aarch64.neon.generated.vrax1q_u64,
    KapplepermRust.core.core_arch.aarch64.neon.generated.vxarq_u64,
    KapplepermRust.core.core_arch.arm_shared.neon.generated.vdupq_n_u64,
    KapplepermRust.core.core_arch.arm_shared.neon.generated.veorq_u64,
    Ksha3Rust.core.core_arch.aarch64.neon.generated.vbcaxq_u64,
    Ksha3Rust.core.core_arch.aarch64.neon.generated.veor3q_u64,
    Ksha3Rust.core.core_arch.aarch64.neon.generated.vrax1q_u64,
    Ksha3Rust.core.core_arch.aarch64.neon.generated.vxarq_u64,
    Ksha3Rust.core.core_arch.arm_shared.neon.generated.vdupq_n_u64,
    Ksha3Rust.core.core_arch.arm_shared.neon.generated.veorq_u64]
  apply (WP.spec_ok _).mpr
  intro j
  apply ext25 _ _ (by simp [lane]) (by simp [round])
  intro i hi
  rw [show (lane _ j)[i]! = _ from ofFnAt _ _ hi]
  interval_cases i <;> (
    simp only [roundCell0, roundCell1, roundCell2, roundCell3, roundCell4, roundCell5, roundCell6, roundCell7, roundCell8, roundCell9, roundCell10, roundCell11, roundCell12, roundCell13, roundCell14, roundCell15, roundCell16, roundCell17, roundCell18, roundCell19, roundCell20, roundCell21, roundCell22, roundCell23, roundCell24]
    simp (config := {maxSteps := 1000000}) (disch := decide) only [lane,ofFnAt,setAt,setOther,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl,
      show (5#usize).val = 5 from rfl, show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl, show (8#usize).val = 8 from rfl, show (9#usize).val = 9 from rfl,
      show (10#usize).val = 10 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (13#usize).val = 13 from rfl, show (14#usize).val = 14 from rfl,
      show (15#usize).val = 15 from rfl, show (16#usize).val = 16 from rfl, show (17#usize).val = 17 from rfl, show (18#usize).val = 18 from rfl, show (19#usize).val = 19 from rfl,
      show (20#usize).val = 20 from rfl, show (21#usize).val = 21 from rfl, show (22#usize).val = 22 from rfl, show (23#usize).val = 23 from rfl, show (24#usize).val = 24 from rfl]
    simp (disch := decide) only [rightAsLeft, rotzero, Nat.reduceSub]
    generalize a.val[0]! j = x0
    generalize a.val[1]! j = x1
    generalize a.val[2]! j = x2
    generalize a.val[3]! j = x3
    generalize a.val[4]! j = x4
    generalize a.val[5]! j = x5
    generalize a.val[6]! j = x6
    generalize a.val[7]! j = x7
    generalize a.val[8]! j = x8
    generalize a.val[9]! j = x9
    generalize a.val[10]! j = x10
    generalize a.val[11]! j = x11
    generalize a.val[12]! j = x12
    generalize a.val[13]! j = x13
    generalize a.val[14]! j = x14
    generalize a.val[15]! j = x15
    generalize a.val[16]! j = x16
    generalize a.val[17]! j = x17
    generalize a.val[18]! j = x18
    generalize a.val[19]! j = x19
    generalize a.val[20]! j = x20
    generalize a.val[21]! j = x21
    generalize a.val[22]! j = x22
    generalize a.val[23]! j = x23
    generalize a.val[24]! j = x24
    ac_rfl)

theorem rotl (x : U64) (n : U32) :
    (core.num.U64.rotate_left x n).bv = x.bv.rotateLeft n.val := rfl

theorem wordsAt (a : Array U64 25#usize) (j : Nat) (h : j < 25) :
    (Keccak.words a)[j]! = (a.val[j]!).bv := by
  simp [Keccak.words, getElem!_pos, h]

set_option maxHeartbeats 8000000 in
/-- The portable round used for the two unpaired lanes is one FIPS 202 round. -/
theorem round_scalar_fips (s : Array U64 25#usize) (rc : U64) :
    sha3.round_scalar s rc ⦃ out => Keccak.words out = round (Keccak.words s) rc.bv ⦄ := by
  unfold sha3.round_scalar sha3.round_scalar_loop0 sha3.round_scalar_loop1
  simp (config := {maxSteps := 4000000}) (disch := decide) only [bind_ok, lift, idx, upd, setAt, setOther,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl,
    show (5#usize).val = 5 from rfl, show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl, show (8#usize).val = 8 from rfl, show (9#usize).val = 9 from rfl,
    show (10#usize).val = 10 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (13#usize).val = 13 from rfl, show (14#usize).val = 14 from rfl,
    show (15#usize).val = 15 from rfl, show (16#usize).val = 16 from rfl, show (17#usize).val = 17 from rfl, show (18#usize).val = 18 from rfl, show (19#usize).val = 19 from rfl,
    show (20#usize).val = 20 from rfl, show (21#usize).val = 21 from rfl, show (22#usize).val = 22 from rfl, show (23#usize).val = 23 from rfl, show (24#usize).val = 24 from rfl]
  iterate 6
    rw [loop]
    simp (config := {maxSteps := 4000000}) (disch := decide) only [bind_ok, lift, idx, upd, setAt, setOther,
      sha3.round_scalar_loop0.body, ↓reduceIte,
      show (0#usize < 25#usize) = True from eq_true (by decide), show (5#usize < 25#usize) = True from eq_true (by decide), show (10#usize < 25#usize) = True from eq_true (by decide), show (15#usize < 25#usize) = True from eq_true (by decide), show (20#usize < 25#usize) = True from eq_true (by decide),
      show (25#usize < 25#usize) = False from eq_false (by decide),
      show 0#usize + 1#usize = ok 1#usize from literalAdd _ _ (by decide), show 0#usize + 2#usize = ok 2#usize from literalAdd _ _ (by decide), show 0#usize + 3#usize = ok 3#usize from literalAdd _ _ (by decide), show 0#usize + 4#usize = ok 4#usize from literalAdd _ _ (by decide), show 0#usize + 5#usize = ok 5#usize from literalAdd _ _ (by decide),
      show 5#usize + 1#usize = ok 6#usize from literalAdd _ _ (by decide), show 5#usize + 2#usize = ok 7#usize from literalAdd _ _ (by decide), show 5#usize + 3#usize = ok 8#usize from literalAdd _ _ (by decide), show 5#usize + 4#usize = ok 9#usize from literalAdd _ _ (by decide), show 5#usize + 5#usize = ok 10#usize from literalAdd _ _ (by decide),
      show 10#usize + 1#usize = ok 11#usize from literalAdd _ _ (by decide), show 10#usize + 2#usize = ok 12#usize from literalAdd _ _ (by decide), show 10#usize + 3#usize = ok 13#usize from literalAdd _ _ (by decide), show 10#usize + 4#usize = ok 14#usize from literalAdd _ _ (by decide), show 10#usize + 5#usize = ok 15#usize from literalAdd _ _ (by decide),
      show 15#usize + 1#usize = ok 16#usize from literalAdd _ _ (by decide), show 15#usize + 2#usize = ok 17#usize from literalAdd _ _ (by decide), show 15#usize + 3#usize = ok 18#usize from literalAdd _ _ (by decide), show 15#usize + 4#usize = ok 19#usize from literalAdd _ _ (by decide), show 15#usize + 5#usize = ok 20#usize from literalAdd _ _ (by decide),
      show 20#usize + 1#usize = ok 21#usize from literalAdd _ _ (by decide), show 20#usize + 2#usize = ok 22#usize from literalAdd _ _ (by decide), show 20#usize + 3#usize = ok 23#usize from literalAdd _ _ (by decide), show 20#usize + 4#usize = ok 24#usize from literalAdd _ _ (by decide), show 20#usize + 5#usize = ok 25#usize from literalAdd _ _ (by decide),
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl,
      show (5#usize).val = 5 from rfl, show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl, show (8#usize).val = 8 from rfl, show (9#usize).val = 9 from rfl,
      show (10#usize).val = 10 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (13#usize).val = 13 from rfl, show (14#usize).val = 14 from rfl,
      show (15#usize).val = 15 from rfl, show (16#usize).val = 16 from rfl, show (17#usize).val = 17 from rfl, show (18#usize).val = 18 from rfl, show (19#usize).val = 19 from rfl,
      show (20#usize).val = 20 from rfl, show (21#usize).val = 21 from rfl, show (22#usize).val = 22 from rfl, show (23#usize).val = 23 from rfl, show (24#usize).val = 24 from rfl]
  iterate 6
    rw [loop]
    simp (config := {maxSteps := 4000000}) (disch := decide) only [bind_ok, lift, idx, upd, setAt, setOther,
      sha3.round_scalar_loop1.body, ↓reduceIte,
      show (0#usize < 25#usize) = True from eq_true (by decide), show (5#usize < 25#usize) = True from eq_true (by decide), show (10#usize < 25#usize) = True from eq_true (by decide), show (15#usize < 25#usize) = True from eq_true (by decide), show (20#usize < 25#usize) = True from eq_true (by decide),
      show (25#usize < 25#usize) = False from eq_false (by decide),
      show 0#usize + 1#usize = ok 1#usize from literalAdd _ _ (by decide), show 0#usize + 2#usize = ok 2#usize from literalAdd _ _ (by decide), show 0#usize + 3#usize = ok 3#usize from literalAdd _ _ (by decide), show 0#usize + 4#usize = ok 4#usize from literalAdd _ _ (by decide), show 0#usize + 5#usize = ok 5#usize from literalAdd _ _ (by decide),
      show 5#usize + 1#usize = ok 6#usize from literalAdd _ _ (by decide), show 5#usize + 2#usize = ok 7#usize from literalAdd _ _ (by decide), show 5#usize + 3#usize = ok 8#usize from literalAdd _ _ (by decide), show 5#usize + 4#usize = ok 9#usize from literalAdd _ _ (by decide), show 5#usize + 5#usize = ok 10#usize from literalAdd _ _ (by decide),
      show 10#usize + 1#usize = ok 11#usize from literalAdd _ _ (by decide), show 10#usize + 2#usize = ok 12#usize from literalAdd _ _ (by decide), show 10#usize + 3#usize = ok 13#usize from literalAdd _ _ (by decide), show 10#usize + 4#usize = ok 14#usize from literalAdd _ _ (by decide), show 10#usize + 5#usize = ok 15#usize from literalAdd _ _ (by decide),
      show 15#usize + 1#usize = ok 16#usize from literalAdd _ _ (by decide), show 15#usize + 2#usize = ok 17#usize from literalAdd _ _ (by decide), show 15#usize + 3#usize = ok 18#usize from literalAdd _ _ (by decide), show 15#usize + 4#usize = ok 19#usize from literalAdd _ _ (by decide), show 15#usize + 5#usize = ok 20#usize from literalAdd _ _ (by decide),
      show 20#usize + 1#usize = ok 21#usize from literalAdd _ _ (by decide), show 20#usize + 2#usize = ok 22#usize from literalAdd _ _ (by decide), show 20#usize + 3#usize = ok 23#usize from literalAdd _ _ (by decide), show 20#usize + 4#usize = ok 24#usize from literalAdd _ _ (by decide), show 20#usize + 5#usize = ok 25#usize from literalAdd _ _ (by decide),
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl,
      show (5#usize).val = 5 from rfl, show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl, show (8#usize).val = 8 from rfl, show (9#usize).val = 9 from rfl,
      show (10#usize).val = 10 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (13#usize).val = 13 from rfl, show (14#usize).val = 14 from rfl,
      show (15#usize).val = 15 from rfl, show (16#usize).val = 16 from rfl, show (17#usize).val = 17 from rfl, show (18#usize).val = 18 from rfl, show (19#usize).val = 19 from rfl,
      show (20#usize).val = 20 from rfl, show (21#usize).val = 21 from rfl, show (22#usize).val = 22 from rfl, show (23#usize).val = 23 from rfl, show (24#usize).val = 24 from rfl]
  apply (WP.spec_ok _).mpr
  apply ext25 _ _ (by simp [Keccak.words]) (by simp [round])
  intro i hi
  interval_cases i <;> (
    simp only [roundCell0, roundCell1, roundCell2, roundCell3, roundCell4, roundCell5, roundCell6, roundCell7, roundCell8, roundCell9, roundCell10, roundCell11, roundCell12, roundCell13, roundCell14, roundCell15, roundCell16, roundCell17, roundCell18, roundCell19, roundCell20, roundCell21, roundCell22, roundCell23, roundCell24]
    simp (config := {maxSteps := 1000000}) (disch := decide) only [wordsAt, setAt, setOther,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, show (4#usize).val = 4 from rfl,
      show (5#usize).val = 5 from rfl, show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl, show (8#usize).val = 8 from rfl, show (9#usize).val = 9 from rfl,
      show (10#usize).val = 10 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (13#usize).val = 13 from rfl, show (14#usize).val = 14 from rfl,
      show (15#usize).val = 15 from rfl, show (16#usize).val = 16 from rfl, show (17#usize).val = 17 from rfl, show (18#usize).val = 18 from rfl, show (19#usize).val = 19 from rfl,
      show (20#usize).val = 20 from rfl, show (21#usize).val = 21 from rfl, show (22#usize).val = 22 from rfl, show (23#usize).val = 23 from rfl, show (24#usize).val = 24 from rfl]
    simp (disch := decide) only [UScalar.bv_xor, UScalar.bv_and, UScalar.bv_not, rotl, rotzero,
      show (1#u32).val = 1 from rfl, show (44#u32).val = 44 from rfl, show (20#u32).val = 20 from rfl, show (61#u32).val = 61 from rfl, show (39#u32).val = 39 from rfl, show (18#u32).val = 18 from rfl,
      show (62#u32).val = 62 from rfl, show (43#u32).val = 43 from rfl, show (25#u32).val = 25 from rfl, show (8#u32).val = 8 from rfl, show (56#u32).val = 56 from rfl, show (41#u32).val = 41 from rfl,
      show (27#u32).val = 27 from rfl, show (14#u32).val = 14 from rfl, show (2#u32).val = 2 from rfl, show (55#u32).val = 55 from rfl, show (45#u32).val = 45 from rfl, show (36#u32).val = 36 from rfl,
      show (28#u32).val = 28 from rfl, show (21#u32).val = 21 from rfl, show (15#u32).val = 15 from rfl, show (10#u32).val = 10 from rfl, show (6#u32).val = 6 from rfl, show (3#u32).val = 3 from rfl])
end slhdsa.Kappleperm
