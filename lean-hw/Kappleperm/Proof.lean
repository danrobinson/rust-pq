import Kappleperm.Lanes
open Aeneas Aeneas.Std Result ControlFlow
open Spec.Keccak slhdsa.KeccakRegisters
namespace slhdsa.Kappleperm
open KapplepermRust
open KapplepermRust.shake256.parallel
open Ksha3 (Reg Rows lane)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-! The eight-way Apple Keccak kernel `sha3::permute`: three register pairs and two scalar
states, with their rounds interleaved in four loops. -/

/-- The round constants as the specification's lanes. -/
def keys : List Lane := KapplepermRust.shake256.RC.val.map (·.bv)

/-- Rounds `lo`, …, `hi-1` of Keccak-f[1600]. -/
def run (st : State) (lo hi : Nat) : State := ((keys.take hi).drop lo).foldl round st

theorem keys_length : keys.length = 24 := by simp [keys]

theorem run_none (st : State) (lo : Nat) : run st lo lo = st := by
  simp [run]

theorem run_step (st : State) (lo hi : Nat) (k : U64) (h : lo ≤ hi) (hh : hi < 24)
    (hk : k = KapplepermRust.shake256.RC.val[hi]!) :
    round (run st lo hi) k.bv = run st lo (hi+1) := by
  have inKeys : hi < keys.length := by rw [keys_length]; exact hh
  have key : keys[hi] = k.bv := by
    simp only [keys, List.getElem_map]
    rw [hk, getElem!_pos _ _ (by simpa [keys] using inKeys)]
  unfold run
  rw [List.take_succ_eq_append_getElem inKeys, List.drop_append_of_le_length (by simp; omega),
    List.foldl_append, key]
  rfl

theorem run_join (st : State) (lo mid hi : Nat) (h : lo ≤ mid) (hh : mid ≤ hi) (hm : mid ≤ 24) :
    run (run st lo mid) mid hi = run st lo hi := by
  unfold run
  rw [← List.foldl_append]
  congr 1
  have whole : keys.take hi = keys.take mid ++ (keys.take hi).drop mid := by
    conv_lhs => rw [← List.take_append_drop mid (keys.take hi)]
    rw [List.take_take, Nat.min_eq_left hh]
  conv_rhs => rw [whole]
  rw [List.drop_append_of_le_length (by rw [List.length_take, keys_length]; omega)]

theorem run_all (st : State) : run st 0 24 = permute st := by
  have constants : keys = rc.toList := by unfold keys KapplepermRust.shake256.RC rc; rfl
  unfold run
  rw [constants]
  rfl

theorem keyAt (k : U64) (i : Usize) (n : Nat) (hi : i.val = n)
    (h : i.val < KapplepermRust.shake256.RC.val.length)
    (hk : k = KapplepermRust.shake256.RC.val[i.val]'h) :
    k = KapplepermRust.shake256.RC.val[n]! := by
  subst hi
  rw [hk, getElem!_pos]

theorem loop0 (a : Rows) (s : Array U64 25#usize) :
    sha3.permute_loop0 ⟨0#usize, 8#usize⟩ a s ⦃ out =>
      (∀ j, lane out.1 j = run (lane a j) 0 24) ∧
      Keccak.words out.2 = run (Keccak.words s) 0 16 ⦄ := by
  unfold sha3.permute_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Rows × Array U64 25#usize) => 8 - p.1.start.val)
    (inv := fun p => p.1.end = 8#usize ∧ p.1.start.val ≤ 8 ∧
      (∀ j, lane p.2.1 j = run (lane a j) 0 (0 + 3 * p.1.start.val)) ∧
      Keccak.words p.2.2 = run (Keccak.words s) 0 (0 + 2 * p.1.start.val))
  · rintro ⟨it, v, w⟩ ⟨he, hb, hv, hw⟩
    simp only at he hb hv hw ⊢
    unfold sha3.permute_loop0.body
    by_cases more : it.start.val < 8
    · obtain ⟨⟨o,next⟩,get,ho,hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨i,hi⟩
      step as ⟨c0,hc0⟩
      step with round_inplace_fips as ⟨v1,hv1⟩
      step as ⟨i2,hi2⟩
      step as ⟨c1,hc1⟩
      step with round_inplace_fips as ⟨v2,hv2⟩
      step as ⟨i4,hi4⟩
      step as ⟨d0,hd0⟩
      step with round_scalar_fips as ⟨w1,hw1⟩
      step as ⟨i6,hi6⟩
      step as ⟨c2,hc2⟩
      step with round_inplace_fips as ⟨v3,hv3⟩
      step as ⟨i8,hi8⟩
      step as ⟨d1,hd1⟩
      step with round_scalar_fips as ⟨w2,hw2⟩
      have kc0 := keyAt c0 _ (0 + 3 * it.start.val) (by scalar_tac) _ hc0
      have kc1 := keyAt c1 _ (0 + 3 * it.start.val + 1) (by scalar_tac) _ hc1
      have kc2 := keyAt c2 _ (0 + 3 * it.start.val + 1 + 1) (by scalar_tac) _ hc2
      have kd0 := keyAt d0 _ (0 + 2 * it.start.val) (by scalar_tac) _ hd0
      have kd1 := keyAt d1 _ (0 + 2 * it.start.val + 1) (by scalar_tac) _ hd1
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · intro j
        rw [hv3 j, hv2 j, hv1 j, hv j, hn,
          run_step _ _ _ c0 (by omega) (by omega) kc0,
          run_step _ _ _ c1 (by omega) (by omega) kc1,
          run_step _ _ _ c2 (by omega) (by omega) kc2]
        exact congrArg (run _ _) (by omega)
      · rw [hw2, hw1, hw, hn,
          run_step _ _ _ d0 (by omega) (by omega) kd0,
          run_step _ _ _ d1 (by omega) (by omega) kd1]
        exact congrArg (run _ _) (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho,_⟩
      simp only [ho, step_simps]
      have last : it.start.val = 8 := by omega
      rw [last] at hv hw
      exact ⟨hv, hw⟩
  · exact ⟨rfl, Nat.zero_le _, fun j => (run_none _ _).symm, (run_none _ _).symm⟩

theorem loop1 (a : Rows) (s : Array U64 25#usize) :
    sha3.permute_loop1 ⟨0#usize, 4#usize⟩ s a ⦃ out =>
      (∀ j, lane out.2 j = run (lane a j) 0 12) ∧
      Keccak.words out.1 = run (Keccak.words s) 16 24 ⦄ := by
  unfold sha3.permute_loop1
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Array U64 25#usize × Rows) => 4 - p.1.start.val)
    (inv := fun p => p.1.end = 4#usize ∧ p.1.start.val ≤ 4 ∧
      (∀ j, lane p.2.2 j = run (lane a j) 0 (0 + 3 * p.1.start.val)) ∧
      Keccak.words p.2.1 = run (Keccak.words s) 16 (16 + 2 * p.1.start.val))
  · rintro ⟨it, w, v⟩ ⟨he, hb, hv, hw⟩
    simp only at he hb hv hw ⊢
    unfold sha3.permute_loop1.body
    by_cases more : it.start.val < 4
    · obtain ⟨⟨o,next⟩,get,ho,hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨i,hi⟩
      step as ⟨c0,hc0⟩
      step with round_inplace_fips as ⟨v1,hv1⟩
      step as ⟨i2,hi2⟩
      step as ⟨c1,hc1⟩
      step with round_inplace_fips as ⟨v2,hv2⟩
      step as ⟨i4,hi4⟩
      step as ⟨i5,hi5⟩
      step as ⟨d0,hd0⟩
      step with round_scalar_fips as ⟨w1,hw1⟩
      step as ⟨i7,hi7⟩
      step as ⟨c2,hc2⟩
      step with round_inplace_fips as ⟨v3,hv3⟩
      step as ⟨i9,hi9⟩
      step as ⟨i10,hi10⟩
      step as ⟨d1,hd1⟩
      step with round_scalar_fips as ⟨w2,hw2⟩
      have kc0 := keyAt c0 _ (0 + 3 * it.start.val) (by scalar_tac) _ hc0
      have kc1 := keyAt c1 _ (0 + 3 * it.start.val + 1) (by scalar_tac) _ hc1
      have kc2 := keyAt c2 _ (0 + 3 * it.start.val + 1 + 1) (by scalar_tac) _ hc2
      have kd0 := keyAt d0 _ (16 + 2 * it.start.val) (by scalar_tac) _ hd0
      have kd1 := keyAt d1 _ (16 + 2 * it.start.val + 1) (by scalar_tac) _ hd1
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · intro j
        rw [hv3 j, hv2 j, hv1 j, hv j, hn,
          run_step _ _ _ c0 (by omega) (by omega) kc0,
          run_step _ _ _ c1 (by omega) (by omega) kc1,
          run_step _ _ _ c2 (by omega) (by omega) kc2]
        exact congrArg (run _ _) (by omega)
      · rw [hw2, hw1, hw, hn,
          run_step _ _ _ d0 (by omega) (by omega) kd0,
          run_step _ _ _ d1 (by omega) (by omega) kd1]
        exact congrArg (run _ _) (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho,_⟩
      simp only [ho, step_simps]
      have last : it.start.val = 4 := by omega
      rw [last] at hv hw
      exact ⟨hv, hw⟩
  · exact ⟨rfl, Nat.zero_le _, fun j => (run_none _ _).symm, (run_none _ _).symm⟩

theorem loop3 (a : Rows) (s : Array U64 25#usize) :
    sha3.permute_loop3 ⟨0#usize, 4#usize⟩ s a ⦃ out =>
      (∀ j, lane out.2 j = run (lane a j) 12 24) ∧
      Keccak.words out.1 = run (Keccak.words s) 0 8 ⦄ := by
  unfold sha3.permute_loop3
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Array U64 25#usize × Rows) => 4 - p.1.start.val)
    (inv := fun p => p.1.end = 4#usize ∧ p.1.start.val ≤ 4 ∧
      (∀ j, lane p.2.2 j = run (lane a j) 12 (12 + 3 * p.1.start.val)) ∧
      Keccak.words p.2.1 = run (Keccak.words s) 0 (0 + 2 * p.1.start.val))
  · rintro ⟨it, w, v⟩ ⟨he, hb, hv, hw⟩
    simp only at he hb hv hw ⊢
    unfold sha3.permute_loop3.body
    by_cases more : it.start.val < 4
    · obtain ⟨⟨o,next⟩,get,ho,hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨i,hi⟩
      step as ⟨i1,hi1⟩
      step as ⟨c0,hc0⟩
      step with round_inplace_fips as ⟨v1,hv1⟩
      step as ⟨i3,hi3⟩
      step as ⟨i4,hi4⟩
      step as ⟨c1,hc1⟩
      step with round_inplace_fips as ⟨v2,hv2⟩
      step as ⟨i6,hi6⟩
      step as ⟨d0,hd0⟩
      step with round_scalar_fips as ⟨w1,hw1⟩
      step as ⟨i8,hi8⟩
      step as ⟨i9,hi9⟩
      step as ⟨c2,hc2⟩
      step with round_inplace_fips as ⟨v3,hv3⟩
      step as ⟨i11,hi11⟩
      step as ⟨d1,hd1⟩
      step with round_scalar_fips as ⟨w2,hw2⟩
      have kc0 := keyAt c0 _ (12 + 3 * it.start.val) (by scalar_tac) _ hc0
      have kc1 := keyAt c1 _ (12 + 3 * it.start.val + 1) (by scalar_tac) _ hc1
      have kc2 := keyAt c2 _ (12 + 3 * it.start.val + 1 + 1) (by scalar_tac) _ hc2
      have kd0 := keyAt d0 _ (0 + 2 * it.start.val) (by scalar_tac) _ hd0
      have kd1 := keyAt d1 _ (0 + 2 * it.start.val + 1) (by scalar_tac) _ hd1
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · intro j
        rw [hv3 j, hv2 j, hv1 j, hv j, hn,
          run_step _ _ _ c0 (by omega) (by omega) kc0,
          run_step _ _ _ c1 (by omega) (by omega) kc1,
          run_step _ _ _ c2 (by omega) (by omega) kc2]
        exact congrArg (run _ _) (by omega)
      · rw [hw2, hw1, hw, hn,
          run_step _ _ _ d0 (by omega) (by omega) kd0,
          run_step _ _ _ d1 (by omega) (by omega) kd1]
        exact congrArg (run _ _) (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho,_⟩
      simp only [ho, step_simps]
      have last : it.start.val = 4 := by omega
      rw [last] at hv hw
      exact ⟨hv, hw⟩
  · exact ⟨rfl, Nat.zero_le _, fun j => (run_none _ _).symm, (run_none _ _).symm⟩

theorem loop4 (a : Rows) (s : Array U64 25#usize) :
    sha3.permute_loop4 ⟨0#usize, 8#usize⟩ s a ⦃ out =>
      (∀ j, lane out.2 j = run (lane a j) 0 24) ∧
      Keccak.words out.1 = run (Keccak.words s) 8 24 ⦄ := by
  unfold sha3.permute_loop4
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Array U64 25#usize × Rows) => 8 - p.1.start.val)
    (inv := fun p => p.1.end = 8#usize ∧ p.1.start.val ≤ 8 ∧
      (∀ j, lane p.2.2 j = run (lane a j) 0 (0 + 3 * p.1.start.val)) ∧
      Keccak.words p.2.1 = run (Keccak.words s) 8 (8 + 2 * p.1.start.val))
  · rintro ⟨it, w, v⟩ ⟨he, hb, hv, hw⟩
    simp only at he hb hv hw ⊢
    unfold sha3.permute_loop4.body
    by_cases more : it.start.val < 8
    · obtain ⟨⟨o,next⟩,get,ho,hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨i,hi⟩
      step as ⟨c0,hc0⟩
      step with round_inplace_fips as ⟨v1,hv1⟩
      step as ⟨i2,hi2⟩
      step as ⟨c1,hc1⟩
      step with round_inplace_fips as ⟨v2,hv2⟩
      step as ⟨i4,hi4⟩
      step as ⟨i5,hi5⟩
      step as ⟨d0,hd0⟩
      step with round_scalar_fips as ⟨w1,hw1⟩
      step as ⟨i7,hi7⟩
      step as ⟨c2,hc2⟩
      step with round_inplace_fips as ⟨v3,hv3⟩
      step as ⟨i9,hi9⟩
      step as ⟨i10,hi10⟩
      step as ⟨d1,hd1⟩
      step with round_scalar_fips as ⟨w2,hw2⟩
      have kc0 := keyAt c0 _ (0 + 3 * it.start.val) (by scalar_tac) _ hc0
      have kc1 := keyAt c1 _ (0 + 3 * it.start.val + 1) (by scalar_tac) _ hc1
      have kc2 := keyAt c2 _ (0 + 3 * it.start.val + 1 + 1) (by scalar_tac) _ hc2
      have kd0 := keyAt d0 _ (8 + 2 * it.start.val) (by scalar_tac) _ hd0
      have kd1 := keyAt d1 _ (8 + 2 * it.start.val + 1) (by scalar_tac) _ hd1
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · intro j
        rw [hv3 j, hv2 j, hv1 j, hv j, hn,
          run_step _ _ _ c0 (by omega) (by omega) kc0,
          run_step _ _ _ c1 (by omega) (by omega) kc1,
          run_step _ _ _ c2 (by omega) (by omega) kc2]
        exact congrArg (run _ _) (by omega)
      · rw [hw2, hw1, hw, hn,
          run_step _ _ _ d0 (by omega) (by omega) kd0,
          run_step _ _ _ d1 (by omega) (by omega) kd1]
        exact congrArg (run _ _) (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho,_⟩
      simp only [ho, step_simps]
      have last : it.start.val = 8 := by omega
      rw [last] at hv hw
      exact ⟨hv, hw⟩
  · exact ⟨rfl, Nat.zero_le _, fun j => (run_none _ _).symm, (run_none _ _).symm⟩

/-- Body of the two-lane round loop over a slice of round constants.

This definition is written by hand: the eight-way `sha3::permute` no longer contains this loop.
It has the shape Aeneas gives the same loop in `sha3::blocks` and `single`, which is how
`rounds` below applies to those extractions. -/
def roundsLoop.body (iter : core.slice.iter.Iter U64) (a : Rows) :
    Result (ControlFlow (core.slice.iter.Iter U64 × Rows) Rows) := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done a)
  | some rc =>
    let a1 ← Ksha3Rust.shake256.parallel.sha3.round a rc
    ok (cont (iter1, a1))

/-- The two-lane round loop over a slice of round constants (written by hand, see `roundsLoop.body`). -/
def roundsLoop (iter : core.slice.iter.Iter U64) (a : Rows) : Result Rows :=
  loop (fun (iter1, a1) => roundsLoop.body iter1 a1) (iter, a)

theorem rounds (a : Regs 2#usize) (keys : Slice U64) :
    roundsLoop ⟨keys,0⟩ a ⦃ out => ∀ j, lane out j = (keys.val.map (·.bv)).foldl round (lane a j) ⦄ := by
  unfold roundsLoop
  apply loop.spec_decr_nat
    (measure := fun (p : core.slice.iter.Iter U64 × Regs 2#usize) => keys.length-p.1.i)
    (inv := fun p => p.1.slice = keys ∧ p.1.i ≤ keys.length ∧
      ∀ j, lane p.2 j = ((keys.val.take p.1.i).map (·.bv)).foldl round (lane a j))
  · rintro ⟨it,state⟩ ⟨slice,bound,prior⟩
    simp only at slice bound prior ⊢
    unfold roundsLoop.body
    by_cases more : it.i < keys.length
    · let next := {it with i := it.i+1}
      have index : it.i < it.slice.len.val := by simpa [slice] using more
      have get : core.slice.iter.IteratorSliceIter.next it = ok (some keys.val[it.i],next) := by
        simp [core.slice.iter.IteratorSliceIter.next,next,slice,more]
      rw [get]
      simp only [bind_ok]
      step with Ksha3.round_fips state _ as ⟨out,post⟩
      refine ⟨slice,by change it.i+1 ≤ keys.length; omega,?_,by change keys.length-(it.i+1) < keys.length-it.i; omega⟩
      intro j
      rw [post j,prior j]
      change _ = (((keys.val.take (it.i+1)).map _).foldl _ _)
      rw [List.take_succ_eq_append_getElem more,List.map_append,List.foldl_append]
      rfl
    · have doneIt : core.slice.iter.IteratorSliceIter.next it = ok (none,it) := by
        simp [core.slice.iter.IteratorSliceIter.next,slice,more,Slice.length] at *
      rw [doneIt]
      simp only [step_simps]
      simpa [show it.i=keys.length by omega,Slice.length] using prior
  · exact ⟨rfl,Nat.zero_le _,by simp⟩

/-- The eight-way Apple kernel applies Keccak-f[1600] to each of its eight states. -/
theorem permute_fips (words : Matrix 8#usize) :
    sha3.permute words ⦃ out => ∀ j, view out j = permute (view words j) ⦄ := by
  unfold sha3.permute
  step with load_pair_spec words 0#usize (by decide) as ⟨a0, ha0⟩
  step with load_six words as ⟨s, hs⟩
  step with loop0 a0 s as ⟨a01, s1, hv0, hw0⟩
  step with store_pair_spec words 0#usize a01 (by decide) as ⟨w1, hp1, hf1⟩
  step with load_pair_spec w1 2#usize (by decide) as ⟨a1, ha1⟩
  step with loop1 a1 s1 as ⟨s2, a11, hv1, hw1⟩
  step with store_six w1 s2 as ⟨w2, h6, hf2⟩
  step with load_seven w2 as ⟨s3, hs3⟩
  step with loop3 a11 s3 as ⟨s4, a12, hv3, hw3⟩
  step with store_pair_spec w2 2#usize a12 (by decide) as ⟨w3, hp3, hf3⟩
  step with load_pair_spec w3 4#usize (by decide) as ⟨a2, ha2⟩
  step with loop4 a2 s4 as ⟨s5, a21, hv4, hw4⟩
  step with store_pair_spec w3 4#usize a21 (by decide) as ⟨w4, hp4, hf4⟩
  step with store_seven w4 s5 as ⟨out, h7, hf5⟩
  rename_i j
  have l0 : view out 0 = permute (view words 0) := by
    rw [hf5 0 (by decide), hf4 0 (by decide), hf3 0 (by decide), hf2 0 (by decide),
      show view w1 0 = lane a01 0 from hp1 0, hv0 0, run_all,
      show lane a0 0 = view words 0 from ha0 0]
  have l1 : view out 1 = permute (view words 1) := by
    rw [hf5 1 (by decide), hf4 1 (by decide), hf3 1 (by decide), hf2 1 (by decide),
      show view w1 1 = lane a01 1 from hp1 1, hv0 1, run_all,
      show lane a0 1 = view words 1 from ha0 1]
  have l2 : view out 2 = permute (view words 2) := by
    rw [hf5 2 (by decide), hf4 2 (by decide), show view w3 2 = lane a12 0 from hp3 0,
      hv3 0, hv1 0, run_join _ 0 12 24 (by decide) (by decide) (by decide), run_all,
      show lane a1 0 = view w1 2 from ha1 0, hf1 2 (by decide)]
  have l3 : view out 3 = permute (view words 3) := by
    rw [hf5 3 (by decide), hf4 3 (by decide), show view w3 3 = lane a12 1 from hp3 1,
      hv3 1, hv1 1, run_join _ 0 12 24 (by decide) (by decide) (by decide), run_all,
      show lane a1 1 = view w1 3 from ha1 1, hf1 3 (by decide)]
  have l4 : view out 4 = permute (view words 4) := by
    rw [hf5 4 (by decide), show view w4 4 = lane a21 0 from hp4 0, hv4 0, run_all,
      show lane a2 0 = view w3 4 from ha2 0, hf3 4 (by decide), hf2 4 (by decide),
      hf1 4 (by decide)]
  have l5 : view out 5 = permute (view words 5) := by
    rw [hf5 5 (by decide), show view w4 5 = lane a21 1 from hp4 1, hv4 1, run_all,
      show lane a2 1 = view w3 5 from ha2 1, hf3 5 (by decide), hf2 5 (by decide),
      hf1 5 (by decide)]
  have l6 : view out 6 = permute (view words 6) := by
    rw [hf5 6 (by decide), hf4 6 (by decide), hf3 6 (by decide), h6, hw1, hw0,
      run_join _ 0 16 24 (by decide) (by decide) (by decide), run_all, hs]
  have l7 : view out 7 = permute (view words 7) := by
    rw [h7, hw4, hw3, run_join _ 0 8 24 (by decide) (by decide) (by decide), run_all, hs3,
      hf2 7 (by decide), hf1 7 (by decide)]
  fin_cases j
  exacts [l0, l1, l2, l3, l4, l5, l6, l7]
end slhdsa.Kappleperm
