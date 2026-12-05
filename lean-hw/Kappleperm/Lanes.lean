import Kappleperm.Rounds
import Keccakasm.Registers
open Aeneas Aeneas.Std Result ControlFlow Spec.Keccak
namespace slhdsa.Kappleperm
open KeccakRegisters KapplepermRust
open KapplepermRust.shake256.parallel
open Ksha3 (Reg Rows lane)
set_option maxHeartbeats 2000000

/-! Moving states between the eight-wide word matrix and the kernel's registers:
register-pair loads and stores, and the scalar copies of states 6 and 7. -/

/-- One of the eight interleaved Keccak states. -/
def view (m : Matrix 8#usize) (j : Fin 8) : State :=
  _root_.Array.ofFn (n := 25) fun i => m.val[i.val]!.val[j.val]!.bv

/-- Loading a register pair reads two adjacent states. -/
theorem load_pair_spec (m : Matrix 8#usize) (off : Usize) (ho : off.val + 2 ≤ 8) :
    sha3.load_pair m off ⦃ a => ∀ j : Fin 2, lane a j = view m ⟨off.val + j.val, by omega⟩ ⦄ := by
  unfold sha3.load_pair
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 25#usize _ _
    (fun i (v : Reg) => ∀ j : Fin 2, v j = m.val[i]!.val[off.val + j.val]!.bv) ?_)
  · intro out h j
    unfold lane view
    congr 1
    funext i
    simpa only [Array.getElem!_Nat_eq] using h i.val i.isLt j
  intro i hi
  unfold sha3.load_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeuint64x2_t
  simp only [sha3.load_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeuint64x2_t.call_mut]
  step as ⟨row,hr⟩
  step as ⟨e,he⟩
  step as ⟨s,hs,hl⟩
  have two : s.length = (2#usize).val := by rw [hl, he]; simp
  simp only [core.array.TryFromArrayCopySlice.try_from, two, ↓reduceDIte, bind_ok,
    core.result.Result.unwrap, KapplepermRust.core.intrinsics.transmute, transmute]
  refine (WP.spec_ok _).mpr ⟨?_, rfl⟩
  intro j
  have hj := j.isLt
  have inRow : off.val + j.val < row.val.length := by simp; omega
  change (Array.from s.val _).val[j.val]!.bv = _
  simp only [Array.from_val]
  rw [hs, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, hr]
  rw [getElem!_pos m.val i.val (by simpa using hi)]
  simp [Array.to_slice]

theorem rowAt {w : Usize} (s : Matrix w) (k : Usize) (r : Array U64 w) (i : Nat) (h : i < 25) :
    (s.set k r).val[i]! = if k.val = i then r else s.val[i]! := by
  rw [Array.set_val_eq, getElem!_pos _ i (by simp; omega), List.getElem_set,
    getElem!_pos s.val i (by simpa using h)]

theorem setSame {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : Usize) (v : α) (i : Nat)
    (same : k.val = i) (h : i < n.val) : (a.set k v).val[i]! = v := by
  rw [Array.set_val_eq, getElem!_pos _ _ (by simpa using h), List.getElem_set, ite_eq_left same]

theorem setDiff {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : Usize) (v : α) (i : Nat)
    (h : k.val ≠ i) : (a.set k v).val[i]! = a.val[i]! := by
  simp [List.getElem?_set_ne h]

/-- Storing a register pair writes two adjacent states and leaves the other six alone. -/
theorem store_pair_spec (m : Matrix 8#usize) (off : Usize) (a : Rows) (ho : off.val + 2 ≤ 8) :
    sha3.store_pair m off a ⦃ out =>
      (∀ j : Fin 2, view out ⟨off.val + j.val, by omega⟩ = lane a j) ∧
      ∀ j : Fin 8, (j.val < off.val ∨ off.val + 2 ≤ j.val) → view out j = view m j ⦄ := by
  unfold sha3.store_pair sha3.store_pair_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Matrix 8#usize) => 25-p.1.start.val)
    (inv := fun p => p.1.end = 25#usize ∧ p.1.start.val ≤ 25 ∧
      (∀ i, i < p.1.start.val →
        (∀ j : Fin 2, p.2.val[i]!.val[off.val + j.val]!.bv = a.val[i]! j) ∧
        ∀ j, (j < off.val ∨ off.val + 2 ≤ j) → p.2.val[i]!.val[j]! = m.val[i]!.val[j]!) ∧
      ∀ i, p.1.start.val ≤ i → i < 25 → p.2.val[i]! = m.val[i]!)
  · rintro ⟨it,st⟩ ⟨he,hb,prior,rest⟩
    simp only at *
    unfold sha3.store_pair_loop.body
    by_cases more : it.start.val < 25
    · obtain ⟨⟨o,next⟩,get,ho',hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨v,hv⟩
      simp only [KapplepermRust.core.intrinsics.transmute, transmute, bind_ok,
        Array.index_mut_usize, idx _ _ (show it.start.val < (25#usize).val from more)]
      step as ⟨e,he2⟩
      step as ⟨s, back, hs, hl, hback⟩
      simp only [lift, bind_ok]
      step as ⟨s2, hs2⟩
      have rowv : (back s2).val = (st.val[it.start.val]!).val.setSlice! off.val (bitsPair v).val := by
        rw [hback, hs2]; rfl
      have len : (bitsPair v).val.length = 2 := by simp [bitsPair]
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · intro i hi
        rw [rowAt _ _ _ _ (by omega)]
        split
        · subst i
          rw [rowv]
          constructor
          · intro j
            have hj := j.isLt
            rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩,
              hv, Nat.add_sub_cancel_left, getElem!_pos a.val it.start.val (by simpa using more)]
            fin_cases j <;> rfl
          · intro j hj
            rcases hj with hj | hj
            · rw [List.getElem!_setSlice!_prefix _ _ _ _ hj, rest _ (Nat.le_refl _) more]
            · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), rest _ (Nat.le_refl _) more]
        · exact prior i (by omega)
      · intro i hi hlt
        rw [rowAt _ _ _ _ hlt, ite_eq_right (by omega)]
        exact rest i (by omega) hlt
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho',_⟩
      simp only [ho',step_simps]
      constructor
      · intro j
        unfold lane view
        congr 1
        funext i
        exact (prior i.val (by have := i.isLt; omega)).1 j
      · intro j hj
        unfold view
        congr 1
        funext i
        rw [(prior i.val (by have := i.isLt; omega)).2 j.val hj]
  · exact ⟨rfl,Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ => rfl⟩

/-- The scalar copy of state 6. -/
theorem load_six (m : Matrix 8#usize) :
    core.array.from_fn 25#usize sha3.permute.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 m
      ⦃ s => Keccak.words s = view m 6 ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 25#usize _ _
    (fun i (v : U64) => v = m.val[i]!.val[6]!) ?_)
  · intro out h
    apply ext25 _ _ (by simp [Keccak.words]) (by simp [view])
    intro i hi
    rw [wordsAt _ _ hi, show (view m 6)[i]! = _ from ofFnAt _ _ hi]
    have cell := h i hi
    simp only [Array.getElem!_Nat_eq] at cell
    rw [cell]
    rfl
  intro i hi
  unfold sha3.permute.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
  simp only [sha3.permute.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut]
  simp only [idx _ _ hi, idx _ _ (show (6#usize).val < (8#usize).val by decide), bind_ok]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- The scalar copy of state 7. -/
theorem load_seven (m : Matrix 8#usize) :
    core.array.from_fn 25#usize sha3.permute.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 m
      ⦃ s => Keccak.words s = view m 7 ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 25#usize _ _
    (fun i (v : U64) => v = m.val[i]!.val[7]!) ?_)
  · intro out h
    apply ext25 _ _ (by simp [Keccak.words]) (by simp [view])
    intro i hi
    rw [wordsAt _ _ hi, show (view m 7)[i]! = _ from ofFnAt _ _ hi]
    have cell := h i hi
    simp only [Array.getElem!_Nat_eq] at cell
    rw [cell]
    rfl
  intro i hi
  unfold sha3.permute.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
  simp only [sha3.permute.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut]
  simp only [idx _ _ hi, idx _ _ (show (7#usize).val < (8#usize).val by decide), bind_ok]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- Writing the scalar copy back fills state 6 and leaves the other seven alone. -/
theorem store_six (m : Matrix 8#usize) (s : Array U64 25#usize) :
    sha3.permute_loop2 ⟨0#usize,25#usize⟩ m s ⦃ out =>
      view out 6 = Keccak.words s ∧ ∀ j : Fin 8, j.val ≠ 6 → view out j = view m j ⦄ := by
  unfold sha3.permute_loop2
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Matrix 8#usize) => 25-p.1.start.val)
    (inv := fun p => p.1.end = 25#usize ∧ p.1.start.val ≤ 25 ∧
      (∀ i, i < p.1.start.val → p.2.val[i]!.val[6]! = s.val[i]! ∧
        ∀ j, j ≠ 6 → p.2.val[i]!.val[j]! = m.val[i]!.val[j]!) ∧
      ∀ i, p.1.start.val ≤ i → i < 25 → p.2.val[i]! = m.val[i]!)
  · rintro ⟨it,st⟩ ⟨he,hb,prior,rest⟩
    simp only at *
    unfold sha3.permute_loop2.body
    by_cases more : it.start.val < 25
    · obtain ⟨⟨o,next⟩,get,ho',hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨x,hx⟩
      simp only [bind_ok, bind_tc_ok, Array.index_mut_usize,
        idx _ _ (show it.start.val < (25#usize).val from more),
        upd _ _ _ (show (6#usize).val < (8#usize).val by decide)]
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · intro i hi
        rw [rowAt _ _ _ _ (by omega)]
        split
        · subst i
          constructor
          · rw [setSame _ 6#usize _ 6 rfl (by decide), hx, getElem!_pos s.val it.start.val (by simpa using more)]
          · intro j hj
            rw [setDiff _ _ _ _ (by change 6 ≠ j; omega), rest _ (Nat.le_refl _) more]
        · exact prior i (by omega)
      · intro i hi hlt
        rw [rowAt _ _ _ _ hlt, ite_eq_right (by omega)]
        exact rest i (by omega) hlt
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho',_⟩
      simp only [ho',step_simps]
      constructor
      · apply ext25 _ _ (by simp [view]) (by simp [Keccak.words])
        intro i hi
        rw [wordsAt _ _ hi, show (view st 6)[i]! = _ from ofFnAt _ _ hi]
        exact congrArg (·.bv) (prior i (by omega)).1
      · intro j hj
        unfold view
        congr 1
        funext i
        rw [(prior i.val (by have := i.isLt; omega)).2 j.val hj]
  · exact ⟨rfl,Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ => rfl⟩

/-- Writing the scalar copy back fills state 7 and leaves the other seven alone. -/
theorem store_seven (m : Matrix 8#usize) (s : Array U64 25#usize) :
    sha3.permute_loop5 ⟨0#usize,25#usize⟩ m s ⦃ out =>
      view out 7 = Keccak.words s ∧ ∀ j : Fin 8, j.val ≠ 7 → view out j = view m j ⦄ := by
  unfold sha3.permute_loop5
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Matrix 8#usize) => 25-p.1.start.val)
    (inv := fun p => p.1.end = 25#usize ∧ p.1.start.val ≤ 25 ∧
      (∀ i, i < p.1.start.val → p.2.val[i]!.val[7]! = s.val[i]! ∧
        ∀ j, j ≠ 7 → p.2.val[i]!.val[j]! = m.val[i]!.val[j]!) ∧
      ∀ i, p.1.start.val ≤ i → i < 25 → p.2.val[i]! = m.val[i]!)
  · rintro ⟨it,st⟩ ⟨he,hb,prior,rest⟩
    simp only at *
    unfold sha3.permute_loop5.body
    by_cases more : it.start.val < 25
    · obtain ⟨⟨o,next⟩,get,ho',hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨x,hx⟩
      simp only [bind_ok, bind_tc_ok, Array.index_mut_usize,
        idx _ _ (show it.start.val < (25#usize).val from more),
        upd _ _ _ (show (7#usize).val < (8#usize).val by decide)]
      refine (WP.spec_ok _).mpr ?_
      dsimp only
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · intro i hi
        rw [rowAt _ _ _ _ (by omega)]
        split
        · subst i
          constructor
          · rw [setSame _ 7#usize _ 7 rfl (by decide), hx, getElem!_pos s.val it.start.val (by simpa using more)]
          · intro j hj
            rw [setDiff _ _ _ _ (by change 7 ≠ j; omega), rest _ (Nat.le_refl _) more]
        · exact prior i (by omega)
      · intro i hi hlt
        rw [rowAt _ _ _ _ hlt, ite_eq_right (by omega)]
        exact rest i (by omega) hlt
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho',_⟩
      simp only [ho',step_simps]
      constructor
      · apply ext25 _ _ (by simp [view]) (by simp [Keccak.words])
        intro i hi
        rw [wordsAt _ _ hi, show (view st 7)[i]! = _ from ofFnAt _ _ hi]
        exact congrArg (·.bv) (prior i (by omega)).1
      · intro j hj
        unfold view
        congr 1
        funext i
        rw [(prior i.val (by have := i.isLt; omega)).2 j.val hj]
  · exact ⟨rfl,Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ => rfl⟩
end slhdsa.Kappleperm
