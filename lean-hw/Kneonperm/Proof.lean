import Kneonperm.Funs
import Kneon.Top
import Kappleperm.Lanes
open Aeneas Aeneas.Std Result ControlFlow
open Spec.Keccak slhdsa.KeccakRegisters
namespace slhdsa.Kneonperm
open KneonpermRust.shake256.parallel
open Kneon (lane)
open Kappleperm (view idx rowAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- The 24 rounds on one register pair. -/
theorem rounds (a : Regs 2#usize) (keys : Slice U64) :
    neon.permute_active_loop0_loop0 ⟨keys,0⟩ a ⦃ out => ∀ j, lane out j = (keys.val.map (·.bv)).foldl round (lane a j) ⦄ := by
  unfold neon.permute_active_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.slice.iter.Iter U64 × Regs 2#usize) => keys.length-p.1.i)
    (inv := fun p => p.1.slice = keys ∧ p.1.i ≤ keys.length ∧
      ∀ j, lane p.2 j = ((keys.val.take p.1.i).map (·.bv)).foldl round (lane a j))
  · rintro ⟨it,state⟩ ⟨slice,bound,prior⟩
    simp only at slice bound prior ⊢
    unfold neon.permute_active_loop0_loop0.body
    by_cases more : it.i < keys.length
    · let next := {it with i := it.i+1}
      have get : core.slice.iter.IteratorSliceIter.next it = ok (some keys.val[it.i],next) := by
        simp [core.slice.iter.IteratorSliceIter.next,next,slice,more]
      rw [get]
      simp only [bind_ok]
      step with Kneon.round_fips state _ as ⟨out,post⟩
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

/-- Loading a register pair reads two adjacent states. -/
theorem load (m : Matrix 8#usize) (off : Usize) (ho : off.val + 2 ≤ 8) :
    core.array.from_fn 25#usize
      neon.permute_active.closure.Insts.CoreOpsFunctionFnMutTupleUsizeuint64x2_t (m, off)
      ⦃ a => ∀ j : Fin 2, lane a j = view m ⟨off.val + j.val, by omega⟩ ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 25#usize _ _
    (fun i (v : Fin 2 → BitVec 64) => ∀ j : Fin 2, v j = m.val[i]!.val[off.val + j.val]!.bv) ?_)
  · intro out h j
    unfold lane view
    congr 1
    funext i
    simpa only [Array.getElem!_Nat_eq] using h i.val i.isLt j
  intro i hi
  unfold neon.permute_active.closure.Insts.CoreOpsFunctionFnMutTupleUsizeuint64x2_t
  simp only [neon.permute_active.closure.Insts.CoreOpsFunctionFnMutTupleUsizeuint64x2_t.call_mut]
  step as ⟨row,hr⟩
  step as ⟨e,he⟩
  step as ⟨s,hs,hl⟩
  have two : s.length = (2#usize).val := by rw [hl, he]; simp
  simp only [core.array.TryFromArrayCopySlice.try_from, two, ↓reduceDIte, bind_ok,
    core.result.Result.unwrap, KneonpermRust.core.intrinsics.transmute, transmute]
  refine (WP.spec_ok _).mpr ⟨?_, rfl⟩
  intro j
  have hj := j.isLt
  have inRow : off.val + j.val < row.val.length := by simp; omega
  change (Array.from s.val _).val[j.val]!.bv = _
  simp only [Array.from_val]
  rw [hs, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, hr]
  rw [getElem!_pos m.val i.val (by simpa using hi)]
  simp [Array.to_slice]

/-- Storing a register pair writes two adjacent states and leaves the other six alone. -/
theorem store (m : Matrix 8#usize) (off : Usize) (a : Regs 2#usize) (ho : off.val + 2 ≤ 8) :
    neon.permute_active_loop0_loop1 ⟨0#usize,25#usize⟩ m off a ⦃ out =>
      (∀ j : Fin 2, view out ⟨off.val + j.val, by omega⟩ = lane a j) ∧
      ∀ j : Fin 8, (j.val < off.val ∨ off.val + 2 ≤ j.val) → view out j = view m j ⦄ := by
  unfold neon.permute_active_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Matrix 8#usize) => 25-p.1.start.val)
    (inv := fun p => p.1.end = 25#usize ∧ p.1.start.val ≤ 25 ∧
      (∀ i, i < p.1.start.val →
        (∀ j : Fin 2, p.2.val[i]!.val[off.val + j.val]!.bv = a.val[i]! j) ∧
        ∀ j, (j < off.val ∨ off.val + 2 ≤ j) → p.2.val[i]!.val[j]! = m.val[i]!.val[j]!) ∧
      ∀ i, p.1.start.val ≤ i → i < 25 → p.2.val[i]! = m.val[i]!)
  · rintro ⟨it,st⟩ ⟨he,hb,prior,rest⟩
    simp only at *
    unfold neon.permute_active_loop0_loop1.body
    by_cases more : it.start.val < 25
    · obtain ⟨⟨o,next⟩,get,ho',hn,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨v,hv⟩
      simp only [KneonpermRust.core.intrinsics.transmute, transmute, bind_ok,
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

/-- The pair loop permutes the first `2 * pairs` states. -/
theorem pairs (words : Matrix 8#usize) (n : Usize) (hn : n.val ≤ 4) :
    neon.permute_active_loop0 ⟨0#usize, n⟩ words ⦃ out => ∀ j : Fin 8,
      view out j = if j.val < 2 * n.val then permute (view words j) else view words j ⦄ := by
  unfold neon.permute_active_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Matrix 8#usize) => n.val - p.1.start.val)
    (inv := fun p => p.1.end = n ∧ p.1.start.val ≤ n.val ∧ ∀ j : Fin 8,
      view p.2 j = if j.val < 2 * p.1.start.val then permute (view words j) else view words j)
  · rintro ⟨it,st⟩ ⟨he,hb,prior⟩
    simp only at he hb prior ⊢
    unfold neon.permute_active_loop0.body
    by_cases more : it.start.val < n.val
    · obtain ⟨⟨o,next⟩,get,ho',hnext,he'⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [he]; exact more))
      subst o
      rw [get]
      simp only [bind_ok]
      step as ⟨off, hoff⟩
      step with load st off (by scalar_tac) as ⟨a, ha⟩
      simp only [SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
      step with rounds a _ as ⟨r, hr⟩
      step with store st off r (by scalar_tac) as ⟨out, hp, hf⟩
      refine ⟨he'.trans he, by omega, ?_, by omega⟩
      have full : ∀ jj : Fin 2, lane r jj = permute (lane a jj) := by
        intro jj
        have constants : KneonpermRust.shake256.RC.val.map (·.bv) = rc.toList := by
          unfold KneonpermRust.shake256.RC rc; rfl
        rw [hr jj]
        simp only [Slice.from_val]
        change (KneonpermRust.shake256.RC.val.map (·.bv)).foldl round _ = _
        rw [constants]
        rfl
      intro j
      have hj := j.isLt
      by_cases low : j.val < off.val
      · rw [hf j (Or.inl low), prior j, ite_eq_left (by omega), ite_eq_left (by omega)]
      · by_cases high : off.val + 2 ≤ j.val
        · rw [hf j (Or.inr high), prior j, ite_eq_right (by omega), ite_eq_right (by omega)]
        · let jj : Fin 2 := ⟨j.val - off.val, by omega⟩
          have eq : (⟨off.val + jj.val, by omega⟩ : Fin 8) = j := Fin.ext (by simp [jj]; omega)
          have h1 := hp jj
          have h2 := ha jj
          rw [eq] at h1 h2
          rw [ite_eq_left (by omega), h1, full jj, h2, prior j, ite_eq_right (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [he]; exact Nat.not_lt.mp more) as ⟨o,next,ho',_⟩
      simp only [ho',step_simps]
      have last : it.start.val = n.val := by omega
      rw [last] at prior
      exact prior
  · exact ⟨rfl, Nat.zero_le _, fun j => by simp⟩

/-- The eight-way NEON kernel applies Keccak-f[1600] to each of its eight states. -/
theorem permute_fips (words : Matrix 8#usize) :
    neon.permute words ⦃ out => ∀ j, view out j = permute (view words j) ⦄ := by
  unfold neon.permute neon.permute_active
  simp only [KneonpermRust.shake256.parallel.WIDTH, lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have least : (core.cmp.impls.OrdUsize.min 8#usize 8#usize).val = 8 := by
    simp [core.cmp.impls.OrdUsize.min]
  have four : n.val = 4 := by rw [hn, hi, least]
  apply WP.spec_mono (pairs words n (by omega))
  intro out h j
  rw [h j, ite_eq_left (by have := j.isLt; omega)]
end slhdsa.Kneonperm
