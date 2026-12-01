namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result

private theorem chain_if {A} (cond : Prop) [Decidable cond] (a b : Result A) (P : A → Prop)
    (yes : cond → Normal a P) (no : ¬cond → Normal b P) : Normal (if cond then a else b) P := by
  by_cases check : cond
  · simpa [check] using yes check
  · simpa [check] using no check

/-- The queue after XMSS subtree and leaf insertion is the very queue
passed to the selected FORS planner. -/
def ForestFrom (N : Usize) (p : params.Params) (policy : Policy) (d : Draft)
    (initial : alloc.vec.Vec shake.slh.parallel.WorkItem) : Prop :=
  let empty := alloc.vec.Vec.new shake.slh.parallel.ForsSplitMeta
  let out := ok (d.jobs,d.fors_split_meta,d.fors_split_count)
  let it := ⟨0#u32,p.k⟩
  let k := UScalar.cast .Usize p.k
  let stepped := ⟨⟨0#usize,k⟩,shake256.parallel.WIDTH⟩
  match policy with
  | .eight => shake.batch.available N=ok true ∧ shake256.parallel.WIDTH=8#usize ∧
      ∃ grouped sub, let lo := core.cmp.impls.OrdU32.min p.a 3#u32
        shake.slh.parallel.sign_loop3 stepped k initial lo=ok grouped ∧
        shake.slh.parallel.sign_loop4 it p.a d.fors_indices grouped d.fors_stride empty 0#usize lo sub=out
  | .vertical => shake.batch.available N=ok true ∧ shake256.parallel.WIDTH≠8#usize ∧
      ∃ sub, let lo := core.cmp.impls.OrdU32.min p.a sub
        shake.slh.parallel.sign_loop6 stepped k p.a d.fors_indices initial empty 0#usize sub lo=out
  | .scalar => ∃ sub, let lo := core.cmp.impls.OrdU32.min p.a sub
        shake.slh.parallel.sign_loop8 it p.a d.fors_indices initial d.fors_stride empty 0#usize sub lo=out

theorem prepared_ticket_chain (N : Usize) (p : params.Params) (md : Slice U8) (tree : U64) (leaf : U32)
    (pol : Policy) (draft : Draft) (built : prepare N p md tree leaf=ok (some (pol,draft))) :
    ∃ cap nodes initial,
      shake.slh.parallel.sign_loop1 ⟨⟨draft.layers1.deref,0⟩,0#usize⟩ p.hp (alloc.vec.Vec.new _)
        (xmssGoal p) (alloc.vec.Vec.with_capacity _ cap) 0#usize=ok (nodes,draft.xmss_meta1,draft.xmss_slot_count) ∧
      shake.slh.parallel.sign_loop2 ⟨0#usize,draft.leaf_pk_count⟩ nodes=ok initial ∧ ForestFrom N p pol draft initial := by
  let P : Option (Policy × Draft) → Prop
    | none => True
    | some (pol,d) => ∃ cap nodes initial,
      shake.slh.parallel.sign_loop1 ⟨⟨d.layers1.deref,0⟩,0#usize⟩ p.hp (alloc.vec.Vec.new _)
        (xmssGoal p) (alloc.vec.Vec.with_capacity _ cap) 0#usize=ok (nodes,d.xmss_meta1,d.xmss_slot_count) ∧
      shake.slh.parallel.sign_loop2 ⟨0#usize,d.leaf_pk_count⟩ nodes=ok initial ∧ ForestFrom N p pol d initial
  have pick : (if p.hp >= 6#u32 then ok 3#u32 else ok 2#u32) = ok (xmssGoal p) := by unfold xmssGoal;split <;> rfl
  have width : shake256.parallel.WIDTH.val≠0 := by decide +kernel
  have run : Normal (prepare N p md tree leaf) P := by
    unfold prepare throughSetup
    simp only [pick,lift,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,core.iter.traits.iterator.Iterator.step_by.trait_default,
      core.iter.traits.iterator.Iterator.step_by.default,width,ite_false,bind_ok]
    repeat' first
      | exact normal_ok _ _ True.intro
      | apply normal_ok; refine ⟨_,_,_,by assumption,by assumption,?_⟩
        first
          | exact ⟨by assumption,by assumption,_,_,by assumption,by assumption⟩
          | exact ⟨by assumption,by assumption,_,by assumption⟩
          | exact ⟨_,by assumption⟩
      | apply chain_if <;> intro cond <;> try subst_vars
      | apply normal_bind; intro v hv; try (guard_hyp v : _ × _ × _; rcases v with ⟨_,_,_⟩)
  exact run _ built

end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.prepared_ticket_chain
