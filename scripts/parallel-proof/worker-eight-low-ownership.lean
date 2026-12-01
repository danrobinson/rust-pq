namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ControlFlow ParallelWorkerHeap
noncomputable section
set_option backward.isDefEq.respectTransparency false

def LowOwners (d : WorkerSetup.Draft) (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) (trees depth : Nat) : Prop :=
  ∀ t<trees,∀ c≤depth, ∃ item∈jobs.val, (Key.forsDirect (t*d.fors_stride.val+c),
    positionField specialization.p d.fors_indices t c)∈positions d item

private theorem batch_low_member (d : WorkerSetup.Draft) (first : U16) (active low : U8) (w : U32)
    (l c : Nat) (lane : l<active.val) (inside : c≤low.val) :
    (Key.forsDirect ((first.val+l)*d.fors_stride.val+c),positionField specialization.p d.fors_indices (first.val+l) c) ∈
      positions d ⟨w,.ForsShakeLow first active low⟩ := by
  simp only [positions,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_singleton]
  cases c with
  | zero => exact Or.inl ⟨l,lane,rfl⟩
  | succ c => exact Or.inr ⟨c,by omega,l,lane,rfl⟩

theorem eight_low_owners (d : WorkerSetup.Draft) (k : Usize) (lo : U32)
    (small : k.val≤35) (depth : lo.val≤14) (width8 : shake256.parallel.WIDTH=8#usize)
    (initial result : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (ran : shake.slh.parallel.sign_loop3 ⟨⟨0#usize,k⟩,shake256.parallel.WIDTH⟩ k initial lo=ok result) :
    LowOwners d result k.val lo.val := by
  unfold shake.slh.parallel.sign_loop3 at ran
  let I := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
  apply WorkerSetup.loop_normal _ (fun q : I × alloc.vec.Vec shake.slh.parallel.WorkItem => k.val-q.1.iter.start.val)
    (fun q => q.1.iter.end=k ∧ q.1.step_by=8#usize ∧ LowOwners d q.2 (min q.1.iter.start.val k.val) lo.val)
    _ _ _ _ _ ran
  · rintro ⟨it,js⟩ ⟨last,width,old⟩ flow step
    dsimp only at last width old step ⊢
    unfold shake.slh.parallel.sign_loop3.body at step
    have pos : 0 < it.step_by.val := by rw [width]; decide
    obtain ⟨⟨opt,next⟩,read,info,ends,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it pos)
    rw [read,bind_ok] at step
    by_cases live : it.iter.start.val < it.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag,lift,bind_ok] at step
      obtain ⟨rem,left,step⟩ := WorkerSetup.split_normal _ _ _ step
      obtain ⟨weight,_,step⟩ := WorkerSetup.split_normal _ _ _ step
      obtain ⟨js1,push,ret⟩ := WorkerSetup.split_normal _ _ _ step
      cases Result.ok_injective ret
      obtain ⟨_,rv⟩ := WorkerSetup.sub_value left
      let active := core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH
      have av : active.val=min rem.val 8 := by
        change (if shake256.parallel.WIDTH<rem then _ else rem).val=_
        rw [width8]; split
        · rename_i lt
          change 8=min rem.val 8
          exact (Nat.min_eq_right (by change 8<rem.val at lt;omega)).symm
        · rename_i ge
          exact (Nat.min_eq_left (by change ¬8<rem.val at ge;omega)).symm
      rw [last] at live
      rw [last,width] at inc
      change next.iter.start.val=min (it.iter.start.val+8) k.val at inc
      have f : (UScalar.cast .U16 it.iter.start).val=it.iter.start.val := by scalar_tac
      have a : (UScalar.cast .U8 active).val=active.val := by scalar_tac
      have z : (UScalar.cast .U8 lo).val=lo.val := by scalar_tac
      refine ⟨⟨ends.trans last,stride.trans width,?_⟩,by dsimp only; rw [inc];omega⟩
      intro t ht c hc
      change t < min next.iter.start.val k.val at ht
      rw [inc] at ht
      rw [WorkerSetup.push_normal _ _ _ push]
      by_cases before : t < it.iter.start.val
      · obtain ⟨i,mem,field⟩ := old t (by omega) c hc
        exact ⟨i,List.mem_append_left _ mem,field⟩
      · refine ⟨_,List.mem_append_right _ (List.mem_singleton_self _),?_⟩
        have field := batch_low_member d (UScalar.cast .U16 it.iter.start) (UScalar.cast .U8 active)
          (UScalar.cast .U8 lo) weight (t-it.iter.start.val) c (by rw [a,av];omega) (by rwa [z])
        rwa [f,show it.iter.start.val+(t-it.iter.start.val)=t by omega] at field
    · simp only [ite_eq_right live] at info
      simp only [info.1] at step
      cases Result.ok_injective step
      rw [last] at live
      rw [Nat.min_eq_right (by omega : k.val ≤ it.iter.start.val)] at old
      exact old
  · exact ⟨rfl,width8,by intro t ht; simp at ht⟩

theorem prepared_eight_low {N : Usize} (d : WorkerSetup.Draft) (md : Slice U8) (tree : U64) (leaf : U32)
    (pn : _root_.slhdsa.PN specialization.p N)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (.eight,d))) :
    ∃ grouped sub, let p := stagedParams specialization.p
      let lo := core.cmp.impls.OrdU32.min p.a 3#u32
      shake.slh.parallel.sign_loop4 ⟨0#u32,p.k⟩ p.a d.fors_indices grouped d.fors_stride
        (alloc.vec.Vec.new _) 0#usize lo sub=ok (d.jobs,d.fors_split_meta,d.fors_split_count) ∧
      LowOwners d grouped p.k.val lo.val := by
  obtain ⟨cap,nodes,initial,_,_,feature,width,grouped,sub,low,high⟩ :=
    WorkerSetup.prepared_ticket_chain N (stagedParams specialization.p) md tree leaf .eight d built
  refine ⟨grouped,sub,high,?_⟩
  have small : (UScalar.cast .Usize specialization.p.k).val≤35 := by simpa using pn.valid.k_le
  have depth : (core.cmp.impls.OrdU32.min specialization.p.a 3#u32).val≤14 := by
    unfold core.cmp.impls.OrdU32.min
    split <;> have h := pn.valid.a_le <;> scalar_tac
  simpa only [stagedParams,U32.cast_Usize_val_eq] using eight_low_owners d _ _ small depth width initial grouped low

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.eight_low_owners
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_eight_low
