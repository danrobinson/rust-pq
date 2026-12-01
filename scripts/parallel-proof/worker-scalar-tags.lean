namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result ControlFlow Lean.Order Aeneas.Data.Coinductive
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

section
unseal Aeneas.Std.Result
private theorem normal_admissible {T : Type} (P : T → Prop) :
    admissible (fun x : Result T => Normal x P) := by
  intro c hc all y returned
  exact all (ok y) (ITree.csup_ret_mem hc returned) y rfl

/-- An invariant of every normal return needs no termination hypothesis. -/
theorem loop_returns {S T : Type} (body : S → Result (ControlFlow S T))
    (inv : S → Prop) (post : T → Prop)
    (step : ∀ s, inv s → Normal (body s) (fun flow => match flow with | .done out => post out | .cont next => inv next)) :
    ∀ s, Normal (loop body s) (fun out => inv s → post out) := by
  apply loop.fixpoint_induct (body := body)
    (motive := fun recurse => ∀ s, Normal (recurse s) (fun out => inv s → post out))
  · exact admissible_pi_apply _ (fun _ => normal_admissible _)
  · intro recurse good s t returned initial
    obtain ⟨flow,action,path⟩ := split_normal _ _ _ returned
    have h := step s initial flow action
    cases flow with
    | done y => exact Result.ok_injective path ▸ h
    | cont next => exact good next _ path h

end

def ScalarKind (item : shake.slh.parallel.WorkItem) : Prop :=
  match item.kind with
  | .ForsShakeLow .. | .ForsShakeDirect .. | .ForsShakeSplit .. => False
  | _ => True

private abbrev ScalarJobs (js : alloc.vec.Vec shake.slh.parallel.WorkItem) := ∀ job∈js.val, ScalarKind job

private theorem scalar_push {js out job}
    (old : ScalarJobs js) (push : alloc.vec.Vec.push js job=ok out) (tag : ScalarKind job) : ScalarJobs out := by
  intro j h
  rw [push_normal _ _ _ push,List.mem_append,List.mem_singleton] at h
  rcases h with h|rfl
  · exact old j h
  · exact tag

private theorem scalar_chunks {it js sub root sp start weight out}
    (ran : shake.slh.parallel.sign_loop8_loop0_loop0 it js sub root sp start weight=ok out)
    (old : ScalarJobs js) : ScalarJobs out := by
  unfold shake.slh.parallel.sign_loop8_loop0_loop0 at ran
  apply loop_returns _ (fun st => ScalarJobs st.2) ScalarJobs _ _ _ ran old
  rintro ⟨it,js⟩ good
  unfold shake.slh.parallel.sign_loop8_loop0_loop0.body
  apply normal_bind; rintro ⟨opt,next⟩ _
  cases opt with
  | none => exact normal_ok _ _ good
  | some c =>
    iterate 5 (apply normal_bind; intro v h)
    apply normal_ok
    exact scalar_push good h True.intro

private theorem scalar_heights {it a js stride ms n sub t idx out}
    (ran : shake.slh.parallel.sign_loop8_loop0 it a js stride ms n sub t idx=ok out)
    (old : ScalarJobs js) : ScalarJobs out.1 := by
  unfold shake.slh.parallel.sign_loop8_loop0 at ran
  apply loop_returns _ (fun st => ScalarJobs st.2.1) (fun st => ScalarJobs st.1) _ _ _ ran old
  rintro ⟨it,js,ms,n⟩ good
  unfold shake.slh.parallel.sign_loop8_loop0.body
  apply normal_bind; rintro ⟨opt,next⟩ _
  cases opt with
  | none => exact normal_ok _ _ good
  | some j =>
    iterate 6 (apply normal_bind; intro v h)
    split
    · iterate 7 (apply normal_bind; intro v h)
      apply normal_ok
      exact scalar_push good h True.intro
    · iterate 5 (apply normal_bind; intro v h)
      apply normal_ok
      exact scalar_chunks (by assumption) good

theorem scalar_forest_tags {it a idx js stride ms n sub lo out}
    (ran : shake.slh.parallel.sign_loop8 it a idx js stride ms n sub lo=ok out)
    (old : ScalarJobs js) : ScalarJobs out.1 := by
  unfold shake.slh.parallel.sign_loop8 at ran
  apply loop_returns _ (fun st => ScalarJobs st.2.1) (fun st => ScalarJobs st.1) _ _ _ ran old
  rintro ⟨it,js,ms,n⟩ good
  unfold shake.slh.parallel.sign_loop8.body
  apply normal_bind; rintro ⟨opt,next⟩ _
  cases opt with
  | none => exact normal_ok _ _ good
  | some t =>
    apply normal_bind;intro i _
    apply normal_bind;intro idx _
    apply normal_bind;intro weight _
    apply normal_bind;intro js1 pushed
    apply normal_bind;rintro ⟨js2,ms1,count⟩ inner
    apply normal_ok
    exact scalar_heights inner (scalar_push good pushed True.intro)

theorem XmssPrefix.scalar_tags {d w js} (prefixOk : XmssPrefix d w js) : ScalarJobs js := by
  intro job mem
  obtain ⟨nodes,shape,queue⟩ := prefixOk.source
  rw [queue,List.mem_append] at mem
  rcases mem with pre|leaf
  · obtain ⟨_,_,_,_,l,x,z,s,kind,_⟩ := shape.origins job pre
    simp [ScalarKind,kind]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp leaf
    exact True.intro

end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.scalar_forest_tags
