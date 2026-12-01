namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave
noncomputable section
set_option backward.isDefEq.respectTransparency false

structure Started (N : Usize) where
  policy : WorkerSetup.Policy
  draft : WorkerSetup.Draft
  sorted : alloc.vec.Vec shake.slh.parallel.WorkItem
  call : PoolLaunch N

def callerStart {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32) : Result (Option (Started N)) := do
  let entry ← WorkerSetup.prepare N p md tree leaf
  match entry with
  | none => ok none
  | some (policy,draft) =>
    WorkerSetup.sortThen N draft fun sorted => do
      let call ← callerLaunch p md sk seed a r policy draft sorted
      ok (some ⟨policy,draft,sorted,call⟩)

def sourceFinish {N : Usize} (p : params.Params) (r : Array U8 N) : Option (Started N) → Result (Option (alloc.vec.Vec U8))
  | none => ok none
  | some s => match s.policy with
    | .eight => WorkerSetup.return0 p r s.draft s.call
    | .vertical => WorkerSetup.return1 p r s.draft s.call
    | .scalar => WorkerSetup.return2 p r s.draft s.call

private theorem sorted_bind {A B : Type} (N : Usize) (d : WorkerSetup.Draft)
    (k : alloc.vec.Vec shake.slh.parallel.WorkItem → Result A) (finish : A → Result B) :
    (WorkerSetup.sortThen N d k >>= finish)=WorkerSetup.sortThen N d (fun xs => k xs >>= finish) := by
  unfold WorkerSetup.sortThen
  simp only [alloc.vec.Vec.deref_mut,lift,bind_tc_eq,bind_ok]
  exact Aeneas.Std.bind_assoc ..

/-- Factorization at the dispatch point of the entire source signer. Failure,
divergence and the scalar fallback are preserved by the Result bind. -/
theorem signer_factors {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32) :
    shake.slh.parallel.sign p md sk seed a r tree leaf =
      (callerStart p md sk seed a r tree leaf >>= sourceFinish p r) := by
  rw [←WorkerSetup.setup_to_sign,←WorkerSetup.prepare_bind]
  unfold callerStart
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext entry
  cases entry with
  | none => simp only [bind_ok,sourceFinish]
  | some pair =>
    obtain ⟨pol,d⟩ := pair
    change WorkerSetup.sortThen N d _ = (WorkerSetup.sortThen N d _ >>= sourceFinish p r)
    rw [sorted_bind]
    apply congrArg (WorkerSetup.sortThen N d)
    funext sorted
    cases pol <;> simp only [callerLaunch,WorkerSetup.afterSort,bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok,sourceFinish]
    · exact WorkerSetup.caller_launch0 p md sk seed a r d sorted
    · exact WorkerSetup.caller_launch1 p md sk seed a r d sorted
    · exact WorkerSetup.caller_launch2 p md sk seed a r d sorted

def SortPerm (N : Usize) := ∀ (xs out : Slice shake.slh.parallel.WorkItem), core.slice.Slice.sort_unstable_by
  (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N)
  xs () = ok out → out.val.Perm xs.val

theorem started_inputs {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32) (s : Started N)
    (sortPerm : SortPerm N) (ran : callerStart p md sk seed a r tree leaf=ok (some s)) :
    WorkerSetup.prepare N p md tree leaf=ok (some (s.policy,s.draft)) ∧
    s.sorted.val.Perm s.draft.jobs.val ∧ callerLaunch p md sk seed a r s.policy s.draft s.sorted=ok s.call := by
  unfold callerStart at ran
  obtain ⟨entry,built,ret⟩ := WorkerSetup.split_normal _ _ _ ran
  cases entry with
  | none => cases Result.ok_injective ret
  | some pair =>
    obtain ⟨pol,d⟩ := pair
    obtain ⟨sorted,order,launched⟩ := WorkerSetup.sorted_queue N d _ _ (sortPerm d.jobs.slice) ret
    obtain ⟨call,made,ret⟩ := WorkerSetup.split_normal _ _ _ launched
    cases Result.ok_injective ret
    exact ⟨built,order,made⟩

/-- Setup, sorting or allocation failure is propagated before any worker is called. -/
theorem start_failure {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32) (e : Error)
    (start : callerStart p md sk seed a r tree leaf=fail e) :
    shake.slh.parallel.sign p md sk seed a r tree leaf=fail e := by
  rw [signer_factors,start,bind_tc_eq,bind_fail]

theorem start_diverges {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32)
    (start : callerStart p md sk seed a r tree leaf=.div) :
    shake.slh.parallel.sign p md sk seed a r tree leaf=.div := by
  rw [signer_factors,start,bind_tc_eq,bind_div]

theorem caller_fallback {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32) :
    callerStart p md sk seed a r tree leaf=ok none ↔
      ∃ threads, pool.available_threads=ok threads ∧ (threads<2#usize ∨ p.hp=0#u32) := by
  constructor
  · intro start
    unfold callerStart at start
    obtain ⟨entry,built,ret⟩ := WorkerSetup.split_normal _ _ _ start
    cases entry with
    | none => exact WorkerSetup.prepare_report _ _ _ _ _ built
    | some pair =>
      obtain ⟨pol,d⟩ := pair
      unfold WorkerSetup.sortThen at ret
      simp only [alloc.vec.Vec.deref_mut,lift,bind_ok] at ret
      obtain ⟨_,_,ret⟩ := WorkerSetup.split_normal _ _ _ ret
      obtain ⟨_,_,ret⟩ := WorkerSetup.split_normal _ _ _ ret
      cases Result.ok_injective ret
  · rintro ⟨threads,reported,off⟩
    unfold callerStart WorkerSetup.prepare WorkerSetup.throughSetup
    simp only [reported,bind_ok]
    rcases off with low|zero
    · simp [low]
    · rw [zero];split <;> simp

/-- Every normally joined invocation starting at the signer's preparation,
sort, and allocations returns the specified bytes through its selected caller. -/
theorem started_signature {N : Usize} (md : Slice U8) (sk seed r : Array U8 N)
    (a : address.Adrs) (tree : U64) (leaf : U32) (s : Started N)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (below : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (sortPerm : SortPerm N) (start : callerStart (stagedParams specialization.p) md sk seed a r tree leaf=ok (some s))
    (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    (final : Shared N) (out : List (Program (Shared N) Unit))
    (ran : Steps (fresh N) (List.replicate (_root_.slhdsa.ParallelKeygenHost.participants pool s.call.limit.val)
      (capturedCallback s.call)) final out) (normal : ∀ x∈out,x=pure ()) :
    SourceSignature (joinedReadback s.policy specialization.p r s.draft.d s.draft.hp final) md sk seed a r tree leaf := by
  obtain ⟨built,order,made⟩ := started_inputs _ md sk seed a r tree leaf s sortPerm start
  exact launched_signature s.draft md sk seed r a tree leaf s.policy pn domain below digest built s.sorted order
    s.call made pool final out ran normal

/-- Returned outcomes of a sourced invocation. The pool participant count and
closure come from its actual dispatch, and reads use its final shared heap. -/
inductive SignRun {N : Usize} (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (r : Array U8 N) (tree : U64) (leaf : U32) : Option (alloc.vec.Vec U8) → Prop
  | declined (start : callerStart (stagedParams specialization.p) md sk seed a r tree leaf=ok none) :
      SignRun md sk seed a r tree leaf none
  | joined (s : Started N) (start : callerStart (stagedParams specialization.p) md sk seed a r tree leaf=ok (some s))
      (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
      (final : Shared N) (completed : ParallelWorkerPool.Returned pool s.call.limit.val
        (capturedCallback s.call) (fresh N) final)
      (sig : alloc.vec.Vec U8)
      (read : joinedReadback s.policy specialization.p r s.draft.d s.draft.hp final=ok (some sig)) :
      SignRun md sk seed a r tree leaf (some sig)

/-- Realize the caller-selected pool outcome, including a claimed pool with
helpers. Its returned heap supplies both the readback bytes and their FIPS
value. The execution has no supplied schedule, retired workers or output. -/
theorem started_returns_for_pool {N : Usize} (md : Slice U8) (sk seed r : Array U8 N)
    (a : address.Adrs) (tree : U64) (leaf : U32) (s : Started N)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (below : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (sortPerm : SortPerm N) (start : callerStart (stagedParams specialization.p) md sk seed a r tree leaf=ok (some s))
    (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) :
    ∃ final sig, ParallelWorkerPool.Returned pool s.call.limit.val (capturedCallback s.call) (fresh N) final ∧
      joinedReadback s.policy specialization.p r s.draft.d s.draft.hp final=ok (some sig) ∧
      SourceSignature (ok (some sig)) md sk seed a r tree leaf := by
  obtain ⟨built,order,made⟩ := started_inputs _ md sk seed a r tree leaf s sortPerm start
  obtain ⟨⟨final,ran⟩,correct⟩ := launched_executions s.draft md sk seed r a tree leaf s.policy pn domain below digest built
    s.sorted order s.call made pool
  have closed := correct _ _ ran (by simp)
  obtain ⟨sig,read,_⟩ := closed
  exact ⟨final,sig,ParallelWorkerPool.Returned.of_steps ran,read,read ▸ correct _ _ ran (by simp)⟩

theorem started_returns {N : Usize} (md : Slice U8) (sk seed r : Array U8 N)
    (a : address.Adrs) (tree : U64) (leaf : U32) (s : Started N)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (below : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (sortPerm : SortPerm N) (start : callerStart (stagedParams specialization.p) md sk seed a r tree leaf=ok (some s)) :
    ∃ sig, SignRun md sk seed a r tree leaf (some sig) := by
  obtain ⟨final,sig,joined,read,_⟩ := started_returns_for_pool md sk seed r a tree leaf s pn domain below digest sortPerm start ⟨0,false⟩
  exact ⟨sig,.joined s start _ final joined sig read⟩

theorem signRun_spec {N : Usize} (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (r : Array U8 N) (tree : U64) (leaf : U32) (sig : alloc.vec.Vec U8)
    (sortPerm : SortPerm N) (pn : _root_.slhdsa.PN specialization.p N)
    (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a)) (below : leaf.val<2^specialization.p.hp.val)
    (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (execution : SignRun md sk seed a r tree leaf (some sig)) :
    SourceSignature (ok (some sig)) md sk seed a r tree leaf := by
  cases execution with
  | joined s start pool final completed returned read =>
    obtain ⟨out,ran,normal⟩ := completed.callbacks
    rw [←read]
    exact started_signature md sk seed r a tree leaf s pn domain below digest sortPerm start pool final out ran normal

theorem signRun_declined {N : Usize} (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (r : Array U8 N) (tree : U64) (leaf : U32) (execution : SignRun md sk seed a r tree leaf none) :
    ∃ threads, pool.available_threads=ok threads ∧ (threads<2#usize ∨ specialization.p.hp=0#u32) := by
  cases execution with
  | declined start => exact (caller_fallback ..).mp start

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.started_signature
#print axioms NativeSigner.slhdsa.WorkerEffects.signer_factors
#print axioms NativeSigner.slhdsa.WorkerEffects.signRun_spec
#print axioms NativeSigner.slhdsa.WorkerEffects.started_returns

#print axioms NativeSigner.slhdsa.WorkerEffects.started_returns_for_pool
