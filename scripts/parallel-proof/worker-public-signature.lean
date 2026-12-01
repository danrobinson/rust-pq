namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result
open _root_.slhdsa.ParallelCaller _root_.slhdsa.ParallelCaller.Sh
noncomputable section
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

/-- A driver supplies a normally observed source trace, a failure, or divergence.
Its type admits exactly the physical worker's declined and joined results. -/
abbrev TraceDriver := ∀ {N : Usize} (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (r : Array U8 N) (tree : U64) (leaf : U32), Result {answer // SignRun md sk seed a r tree leaf answer}

@[instance_reducible] def traceWorker (driver : TraceDriver) : Worker ShakeSeed where
  run _ md sk seed a r t l := do
    let out ← driver md sk seed (stagedAddress a) r t l
    ok out.val

private theorem caller_normal {N : Usize} (driver : TraceDriver) (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (run : Worker ShakeSeed → Result (alloc.vec.Vec U8)) (predicate : alloc.vec.Vec U8 → Prop)
    (agree : Agrees (run (traceWorker driver)) (run (totalized (traceWorker driver))))
    (checked : ∀ w : Worker ShakeSeed, WorkerCorrect w (N:=N) specialization.p (_root_.slhdsa.Shake.params specialization.p)
      (fun seed => _root_.slhdsa.bytes seed.val) (fun _ => True) → run w ⦃ sig => predicate sig ⦄)
    {sig} (returned : run (traceWorker driver)=ok sig) : predicate sig := by
  let call := fun md sk seed a r t l result => @SignRun _ N md sk seed (stagedAddress a) r t l result
  apply normal_caller specialization.p pn (traceWorker driver) call _ _ run predicate agree checked returned
  · intro md sk seed a r t l answer _ _ _ _ read
    change (driver md sk seed (stagedAddress a) r t l >>= fun v => ok v.val)=ok answer at read
    obtain ⟨v,_,tail⟩ := WorkerSetup.split_normal _ _ _ read
    exact Result.ok_injective tail ▸ v.property
  · intro md sk seed a r t l sig dim bound domain run
    obtain ⟨actual,call,bytes⟩ := signRun_spec md sk seed (stagedAddress a) r t l sig sorter pn domain bound dim run
    cases Option.some.inj (Result.ok_injective call)
    exact bytes

abbrev sourceInternal (w : Worker ShakeSeed) {N : Usize} (m sk : Slice U8) (rnd : Array U8 N) :=
  @HOST.slhdsa.ParallelCaller.Sh.shake.slh.slh_sign_internal FALLBACK w N specialization.p m sk rnd

abbrev sourceContext (w : Worker ShakeSeed) {N : Usize} (m ctx sk : Slice U8) (rnd : Array U8 N) :=
  @HOST.slhdsa.ParallelCaller.Sh.shake.slh.shake_sign_ctx FALLBACK w N specialization.p m ctx sk rnd

theorem internal_normal {N} (driver : TraceDriver) (pn : _root_.slhdsa.PN specialization.p N) (sorter : SortPerm N)
    (m sk : Slice U8) (rnd : Array U8 N) (ks : sk.length=4*N.val) {out} (ran : sourceInternal (traceWorker driver) m sk rnd=ok out) :
    _root_.slhdsa.bytes out.val=Spec.slhSignInternal (_root_.slhdsa.Shake.params specialization.p)
      (_root_.slhdsa.bytes m.val) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes rnd.val) ∧
    out.length=(_root_.slhdsa.paramsS specialization.p).sigBytes := by
  apply caller_normal driver pn sorter (fun w => sourceInternal w m sk rnd) _ _ _ ran
  · exact signWith_agrees FALLBACK _ _ _ _ m sk rnd
  · intro w proof
    exact @HOST.slhdsa.ParallelCaller.Sh.sign_spec FALLBACK w N specialization.p pn m sk rnd ks
      (FALLBACK_SPEC specialization.p pn) proof

theorem context_normal {N} (driver : TraceDriver) (pn : _root_.slhdsa.PN specialization.p N) (sorter : SortPerm N)
    (m ctx sk : Slice U8) (rnd : Array U8 N) (ks : sk.length=4*N.val) (hc : ctx.length≤255)
    {out} (ran : sourceContext (traceWorker driver) m ctx sk rnd=ok out) :
    _root_.slhdsa.bytes out.val=Spec.slhSignInternal (_root_.slhdsa.Shake.params specialization.p)
      (Spec.withContext (_root_.slhdsa.bytes m.val) (_root_.slhdsa.bytes ctx.val))
        (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes rnd.val) ∧ out.length=(_root_.slhdsa.paramsS specialization.p).sigBytes := by
  apply caller_normal driver pn sorter (fun w => sourceContext w m ctx sk rnd) _ _ _ ran
  · exact signWith_agrees FALLBACK _ _ _ _ m sk rnd
  · intro w proof
    exact @HOST.slhdsa.ParallelCaller.Sh.sign_ctx_spec FALLBACK w N specialization.p pn m ctx sk rnd ks hc
      (FALLBACK_SPEC specialization.p pn) proof

/-- On any normally returned trace, the worker-backed Algorithm 22 signer
handles both its accepted context paths and its context-length rejection. -/
theorem pure_request_normal {N} (driver : TraceDriver) (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (m ctx sk : Slice U8) (rnd : Array U8 N) (ks : sk.length=4*N.val) {out}
    (returned : pureRequest m ctx (fun frame => sourceInternal (traceWorker driver) frame sk rnd)
      (sourceContext (traceWorker driver) m ctx sk rnd)=ok out) :
    out.map (fun sig => _root_.slhdsa.bytes sig.val) = Spec.slhSign (_root_.slhdsa.Shake.params specialization.p)
      (_root_.slhdsa.bytes m.val) (_root_.slhdsa.bytes ctx.val) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes rnd.val) :=
  pureRequest_normal specialization.p pn m ctx sk rnd ks _ _
    (fun frame _ call => (internal_normal driver pn sorter frame sk rnd ks call).1)
    (fun hc _ call => (context_normal driver pn sorter m ctx sk rnd ks hc call).1) returned

/-- Feed the target's generated secret key to the physical signer and its
returned bytes and matching public key directly to the target's verifier. -/
def physicalSession {N : Usize} (driver : TraceDriver) SESSION_CONFIG
    (secret prf seed rnd : Array U8 N) (sk pk m ctx : Slice U8) : Result Bool := do
  let p := specialization.p
  let (sk',pk') ← SESSION_KEYGEN secret prf seed sk pk
  let sig ← pureRequest m ctx (fun frame => sourceInternal (traceWorker driver) frame sk' rnd)
    (sourceContext (traceWorker driver) m ctx sk' rnd)
  match sig with
  | none => ok false
  | some bytes => SESSION_VERIFY m bytes.deref ctx pk'

theorem physical_session_normal {N : Usize} (driver : TraceDriver) SESSION_CONFIG
    (pn : _root_.slhdsa.PN specialization.p N) (sorter : SortPerm N)
    (secret prf seed rnd : Array U8 N) (sk pk m ctx : Slice U8)
    (ks : sk.length=4*N.val) (ps : pk.length=2*N.val) {verdict : Bool}
    (ran : physicalSession driver SESSION_ARGS secret prf seed rnd sk pk m ctx=ok verdict) :
    verdict=decide (ctx.length≤255) := by
  let p := specialization.p
  obtain ⟨⟨sk',pk'⟩,gen,keys,ks',ps'⟩ := _root_.slhdsa.spec_imp_exists
    (SESSION_KEYS secret prf seed sk pk ks ps)
  dsimp only [p] at gen
  unfold physicalSession at ran
  simp only [gen,bind_ok,uncurry] at ran
  obtain ⟨ret,signed,tail⟩ := WorkerSetup.split_normal _ _ _ ran
  have sigBytes := pure_request_normal driver pn sorter m ctx sk' rnd ks' signed
  by_cases hc : ctx.length≤255
  · have valid := _root_.slhdsa.Suite.valid .shake pn
    have length (a : Array U8 N) : (_root_.slhdsa.bytes a.val).length=(_root_.slhdsa.Shake.params p).n := by
      simp only [_root_.slhdsa.bytes_length,Array.property]; exact pn.n.symm
    have good := Spec.keygen_keyOk (_root_.slhdsa.Shake.params p) valid _ _ _ (length secret) (length prf) (length seed)
    rw [←keys] at good
    obtain ⟨expected,someBytes,accept⟩ := Spec.slh_complete (_root_.slhdsa.Shake.params p) valid
      (_root_.slhdsa.bytes m.val) (_root_.slhdsa.bytes ctx.val) (_root_.slhdsa.bytes sk'.val)
      (_root_.slhdsa.bytes rnd.val) (by simpa [_root_.slhdsa.bytes] using hc) good.1
    rw [someBytes] at sigBytes
    cases ret with
    | none => contradiction
    | some sig =>
      obtain ⟨actual,checked,agreement⟩ := _root_.slhdsa.spec_imp_exists
        (SESSION_VERIFY_SPEC m sig.deref ctx pk' ps')
      have byteEq : _root_.slhdsa.bytes sig.val=expected := Option.some.inj sigBytes
      have pkEq : _root_.slhdsa.bytes pk'.val=Spec.skPk (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes sk'.val) := good.2
      rw [_root_.slhdsa.vec_deref_val,byteEq,pkEq,accept] at agreement
      exact (Result.ok_injective (tail.symm.trans checked)).trans (by simpa [hc] using agreement)
  · have long : 255<(_root_.slhdsa.bytes ctx.val).length := by simpa [_root_.slhdsa.bytes] using Nat.lt_of_not_ge hc
    simp [Spec.slhSign,long] at sigBytes
    cases ret <;> simp_all

/-- An oversized context is rejected before the worker runs. This result
requires no sorting contract or successful signing execution. -/
theorem physical_session_rejects {N : Usize} (driver : TraceDriver) SESSION_CONFIG
    (pn : _root_.slhdsa.PN specialization.p N) (secret prf seed rnd : Array U8 N)
    (sk pk m ctx : Slice U8) (ks : sk.length=4*N.val) (ps : pk.length=2*N.val)
    (oversize : 255<ctx.length) :
    physicalSession driver SESSION_ARGS secret prf seed rnd sk pk m ctx=ok false := by
  let p := specialization.p
  obtain ⟨⟨sk',pk'⟩,gen,_⟩ := _root_.slhdsa.spec_imp_exists
    (SESSION_KEYS secret prf seed sk pk ks ps)
  dsimp only [p] at gen
  have reject : Slice.len ctx > 255#usize := by scalar_tac
  simp [physicalSession,gen,pureRequest,reject]

/-- A model witness for completing executions of a fixed pool. Only the
dispatcher prefix can fail to supply a start; the callback execution, join
and readback in the launched branch are constructed below. -/
def PoolAnswer {N : Usize} (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs) (r : Array U8 N)
    (tree : U64) (leaf : U32) : Option (alloc.vec.Vec U8) → Prop
  | none => callerStart (stagedParams specialization.p) md sk seed a r tree leaf=ok none
  | some sig => ∃ s final, callerStart (stagedParams specialization.p) md sk seed a r tree leaf=ok (some s) ∧
      ParallelWorkerPool.Returned pool s.call.limit.val (capturedCallback s.call) (ParallelWorkerRuntime.fresh N) final ∧
      joinedReadback s.policy specialization.p r s.draft.d s.draft.hp final=ok (some sig)

theorem PoolAnswer.run {N : Usize} {pool md sk seed a r tree leaf out}
    (answer : @PoolAnswer _ N pool md sk seed a r tree leaf out) :
    SignRun md sk seed a r tree leaf out := by
  cases out with
  | none => exact .declined answer
  | some sig =>
    obtain ⟨s,final,start,joined,read⟩ := answer
    exact .joined s start pool final joined sig read

noncomputable def completingDriver (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) : TraceDriver := by
  classical
  intro N md sk seed a r tree leaf
  exact if possible : ∃ out,PoolAnswer pool md sk seed a r tree leaf out then
    ok ⟨possible.choose,possible.choose_spec.run⟩ else .div

/-- Termination of the source prefix (CPU query, planning, unstable sort and
allocation), restricted to arguments the public signer can issue. -/
def SetupReturns {N : Usize} := ∀ (md : Slice U8) (sk seed : Array U8 N) (a : _root_.slhdsa.address.Adrs)
    (r : Array U8 N) (t : U64) (l : U32),
    md.length=(_root_.slhdsa.Shake.params specialization.p).mdBytes →
    t.val<2^(specialization.p.h.val-specialization.p.hp.val) → l.val<2^specialization.p.hp.val →
    _root_.slhdsa.adrsS a={{Spec.Adrs.zero with tree:=t.val}.setTypeAndClear Spec.FORS_TREE with keypair:=l.val} →
    ∃ s, callerStart (stagedParams specialization.p) md sk seed (stagedAddress a) r t l=ok s

theorem completing_worker {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (setup : SetupReturns (N:=N)) (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) :
    WorkerCorrect (traceWorker (completingDriver pool)) (N:=N) specialization.p (_root_.slhdsa.Shake.params specialization.p)
      (fun seed => _root_.slhdsa.bytes seed.val) (fun _ => True) := by
  classical
  intro md sk seed a r t l _ dim treeBound leafBound address
  have domain := canonical_domain a t l address
  obtain ⟨s,start⟩ := setup md sk seed a r t l dim treeBound leafBound address
  have possible : ∃ out,PoolAnswer pool md sk seed (stagedAddress a) r t l out := by
    cases s with
    | none => exact ⟨none,start⟩
    | some call =>
      obtain ⟨final,sig,joined,read,_⟩ := started_returns_for_pool md sk seed r (stagedAddress a) t l call
        pn domain leafBound dim sorter start pool
      exact ⟨some sig,call,final,start,joined,read⟩
  have work : (traceWorker (completingDriver pool)).run specialization.p md sk seed a r t l = ok possible.choose := by
    change ((completingDriver pool md sk seed (stagedAddress a) r t l) >>= fun v => ok v.val)=_
    simp [completingDriver,dif_pos possible]
  rw [work]
  simp only [WP.spec_ok]
  cases decision : possible.choose with
  | none => simp
  | some sig =>
    have run := possible.choose_spec.run
    rw [decision] at run
    obtain ⟨actual,call,bytesEq⟩ := signRun_spec md sk seed (stagedAddress a) r t l sig sorter pn domain leafBound dim run
    cases Option.some.inj (Result.ok_injective call)
    have valid := _root_.slhdsa.Suite.valid .shake pn
    obtain ⟨_,fips,value⟩ := _root_.ParallelFused.Slots.constructed (_root_.slhdsa.Shake.params specialization.p) valid
      (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes seed.val)
      (_root_.slhdsa.adrsS a) (_root_.slhdsa.bytes r.val) t.val l.val 1 leafBound (by decide)
    simp only
    rw [←value.trans bytesEq.symm]
    exact fips

/-- For an arbitrary choice of signer pool, produce a complete keygen,
sign and verify session. Only normal execution of the dispatcher's prefix is
assumed. Its worker schedule and normally returned signature are constructed. -/
theorem physical_session_exists {N : Usize} SESSION_CONFIG
    (pn : _root_.slhdsa.PN specialization.p N) (sorter : SortPerm N) (setup : SetupReturns (N:=N))
    (signPool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    (secret prf seed rnd : Array U8 N) (sk pk m ctx : Slice U8)
    (ks : sk.length=4*N.val) (ps : pk.length=2*N.val) :
    physicalSession (completingDriver signPool) SESSION_ARGS secret prf seed rnd sk pk m ctx=ok (decide (ctx.length≤255)) := by
  let p := specialization.p
  let driver : TraceDriver := completingDriver signPool
  obtain ⟨⟨sk',pk'⟩,gen,_,ks',ps'⟩ := _root_.slhdsa.spec_imp_exists
    (SESSION_KEYS secret prf seed sk pk ks ps)
  dsimp only [p] at gen
  by_cases hc : ctx.length≤255
  · have checked := completing_worker pn sorter setup signPool
    have canSign : ∃ out, pureRequest m ctx (fun frame => sourceInternal (traceWorker driver) frame sk' rnd)
          (sourceContext (traceWorker driver) m ctx sk' rnd)=ok out := by
      unfold pureRequest
      have live : ¬ Slice.len ctx > 255#usize := by scalar_tac
      simp only [live,ite_false]
      by_cases nonempty : m.length≠0
      · simp only [Aeneas.Std.core.slice.Slice.is_empty,nonempty,decide_false,bind_ok,Bool.false_eq_true,ite_false]
        obtain ⟨sig,call,_⟩ := _root_.slhdsa.spec_imp_exists
          (@HOST.slhdsa.ParallelCaller.Sh.sign_ctx_spec FALLBACK (traceWorker driver) N p pn m ctx sk' rnd ks' hc
            (FALLBACK_SPEC p pn) checked)
        change sourceContext (traceWorker driver) m ctx sk' rnd = ok sig at call
        exact ⟨some sig,by simp only [call,bind_ok]⟩
      · have zero : m.length=0 := by simpa using nonempty
        simp only [Aeneas.Std.core.slice.Slice.is_empty,zero,decide_true,bind_ok,ite_true]
        have room : m.length+257≤Usize.max := by rw [zero];scalar_tac
        obtain ⟨framed,frame,_⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.Shake.with_context_spec m ctx hc room)
        obtain ⟨sig,call,_⟩ := _root_.slhdsa.spec_imp_exists
          (@HOST.slhdsa.ParallelCaller.Sh.sign_spec FALLBACK (traceWorker driver) N p pn framed.deref sk' rnd ks'
            (FALLBACK_SPEC p pn) checked)
        refine ⟨some sig,?_⟩
        change sourceInternal (traceWorker driver) framed.deref sk' rnd = ok sig at call
        change _root_.ShakeoptSeg.shake.slh.with_context m ctx = ok framed at frame
        simp only [frame,bind_ok,call]
    obtain ⟨out,signed⟩ := canSign
    have finishes : ∃ verdict,physicalSession driver SESSION_ARGS secret prf seed rnd sk pk m ctx=ok verdict := by
      unfold physicalSession
      simp only [gen,bind_ok,uncurry,signed]
      cases out with
      | none => exact ⟨false,rfl⟩
      | some sig =>
        obtain ⟨v,run,_⟩ := _root_.slhdsa.spec_imp_exists (SESSION_VERIFY_SPEC m sig.deref ctx pk' ps')
        exact ⟨v,run⟩
    obtain ⟨verdict,run⟩ := finishes
    exact run.trans (congrArg ok (physical_session_normal driver SESSION_ARGS pn sorter secret prf seed rnd sk pk m ctx ks ps run))
  · simpa [hc] using physical_session_rejects driver SESSION_ARGS pn secret prf seed rnd sk pk m ctx ks ps (Nat.lt_of_not_ge hc)

/-- Primitive constructor return contracts for the standard library objects
allocated by the dispatcher. Element indices and collection termination are
derived from the generated loops. -/
structure ConstructorsReturn (N : Usize) : Prop where
  nodeCell : ∃ x,std.sync.once_lock.OnceLock.new (Array U8 N)=ok x
  byteVecCell : ∃ x,std.sync.once_lock.OnceLock.new (alloc.vec.Vec U8)=ok x
  nodeVecCell : ∃ x,std.sync.once_lock.OnceLock.new (alloc.vec.Vec (Array U8 N))=ok x
  counter : ∃ x,core.sync.atomic.AtomicUsizeAlign8Usize.new 0#usize=ok x
  phase : ∃ x,core.sync.atomic.AtomicU8Align1U8.new shake.slh.parallel.PHASE1_RUNNING=ok x
  lock : ∃ x,std.sync.poison.mutex.Mutex.new ()=ok x
  cv : ∃ x,std.sync.poison.condvar.Condvar.new=ok x

theorem launch_returns {N : Usize} (constructors : ConstructorsReturn N) (p : params.Params) (md : Slice U8)
    (sk seed rnd : Array U8 N) (a : address.Adrs) (pol : WorkerSetup.Policy)
    (draft : WorkerSetup.Draft) (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (direct : Usize) (product : draft.k*draft.fors_stride=ok direct) :
    ∃ call, callerLaunch p md sk seed a rnd pol draft sorted=ok call := by
  obtain ⟨cell,newCell⟩ := constructors.nodeCell
  obtain ⟨vecCell,newVec⟩ := constructors.byteVecCell
  obtain ⟨nodes,newNodes⟩ := constructors.nodeVecCell
  obtain ⟨ctr,newCounter⟩ := constructors.counter
  obtain ⟨phase,newPhase⟩ := constructors.phase
  obtain ⟨lock,newLock⟩ := constructors.lock
  obtain ⟨cv,newCv⟩ := constructors.cv
  have table {T : Type} (f : core.ops.function.FnMut Unit Usize T)
      (value : T) (made : ∀ i, f.call_mut () i=ok (value,())) (len : Usize) :=
    _root_.ParallelWorkerIterators.allocationReturns
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (Aeneas.Std.core.iter.traits.iterator.IteratorRange Aeneas.Std.core.iter.range.StepUsize) f)
      f rfl len (fun i _ => ⟨value,made i⟩)
  ALLOCATION_TABLES
  cases pol <;> unfold callerLaunch WorkerSetup.launch0 WorkerSetup.launch1 WorkerSetup.launch2 <;>
    simp only [core.iter.traits.iterator.Iterator.map.default,_root_.ParallelWorkerIterators.mapped,bind_ok,
      product,xmss_slots,leaf_pks,fors_direct,fors_split,wots_sigs,
      shake.slh.parallel.alloc_phase1_next,shake.slh.parallel.alloc_phase1_done,shake.slh.parallel.alloc_phase2_next,
      shake.slh.parallel.alloc_sig_fors_cell,shake.slh.parallel.alloc_xmss_auth_cell,shake.slh.parallel.alloc_roots_cell,
      newCounter,newPhase,newLock,newCv,newVec,newNodes,lift] <;> exact ⟨_,rfl⟩

/-- The only vector sort used by the source prefix returns a slice. -/
def SortReturns (N : Usize) := ∀ xs : Slice shake.slh.parallel.WorkItem, ∃ out,
  core.slice.Slice.sort_unstable_by
    (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N)
    xs () = ok out

theorem start_of_prepare {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortReturns N) (constructors : ConstructorsReturn N)
    (md : Slice U8) (sk seed rnd : Array U8 N) (a : address.Adrs) (tree : U64) (leaf : U32)
    (prepared : ∃ entry, WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok entry) :
    ∃ s, callerStart (stagedParams specialization.p) md sk seed a rnd tree leaf=ok s := by
  obtain ⟨entry,built⟩ := prepared
  unfold callerStart
  rw [built]
  cases entry with
  | none => exact ⟨none,by simp only [bind_tc_eq,bind_ok]⟩
  | some pair =>
    obtain ⟨pol,draft⟩ := pair
    let p := stagedParams specialization.p
    have hk := (WorkerSetup.prepared_inputs p pn.valid.hp_le md tree leaf pol draft built).2.2.2.2
    have positive : 0<p.d.val := by have h : 2≤p.d.val := pn.valid.d_ge; omega
    have stride := (WorkerSetup.prepared_dimensions p positive pn.valid.a_le md tree leaf pol draft built).2
    have kb : draft.k.val≤35 := by rw [hk]; simpa [p,stagedParams] using pn.valid.k_le
    have ab : p.a.val≤14 := pn.valid.a_le
    have bound := Nat.mul_le_mul kb (show draft.fors_stride.val≤15 by omega)
    obtain ⟨direct,product,_⟩ := _root_.slhdsa.spec_imp_exists
      (UScalar.mul_spec (x:=draft.k) (y:=draft.fors_stride) (by scalar_tac))
    obtain ⟨sorted,order⟩ := sorter draft.jobs.slice
    obtain ⟨call,run⟩ := launch_returns constructors p md sk seed rnd a pol draft ⟨sorted⟩ direct product
    refine ⟨some ⟨pol,draft,⟨sorted⟩,call⟩,?_⟩
    simp only [bind_tc_eq,bind_ok,WorkerSetup.sortThen,alloc.vec.Vec.deref_mut,lift]
    change (core.slice.Slice.sort_unstable_by _ draft.jobs.slice () >>= fun sorted => do
      let call ← callerLaunch p md sk seed a rnd pol draft ⟨sorted⟩
      ok (some (⟨pol,draft,⟨sorted⟩,call⟩ : Started N)))=_
    rw [order]
    simp only [bind_tc_eq,bind_ok]
    rw [run]
    simp only [bind_tc_eq,bind_ok]

/-- Only planning is required to terminate on the public signer's reachable inputs. -/
def PlannerReturns (N : Usize) := ∀ (md : Slice U8) (t : U64) (l : U32),
  md.length=(_root_.slhdsa.Shake.params specialization.p).mdBytes →
  t.val<2^(specialization.p.h.val-specialization.p.hp.val) → l.val<2^specialization.p.hp.val →
  ∃ entry, WorkerSetup.prepare N (stagedParams specialization.p) md t l=ok entry

theorem setup_of_planner {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortReturns N) (constructors : ConstructorsReturn N) (planner : PlannerReturns N) :
    SetupReturns (N:=N) := by
  intro md sk seed a r t l dim treeBound leafBound _
  exact start_of_prepare pn sorter constructors md sk seed r (stagedAddress a) t l
    (planner md t l dim treeBound leafBound)

/-- A machine reporting fewer than two threads goes straight to the fallback.
This proof requires no assumptions about sorting or worker allocation. -/
theorem setup_single_thread {N : Usize} {threads : Usize}
    (query : pool.available_threads=ok threads) (few : threads<2#usize) : SetupReturns (N:=N) := by
  intro md sk seed a r t l _ _ _ _
  exact ⟨none,by simp only [callerStart,WorkerSetup.prepare,WorkerSetup.throughSetup,query,bind_tc_eq,bind_ok,few,ite_true]⟩

private theorem completing_internal {N} (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (setup : SetupReturns (N:=N)) (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    (sk : Slice U8) (rnd : Array U8 N) (ks : sk.length=4*N.val) :
    (fun m => sourceInternal (traceWorker (completingDriver pool)) m sk rnd) =
    (fun m => _root_.PrehashDigestRust.shake.slh.slh_sign_internal (_root_.PhysicalPrehash.packed specialization.p) m sk rnd) := by
  funext m
  obtain ⟨v,ran,value,_⟩ := _root_.slhdsa.spec_imp_exists
    (@HOST.slhdsa.ParallelCaller.Sh.sign_spec FALLBACK (traceWorker (completingDriver pool)) N specialization.p pn m sk rnd ks
      (FALLBACK_SPEC specialization.p pn) (completing_worker pn sorter setup pool))
  obtain ⟨w,refRun,refValue,_⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.Shake.slh_sign_internal_all_lengths specialization.p pn m sk rnd ks)
  exact ran.trans ((congrArg ok (same_bytes (value.trans refValue.symm))).trans refRun.symm)

theorem prehashed_request_exists {N} (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (setup : SetupReturns (N:=N)) (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    (d ctx sk : Slice U8) (ph : _root_.PrehashDigestRust.prehash.PreHash) (rnd : Array U8 N) (ks : sk.length=4*N.val) :
    ∃ out, _root_.PhysicalPrehash.prehashedRequest d ctx ph
      (fun s => sourceInternal (traceWorker (completingDriver pool)) s sk rnd)=ok out ∧
      out.map (fun sig => _root_.slhdsa.bytes sig.val) = Spec.PreHash.hashSlhSignPrehashed
        (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes d.val) (_root_.slhdsa.bytes ctx.val)
        (_root_.slhdsa.prehash.digest.preHashS ph) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes rnd.val) := by
  rw [completing_internal pn sorter setup pool sk rnd ks,
    _root_.PhysicalPrehash.prehashed_source (_root_.PhysicalPrehash.packed specialization.p) d ctx sk ph rnd]
  exact _root_.slhdsa.spec_imp_exists (_root_.slhdsa.prehash.digest.hash_slh_sign_prehashed_spec
    .Shake (_root_.PhysicalPrehash.packed specialization.p) pn d ctx ph sk rnd ks)

theorem hashed_request_exists {N} (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (setup : SetupReturns (N:=N)) (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    (m ctx sk : Slice U8) (ph : _root_.PrehashDigestRust.prehash.PreHash) (rnd : Array U8 N) (ks : sk.length=4*N.val)
    (room : _root_.slhdsa.prehash.digest.HashRoom ph m.length) :
    ∃ out, _root_.PhysicalPrehash.hashRequest m ctx ph
      (fun s => sourceInternal (traceWorker (completingDriver pool)) s sk rnd)=ok out ∧
      out.map (fun sig => _root_.slhdsa.bytes sig.val) = Spec.PreHash.hashSlhSign
        (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes m.val) (_root_.slhdsa.bytes ctx.val)
        (_root_.slhdsa.prehash.digest.preHashS ph) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes rnd.val) := by
  rw [completing_internal pn sorter setup pool sk rnd ks,
    _root_.PhysicalPrehash.hash_source (_root_.PhysicalPrehash.packed specialization.p) m ctx sk ph rnd]
  exact _root_.slhdsa.spec_imp_exists (_root_.slhdsa.prehash.digest.hash_slh_sign_spec
    .Shake (_root_.PhysicalPrehash.packed specialization.p) pn m ctx ph sk rnd ks room)

/-- The returned worker-backed signature is passed to the extracted prehash
verifier with the public key from this host's key generator. -/
def physicalHashSession {N : Usize} (driver : TraceDriver) SESSION_CONFIG (suppliedDigest : Bool)
    (secret prf seed rnd : Array U8 N) (sk pk input ctx : Slice U8) (ph : _root_.PrehashDigestRust.prehash.PreHash) :
    Result Bool := do
  let p := specialization.p
  let (sk',pk') ← SESSION_KEYGEN secret prf seed sk pk
  let sign := fun msg => sourceInternal (traceWorker driver) msg sk' rnd
  let sig ← (if suppliedDigest then _root_.PhysicalPrehash.prehashedRequest input ctx ph sign
    else _root_.PhysicalPrehash.hashRequest input ctx ph sign)
  match sig with
  | none => ok false
  | some v =>
    if suppliedDigest then
      _root_.PrehashDigestRust.prehash.hash_slh_verify_prehashed N .Shake (_root_.PhysicalPrehash.packed p) input v.deref ctx ph pk'
    else _root_.PrehashDigestRust.prehash.hash_slh_verify N .Shake (_root_.PhysicalPrehash.packed p) input v.deref ctx ph pk'

theorem physical_hash_session {N : Usize} SESSION_CONFIG (suppliedDigest : Bool)
    (pn : _root_.slhdsa.PN specialization.p N) (sorter : SortPerm N) (setup : SetupReturns (N:=N))
    (signPool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) (secret prf seed rnd : Array U8 N)
    (sk pk input ctx : Slice U8) (ph : _root_.PrehashDigestRust.prehash.PreHash)
    (ks : sk.length=4*N.val) (ps : pk.length=2*N.val)
    (room : suppliedDigest=false → _root_.slhdsa.prehash.digest.HashRoom ph input.length) :
    physicalHashSession (completingDriver signPool) SESSION_ARGS suppliedDigest secret prf seed rnd sk pk input ctx ph =
      ok (decide (ctx.length≤255 ∧ (suppliedDigest=true → input.length=(_root_.slhdsa.prehash.digest.preHashS ph).digestLen))) := by
  let p := specialization.p
  let P := _root_.slhdsa.Shake.params p
  let packed := _root_.PhysicalPrehash.packed p
  let alg := _root_.slhdsa.prehash.digest.preHashS ph
  obtain ⟨⟨sk',pk'⟩,gen,keys,ks',ps'⟩ := _root_.slhdsa.spec_imp_exists (SESSION_KEYS secret prf seed sk pk ks ps)
  dsimp only [p] at gen
  have valid := _root_.slhdsa.Suite.valid .shake pn
  have length (a : Array U8 N) : (_root_.slhdsa.bytes a.val).length=P.n := by
    simp only [_root_.slhdsa.bytes_length,Array.property]; exact pn.n.symm
  have good := Spec.keygen_keyOk P valid _ _ _ (length secret) (length prf) (length seed)
  rw [←keys] at good
  unfold physicalHashSession
  simp only [gen,bind_tc_eq,bind_ok,uncurry]
  cases suppliedDigest with
  | false =>
    obtain ⟨out,signed,bytes⟩ := hashed_request_exists pn sorter setup signPool input ctx sk' ph rnd ks' (room rfl)
    simp only [Bool.false_eq_true,ite_false,signed,bind_tc_eq,bind_ok,false_implies,true_and,and_true]
    by_cases hc : ctx.length≤255
    · obtain ⟨v,sign,check⟩ := Spec.PreHash.hashSlh_complete P valid (_root_.slhdsa.bytes input.val) (_root_.slhdsa.bytes ctx.val) (_root_.slhdsa.bytes sk'.val) (_root_.slhdsa.bytes rnd.val) alg
        (by simpa using hc) good.1
      rw [sign] at bytes
      cases out with
      | none => contradiction
      | some sig =>
        obtain ⟨b,verify,value⟩ := _root_.slhdsa.spec_imp_exists
          (_root_.slhdsa.prehash.digest.hash_slh_verify_spec N .Shake packed pn input sig.deref ctx ph pk' ps' (room rfl))
        simp only
        rw [verify]
        change b=Spec.PreHash.hashSlhVerify P _ _ _ alg _ at value
        have sigBytes : _root_.slhdsa.bytes sig.val=v := Option.some.inj bytes
        have pkBytes : _root_.slhdsa.bytes pk'.val=Spec.skPk P (_root_.slhdsa.bytes sk'.val) := good.2
        rw [_root_.slhdsa.vec_deref_val,sigBytes,pkBytes,check] at value
        simp [value,hc]
    · have reject := Spec.PreHash.hashSlhSign_ctx_gt_255 P (_root_.slhdsa.bytes input.val)
        (_root_.slhdsa.bytes ctx.val) (_root_.slhdsa.bytes sk'.val) (_root_.slhdsa.bytes rnd.val) alg (by simpa using Nat.lt_of_not_ge hc)
      rw [reject] at bytes
      cases out <;> simp_all
  | true =>
    obtain ⟨out,signed,bytes⟩ := prehashed_request_exists pn sorter setup signPool input ctx sk' ph rnd ks'
    simp only [ite_true,signed,bind_tc_eq,bind_ok,true_implies]
    by_cases okInput : ctx.length≤255 ∧ input.length=alg.digestLen
    · obtain ⟨v,sign,check⟩ := Spec.PreHash.hashSlh_complete_prehashed P valid (_root_.slhdsa.bytes input.val) (_root_.slhdsa.bytes ctx.val) (_root_.slhdsa.bytes sk'.val) (_root_.slhdsa.bytes rnd.val) alg
        (by simpa using okInput.1) (by simpa using okInput.2) good.1
      rw [sign] at bytes
      cases out with
      | none => contradiction
      | some sig =>
        obtain ⟨b,verify,value⟩ := _root_.slhdsa.spec_imp_exists
          (_root_.slhdsa.prehash.digest.hash_slh_verify_prehashed_spec N .Shake packed pn input sig.deref ctx ph pk' ps')
        simp only
        rw [verify]
        change b=Spec.PreHash.hashSlhVerifyPrehashed P _ _ _ alg _ at value
        have sigBytes : _root_.slhdsa.bytes sig.val=v := Option.some.inj bytes
        have pkBytes : _root_.slhdsa.bytes pk'.val=Spec.skPk P (_root_.slhdsa.bytes sk'.val) := good.2
        rw [_root_.slhdsa.vec_deref_val,sigBytes,pkBytes,check] at value
        change ok b=ok (decide (ctx.length≤255 ∧ input.length=alg.digestLen))
        simp [value,okInput]
    · have bad : 255<ctx.length ∨ input.length≠alg.digestLen := by omega
      simp [Spec.PreHash.hashSlhSignPrehashed,_root_.slhdsa.bytes_length,←show alg=_root_.slhdsa.prehash.digest.preHashS ph from rfl,bad] at bytes
      cases out <;> simp_all [alg]

XMSS_PLAN_TOTAL
FORS_PLAN_TOTAL
GROUP_PLAN_TOTAL

/-- Contracts of the opaque Rust runtime entries used by the extracted
dispatcher. No planner or worker termination premise is needed. -/
structure RuntimeContracts (N : Usize) : Prop where
  threads : ∃ n,pool.available_threads=ok n
  sortReturns : SortReturns N
  permutation : SortPerm N
  constructors : ConstructorsReturn N

private theorem RuntimeContracts.setup {N : Usize} (runtime : RuntimeContracts N)
    (pn : _root_.slhdsa.PN specialization.p N) : SetupReturns (N:=N) := by
  obtain ⟨n,query⟩ := runtime.threads
  exact setup_returns pn query runtime.sortReturns runtime.constructors

theorem pure_session_of_runtime {N : Usize} SESSION_CONFIG
    (pn : _root_.slhdsa.PN specialization.p N) (runtime : RuntimeContracts N)
    (signPool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) (secret prf seed rnd : Array U8 N)
    (sk pk m ctx : Slice U8) (ks : sk.length=4*N.val) (ps : pk.length=2*N.val) :
    physicalSession (completingDriver signPool) SESSION_ARGS secret prf seed rnd sk pk m ctx=ok (decide (ctx.length≤255)) :=
  physical_session_exists SESSION_ARGS pn runtime.permutation (runtime.setup pn) signPool secret prf seed rnd sk pk m ctx ks ps

theorem hash_session_of_runtime {N : Usize} SESSION_CONFIG (suppliedDigest : Bool)
    (pn : _root_.slhdsa.PN specialization.p N) (runtime : RuntimeContracts N)
    (signPool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) (secret prf seed rnd : Array U8 N)
    (sk pk input ctx : Slice U8) (ph : _root_.PrehashDigestRust.prehash.PreHash)
    (ks : sk.length=4*N.val) (ps : pk.length=2*N.val)
    (room : suppliedDigest=false → _root_.slhdsa.prehash.digest.HashRoom ph input.length) :
    physicalHashSession (completingDriver signPool) SESSION_ARGS suppliedDigest secret prf seed rnd sk pk input ctx ph =
      ok (decide (ctx.length≤255 ∧ (suppliedDigest=true → input.length=(_root_.slhdsa.prehash.digest.preHashS ph).digestLen))) :=
  physical_hash_session SESSION_ARGS suppliedDigest pn runtime.permutation (runtime.setup pn) signPool
    secret prf seed rnd sk pk input ctx ph ks ps room

def modeRequest {N : Usize} (deterministic : Bool) (sk : Slice U8) (supplied : Array U8 N)
    (sign : Array U8 N → Result (Option (alloc.vec.Vec U8))) :=
  (if deterministic then _root_.slhdsa.util.block N sk 2#usize else ok supplied) >>= sign

theorem modeRequest_source {N : Usize} (p : _root_.slhdsa.params.Params) (deterministic : Bool)
    (m ctx sk : Slice U8) (supplied : Array U8 N) :
    modeRequest deterministic sk supplied (_root_.slhdsa.shake.slh.slh_sign p m ctx sk) =
      (if deterministic then _root_.slhdsa.shake.api.sign_deterministic N p m ctx sk
       else _root_.slhdsa.shake.api.sign p m ctx sk supplied) := by
  cases deterministic <;> simp only [modeRequest,Bool.false_eq_true,ite_false,ite_true,bind_tc_eq,bind_ok] <;> rfl

/-- Preserve the actual returned buffers and signature, including the block
read from the generated secret key by the deterministic Rust API. -/
def publicModeSession {N : Usize} (driver : TraceDriver) SESSION_CONFIG (deterministic : Bool)
    (secret prf seed supplied : Array U8 N) (sk pk m ctx : Slice U8) :
    Result (Slice U8 × Slice U8 × Option (alloc.vec.Vec U8) × Bool) := do
  let p := specialization.p
  let (sk',pk') ← SESSION_KEYGEN secret prf seed sk pk
  let sig ← modeRequest deterministic sk' supplied fun rnd =>
    pureRequest m ctx (fun frame => sourceInternal (traceWorker driver) frame sk' rnd)
      (sourceContext (traceWorker driver) m ctx sk' rnd)
  let verdict ← match sig with
    | none => ok false
    | some v => SESSION_VERIFY m v.deref ctx pk'
  ok (sk',pk',sig,verdict)

theorem public_mode_session_of_runtime {N : Usize} SESSION_CONFIG (deterministic : Bool)
    (pn : _root_.slhdsa.PN specialization.p N) (runtime : RuntimeContracts N)
    (signPool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) (secret prf seed supplied : Array U8 N)
    (sk pk m ctx : Slice U8) (ks : sk.length=4*N.val) (ps : pk.length=2*N.val) :
    let P := _root_.slhdsa.Shake.params specialization.p
    ∃ sk' pk' sig verdict,
      publicModeSession (completingDriver signPool) SESSION_ARGS deterministic secret prf seed supplied sk pk m ctx =
        ok (sk',pk',sig,verdict) ∧
      (_root_.slhdsa.bytes sk'.val,_root_.slhdsa.bytes pk'.val)=Spec.slhKeygenInternal P
        (_root_.slhdsa.bytes secret.val) (_root_.slhdsa.bytes prf.val) (_root_.slhdsa.bytes seed.val) ∧
      sig.map (fun v => _root_.slhdsa.bytes v.val)=Spec.slhSign P (_root_.slhdsa.bytes m.val)
        (_root_.slhdsa.bytes ctx.val) (_root_.slhdsa.bytes sk'.val)
        (if deterministic then Spec.block P (_root_.slhdsa.bytes sk'.val) 2 else _root_.slhdsa.bytes supplied.val) ∧
      verdict=decide (ctx.length≤255) := by
  let p := specialization.p
  let P := _root_.slhdsa.Shake.params p
  let driver : TraceDriver := completingDriver signPool
  obtain ⟨⟨sk',pk'⟩,gen,keys,ks',_⟩ := _root_.slhdsa.spec_imp_exists
    (SESSION_KEYS secret prf seed sk pk ks ps)
  dsimp only [p] at gen
  obtain ⟨block,read,data⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.block_spec N sk' 2#usize (by scalar_tac))
  let rnd := if deterministic then block else supplied
  have rndRun : (if deterministic then _root_.slhdsa.util.block N sk' 2#usize else ok supplied)=ok rnd := by
    cases deterministic <;> simp [rnd,read]
  have blockValue : _root_.slhdsa.bytes block.val=Spec.block P (_root_.slhdsa.bytes sk'.val) 2 := by
    have n : P.n=N.val := pn.n
    simp only [data,Spec.block,n,_root_.slhdsa.bytes,List.map_take,List.map_drop]
    rfl
  have run := pure_session_of_runtime SESSION_ARGS pn runtime signPool secret prf seed rnd sk pk m ctx ks ps
  unfold physicalSession at run
  simp only [gen,bind_ok,uncurry] at run
  obtain ⟨sig,signed,verified⟩ := WorkerSetup.split_normal _ _ _ run
  have exactBytes := pure_request_normal driver pn runtime.permutation m ctx sk' rnd ks' signed
  refine ⟨sk',pk',sig,decide (ctx.length≤255),?_,keys,?_,rfl⟩
  · unfold publicModeSession
    simp only [gen,modeRequest,rndRun,bind_tc_eq,bind_ok,uncurry,signed,verified]
  · cases deterministic <;> simpa [rnd,blockValue] using exactBytes

/-- Compare the complete worker-backed session to the pinned RustCrypto
caller and SHAKE provider for the same seeds, message and randomness mode. -/
theorem peer_session_of_runtime {N : Usize} SESSION_CONFIG (deterministic : Bool)
    (impl : _root_.PeerShake.Backend.Implementation)
    (pn : _root_.slhdsa.PN specialization.p N) (runtime : RuntimeContracts N)
    (signPool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome) (secret prf seed supplied : Array U8 N)
    (sk pk m ctx : Slice U8) (ks : sk.length=4*N.val) (ps : pk.length=2*N.val) :
    ∃ sk' pk' sig verdict,
      publicModeSession (completingDriver signPool) SESSION_ARGS deterministic secret prf seed supplied sk pk m ctx =
        ok (sk',pk',sig,verdict) ∧
      (_root_.slhdsa.bytes sk'.val,_root_.slhdsa.bytes pk'.val,sig.map (fun v => _root_.slhdsa.bytes v.val),verdict)=
        _root_.slhdsa.PeerCall.shakeSession impl (_root_.slhdsa.Shake.params specialization.p)
          (_root_.slhdsa.bytes secret.val) (_root_.slhdsa.bytes prf.val) (_root_.slhdsa.bytes seed.val)
          (_root_.slhdsa.bytes supplied.val) (_root_.slhdsa.bytes m.val) (_root_.slhdsa.bytes ctx.val) deterministic := by
  let P := _root_.slhdsa.Shake.params specialization.p
  have size (a : Array U8 N) : (_root_.slhdsa.bytes a.val).length=P.n := by
    simp only [_root_.slhdsa.bytes_length,Array.property];exact pn.n.symm
  obtain ⟨sk',pk',sig,verdict,ran,keys,signature,accepted⟩ := public_mode_session_of_runtime SESSION_ARGS
    deterministic pn runtime signPool secret prf seed supplied sk pk m ctx ks ps
  refine ⟨sk',pk',sig,verdict,ran,?_⟩
  rw [_root_.slhdsa.PeerCall.shakeSession_fips impl P (_root_.slhdsa.Suite.valid .shake pn) rfl _ _ _ _ _ _
    (size secret) (size prf) (size seed) deterministic]
  simp only [_root_.slhdsa.bytes_length,accepted,signature]
  rw [show _root_.slhdsa.bytes sk'.val=_ from congrArg Prod.fst keys,
      show _root_.slhdsa.bytes pk'.val=_ from congrArg Prod.snd keys]

private theorem internal_agrees {N} (driver : TraceDriver) (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (sk : Slice U8) (rnd : Array U8 N) (ks : sk.length=4*N.val) (m : Slice U8) :
    Agrees (sourceInternal (traceWorker driver) m sk rnd) (_root_.slhdsa.shake.slh.slh_sign_internal specialization.p m sk rnd) := by
  intro sig physical
  obtain ⟨v,ran,value,_⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.Shake.slh_sign_internal_all_lengths specialization.p pn m sk rnd ks)
  have eq := (internal_normal driver pn sorter m sk rnd ks physical).1.trans value.symm
  exact same_bytes eq ▸ ran

theorem prehashed_request_normal {N} (driver : TraceDriver) (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (d ctx sk : Slice U8) (ph : _root_.PrehashDigestRust.prehash.PreHash)
    (rnd : Array U8 N) (ks : sk.length=4*N.val) {out}
    (returned : _root_.PhysicalPrehash.prehashedRequest d ctx ph (fun s => sourceInternal (traceWorker driver) s sk rnd)=ok out) :
    out.map (fun sig => _root_.slhdsa.bytes sig.val) = Spec.PreHash.hashSlhSignPrehashed
      (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes d.val) (_root_.slhdsa.bytes ctx.val)
      (_root_.slhdsa.prehash.digest.preHashS ph) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes rnd.val) :=
  _root_.PhysicalPrehash.normal_prehashed specialization.p pn d ctx sk ph rnd ks _ (internal_agrees driver pn sorter sk rnd ks) returned

theorem hashed_request_normal {N} (driver : TraceDriver) (pn : _root_.slhdsa.PN specialization.p N)
    (sorter : SortPerm N) (m ctx sk : Slice U8) (ph : _root_.PrehashDigestRust.prehash.PreHash)
    (rnd : Array U8 N) (ks : sk.length=4*N.val) (room : _root_.slhdsa.prehash.digest.HashRoom ph m.length) {out}
    (returned : _root_.PhysicalPrehash.hashRequest m ctx ph (fun s => sourceInternal (traceWorker driver) s sk rnd)=ok out) :
    out.map (fun sig => _root_.slhdsa.bytes sig.val) = Spec.PreHash.hashSlhSign
      (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes m.val) (_root_.slhdsa.bytes ctx.val)
      (_root_.slhdsa.prehash.digest.preHashS ph) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes rnd.val) :=
  _root_.PhysicalPrehash.normal_hashed specialization.p pn m ctx sk ph rnd ks room _ (internal_agrees driver pn sorter sk rnd ks) returned

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.internal_normal
#print axioms NativeSigner.slhdsa.WorkerEffects.context_normal
#print axioms NativeSigner.slhdsa.WorkerEffects.pure_request_normal
#print axioms NativeSigner.slhdsa.WorkerEffects.prehashed_request_normal
#print axioms NativeSigner.slhdsa.WorkerEffects.hashed_request_normal

#print axioms NativeSigner.slhdsa.WorkerEffects.physical_session_normal

#print axioms NativeSigner.slhdsa.WorkerEffects.physical_session_rejects

#print axioms NativeSigner.slhdsa.WorkerEffects.physical_session_exists

#print axioms NativeSigner.slhdsa.WorkerEffects.setup_of_planner
#print axioms NativeSigner.slhdsa.WorkerEffects.setup_single_thread

#print axioms NativeSigner.slhdsa.WorkerEffects.hashed_request_exists
#print axioms NativeSigner.slhdsa.WorkerEffects.prehashed_request_exists
#print axioms NativeSigner.slhdsa.WorkerEffects.physical_hash_session
#print axioms NativeSigner.slhdsa.WorkerEffects.xmss_prefix_returns
#print axioms NativeSigner.slhdsa.WorkerEffects.fors_chunks_return
#print axioms NativeSigner.slhdsa.WorkerEffects.planner_of_forest
#print axioms NativeSigner.slhdsa.WorkerEffects.fors_trees_return
#print axioms NativeSigner.slhdsa.WorkerEffects.forest_vertical
#print axioms NativeSigner.slhdsa.WorkerEffects.setup_returns
#print axioms NativeSigner.slhdsa.WorkerEffects.pure_session_of_runtime
#print axioms NativeSigner.slhdsa.WorkerEffects.hash_session_of_runtime
#print axioms NativeSigner.slhdsa.WorkerEffects.public_mode_session_of_runtime
#print axioms NativeSigner.slhdsa.WorkerEffects.peer_session_of_runtime
#print axioms NativeSigner.slhdsa.WorkerEffects.modeRequest_source
