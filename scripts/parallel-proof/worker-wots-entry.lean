namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ControlFlow ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave
open ParallelWorkerCounterSafety ParallelPhaseOne Aeneas.Data.Coinductive
noncomputable section
set_option backward.isDefEq.respectTransparency false

def releasedWorker {N : Std.Usize} (sk seed : Array Std.U8 N)
    (layers : alloc.vec.Vec (address.Adrs × Std.U32)) (len : Std.Usize) (ok : Bool) :
    Program (Shared N) Unit :=
  if ok then
    (interpreted.phase_two (certifiedOps N) (certifiedSync N) sk seed layers .phase2Next
      (physicalSlot N .roots) (physicalTable N Key.wotsSigs _ (fun _ => rfl) len)).raw
  else pure ()

theorem physical_root_read {N : Std.Usize} (sk seed : Array Std.U8 N)
    (layers : alloc.vec.Vec (address.Adrs × Std.U32)) (len : Std.Usize)
    (roots : alloc.vec.Vec (Array Std.U8 N)) (values : Std.Usize → Wots.Bytes)
    (compute : WotsValues sk seed layers roots len values)
    (h : Shared N) (full : h.cells .roots=some roots) :
    Step h [releasedWorker sk seed layers len true] h [Wots.worker N len values] := by
  have obs (k : Shared N → Program (Shared N) Unit) (q : Program (Shared N) Unit) (eq : k h=q) :
      Step h [ITree.vis (E:=effects (Shared N)) (.atomic id) k] h [q] := by
    subst q; exact Step.atomic h [] [] id k
  unfold releasedWorker interpreted.phase_two
  simp only [ite_true,raw_bind,certifiedOps,ParallelWorkerCounterSafety.get,
    ParallelWorkerCounterSafety.atomic,vis_bind]
  apply obs
  have found : (physicalSlot N .roots).ref.read h=some roots := full
  simp only [found,Bind.bind,Aeneas.Data.Coinductive.itree_ret_bind,raw_lift,
    core.option.Option.expect,ofOption,lifted_ok,ITree.pure_eq_ret,itree_ret_bind]
  exact (certified_wots_loop sk seed layers roots len).trans
    (wots_worker_eq sk seed layers roots len values compute)

def publishedStart {N : Std.Usize} (p : Plan N J) (size : p.jobs.length=p.total.val)
    (sk seed : Array Std.U8 N) (layers : alloc.vec.Vec (address.Adrs × Std.U32)) (len : Std.Usize)
    (roots : alloc.vec.Vec (Array Std.U8 N)) (values : Std.Usize → Wots.Bytes)
    (compute : WotsValues sk seed layers roots len values) : Wots.Entry.Start N len values :=
  Wots.Entry.Start.ofPlan p size roots (releasedWorker sk seed layers len)
    (physical_root_read sk seed layers len roots values compute)

/-- Once the reducer has published, even workers that still owe a successful
wait, a roots load, or a final phase-one fetch contribute the FIPS bytes. -/
theorem released_signature {N : Std.Usize} (plan : Plan N J) (size : plan.jobs.length=plan.total.val)
    (hp : _root_.slhdsa.PN specialization.p N) (md : Slice Std.U8) (sk seed : Array Std.U8 N)
    (a : _root_.slhdsa.address.Adrs) (r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32)
    (leafLt : leaf.val<2^specialization.p.hp.val) (threads : Std.Usize) (enabled : 2≤threads.val)
    (s : _root_.slhdsa.WidthEight.Ticket.PublishedInputs N)
    (correct : _root_.slhdsa.WidthEight.Ticket.InputsCorrect specialization.p md sk seed a tree leaf s)
    (layers : alloc.vec.Vec (address.Adrs × Std.U32)) (layerEq : nativeLayers layers=s.layers)
    (len : Std.Usize) (length : len.val=specialization.p.d.val)
    (initial final : Shared N) (late : List Bool) (out : List (Program (Shared N) Unit))
    (active : 0<late.length) (room : len.val+late.length<2^System.Platform.numBits)
    (exhausted : plan.total.val ≤ initial.counts .phase1Next)
    (capacity : initial.counts .phase1Next+late.countP id<2^System.Platform.numBits)
    (ready : initial.ready=true) (roots : initial.cells .roots=some s.roots)
    (forest : initial.cells .sigFors=some s.forest) (auth : initial.cells .xmssAuth=some s.auth)
    (zero : initial.counts .phase2Next=0) (fresh : ∀ i,initial.cells (.wotsSigs i)=none)
    (run : Steps initial (late.map (fun b => if b then Mixed.throughWait plan.worker (releasedWorker sk seed layers len)
      else Mixed.afterWait (releasedWorker sk seed layers len))) final out)
    (normal : ∀ t∈out,t=pure ()) :
    let p := specialization.p
    ∃ sig, _root_.slhdsa.ParallelSignJoin.run (ok threads) (_root_.slhdsa.WorkerPayload.heapJoin final.toHeap)
      p md sk seed a r tree leaf=ok (some sig) ∧
      _root_.slhdsa.bytes sig.val = _root_.slhdsa.bytes r.val ++
        Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
          (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS a) ++ Spec.htSign (_root_.slhdsa.Shake.params p)
          (Spec.forsPkFromSig (_root_.slhdsa.Shake.params p)
            (Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
              (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS a))
            (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS a))
          (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes seed.val) tree.val leaf.val := by
  have layerSize : len.val≤layers.length := by
    have count := correct.2.2.2.1.1
    rw [←layerEq] at count
    simpa [nativeLayers,alloc.vec.Vec.length,alloc.vec.Vec.from_val,length] using count.ge
  obtain ⟨values,law⟩ := native_wots_values sk seed layers s.roots len hp length layerSize
    (by rw [length]; exact correct.2.2.2.2.1)
  have computes : WotsValues sk seed layers s.roots len values := fun j live => (law j live).1
  let start := publishedStart plan size sk seed layers len s.roots values computes
  obtain ⟨cells,unchanged⟩ := start.joined_flags late active room ready roots exhausted capacity fresh zero run normal
  apply _root_.slhdsa.WorkerPayload.actual_return _root_.slhdsa.WorkerCrypto.Config.host specialization.p hp md sk seed a r tree leaf leafLt threads enabled s correct final.toHeap
    ((unchanged .sigFors (by simp)).trans forest) ((unchanged .xmssAuth (by simp)).trans auth)
  intro j hj
  have live : j.val<len.val := length.symm ▸ hj
  refine ⟨_,cells j live,?_⟩
  have agreement := (law j live).2.1
  rw [layerEq] at agreement
  exact agreement

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.released_signature
