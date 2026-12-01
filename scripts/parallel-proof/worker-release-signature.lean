namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ControlFlow ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave
open ParallelWorkerCounterSafety ParallelPhaseOne Aeneas.Data.Coinductive ParallelReducerPeers ParallelDispatchWrites
noncomputable section
set_option backward.isDefEq.respectTransparency false

def outputRows {N : Std.Usize} (forest : alloc.vec.Vec Std.U8) (auth roots : Payload N .roots) :
    List (Publication N) := [⟨.sigFors,forest⟩,⟨.xmssAuth,auth⟩,⟨.roots,roots⟩]

theorem ignored_slot {N : Std.Usize} (k : Key) (v : Payload N k) (tail : Program (Shared N) Unit) :
    ((ParallelWorkerCounterSafety.set (physicalSlot N k) v).raw >>= fun _ => tail) =
    store ⟨k,v⟩ tail := by
  rw [set_slot]
  unfold ParallelWorkerInterleave.set store
  rw [vis_bind]
  congr 1
  · congr 1
    funext h; unfold put; cases e : (slot N k).read h <;> simp [slot] at e ⊢
  · funext h; cases e : h.cells k <;> simp [slot,e,Bind.bind,itree_ret_bind]

theorem output_program {N : Std.Usize} (forest : alloc.vec.Vec Std.U8) (auth roots : Payload N .roots)
    (tail : Program (Shared N) Unit) :
    ((publishOutputs (certifiedOps N) (physicalSlot N .sigFors) (physicalSlot N .xmssAuth)
      (physicalSlot N .roots) forest auth roots).raw >>= fun _ => tail) =
    stores (outputRows forest auth roots) tail := by
  unfold publishOutputs
  simp only [raw_bind,raw_pure,bind_assoc,pure_bind,certifiedOps,stores,outputRows,List.foldr_cons,List.foldr_nil]
  rw [←ignored_slot .sigFors forest,←ignored_slot .xmssAuth auth,←ignored_slot .roots roots]

theorem output_signature {N : Std.Usize} (plan : Plan N J) (size : plan.jobs.length=plan.total.val)
    (hp : _root_.slhdsa.PN specialization.p N) (md : Slice Std.U8) (sk seed : Array Std.U8 N)
    (a : _root_.slhdsa.address.Adrs) (r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32)
    (leafLt : leaf.val<2^specialization.p.hp.val) (threads : Std.Usize) (enabled : 2≤threads.val)
    (s : _root_.slhdsa.WidthEight.Ticket.PublishedInputs N)
    (correct : _root_.slhdsa.WidthEight.Ticket.InputsCorrect specialization.p md sk seed a tree leaf s)
    (layers : alloc.vec.Vec (address.Adrs × Std.U32)) (layerEq : nativeLayers layers=s.layers)
    (len : Std.Usize) (length : len.val=specialization.p.d.val)
    (initial final : Shared N) (roles : List Role) (out : List (Program (Shared N) Unit))
    (room : len.val+roles.length<2^System.Platform.numBits) (valid : Valid plan initial roles)
    (emptyF : initial.cells .sigFors=none) (emptyA : initial.cells .xmssAuth=none)
    (emptyR : initial.cells .roots=none) (zero : initial.counts .phase2Next=0) (fresh : ∀ i,initial.cells (.wotsSigs i)=none)
    (run : let next := releasedWorker sk seed layers len
      Steps initial (roles.map (Role.code plan next ((publishOutputs (certifiedOps N) (physicalSlot N .sigFors)
        (physicalSlot N .xmssAuth) (physicalSlot N .roots) s.forest s.auth s.roots).raw >>= fun _ => releasing plan next))) final out)
    (normal : ∀ x∈out,x=pure ()) :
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
  let next := releasedWorker sk seed layers len
  dsimp only at run
  rw [output_program] at run
  let rows := outputRows s.forest s.auth s.roots
  have freshOut : ∀ w∈rows,initial.cells w.key=none := by
    intro w m
    simp only [rows,outputRows,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> assumption
  obtain ⟨mid,rs,good,changed,card,after⟩ := stores_cut plan next rows (releasing plan next)
    (by simp [rows,outputRows]) freshOut valid run normal
  obtain ⟨atRelease,flags,ready,cells,counter,exhausted,capacity,count,work⟩ := release_cut plan next good after normal
  have workers : flags.length=roles.length := count.trans card
  have active : 0<flags.length := by
    have has := List.count_le_length (a:=Role.leader) (l:=roles)
    rw [valid.unique] at has; omega
  have value (w : Publication N) (m : w∈rows) :
      atRelease.cells w.key=some w.value := (congrFun cells _).trans (changed.installed w m)
  apply released_signature plan size hp md sk seed a r tree leaf leafLt threads enabled s correct layers layerEq
    len length atRelease final flags out active (by simpa [workers] using room) (size ▸ exhausted) capacity ready
    (value ⟨.roots,s.roots⟩ (by simp [rows,outputRows])) (value ⟨.sigFors,s.forest⟩ (by simp [rows,outputRows]))
    (value ⟨.xmssAuth,s.auth⟩ (by simp [rows,outputRows])) (counter.trans (changed.count.trans zero)) _ work normal
  intro i
  rw [cells,changed.frame _ (by intro w m; simp [rows,outputRows] at m; rcases m with rfl|rfl|rfl <;> simp)]
  exact fresh i

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.output_signature
