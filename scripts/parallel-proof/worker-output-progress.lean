namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave
open ParallelWorkerCounterSafety ParallelPhaseOne ParallelReducerPeers ParallelDispatchWrites
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An actual schedule installs the three physical outputs, publishes READY,
and returns every WOTS participant. Each outstanding phase-one fetch and
each phase-two ticket is executed against the shared heap. -/
theorem save_result_complete {N : Usize} (plan : Plan N J) (size : plan.jobs.length=plan.total.val)
    (hp : _root_.slhdsa.PN specialization.p N) (md : Slice U8) (sk seed : Array U8 N)
    (a : _root_.slhdsa.address.Adrs) (tree : U64) (leaf : U32)
    (s : _root_.slhdsa.WidthEight.Ticket.PublishedInputs N)
    (correct : _root_.slhdsa.WidthEight.Ticket.InputsCorrect specialization.p md sk seed a tree leaf s)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (layerEq : nativeLayers layers=s.layers)
    (len : Usize) (length : len.val=specialization.p.d.val)
    (h : Shared N) (roles : List Role) (room : len.val+roles.length<2^System.Platform.numBits)
    (valid : Valid plan h roles) (freeF : h.cells .sigFors=none) (freeA : h.cells .xmssAuth=none)
    (freeR : h.cells .roots=none) (zero : h.counts .phase2Next=0) (fresh : ∀ i,h.cells (.wotsSigs i)=none) :
    let next := releasedWorker sk seed layers len
    ∃ final, Steps h (roles.map (Role.code plan next (saveResult (s.forest,s.auth,s.roots)
      (fun _ => releasing plan next)))) final (List.replicate roles.length (pure ())) := by
  intro next
  have layerSize : len.val≤layers.length := by
    have count := correct.2.2.2.1.1
    rw [←layerEq] at count
    simpa [nativeLayers,alloc.vec.Vec.length,alloc.vec.Vec.from_val,length] using count.ge
  obtain ⟨values,law⟩ := native_wots_values sk seed layers s.roots len hp length layerSize
    (by rw [length]; exact correct.2.2.2.2.1)
  let start := publishedStart plan size sk seed layers len s.roots values (fun j live => (law j live).1)
  let rows := outputRows s.forest s.auth s.roots
  have free : ∀ w∈rows,h.cells w.key=none := by
    intro w mem
    simp only [rows,outputRows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> assumption
  obtain ⟨mid,stores,good,changed⟩ := perform_stores plan next (releasing plan next) rows valid
    (by simp [rows,outputRows]) free
  have turn := perform_release plan next good
  obtain ⟨final,rest⟩ := start.complete (roles.map Role.needsFetch) {mid with ready:=true} rfl
    (changed.installed ⟨.roots,s.roots⟩ (by simp [rows,outputRows])) (by change plan.total.val≤mid.counts .phase1Next;rw [←size];exact good.used)
    (by simpa [List.countP_map] using good.space) (by simpa using room) (changed.count.trans zero) (by
      intro i
      apply (changed.frame (.wotsSigs i) _).trans (fresh i)
      intro w m;simp [rows,outputRows] at m;rcases m with rfl|rfl|rfl <;> simp)
  unfold saveResult
  rw [output_program]
  exact ⟨final,by simpa only [Steps,List.length_map] using (stores.follow turn).trans rest⟩

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.save_result_complete
