namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ControlFlow WorkerSetup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

/-- A scalar node has one publication; a low job publishes column zero and
one authentication cell per low height for each active tree. -/
def ticketSize (item : shake.slh.parallel.WorkItem) : Nat :=
  match item.kind with
  | .ForsTreeLow _ h => h.val+1
  | .ForsShakeLow _ active h => (h.val+1)*active.val
  | .ForsShakeDirect _ active _ | .ForsShakeSplit _ active .. => active.val
  | _ => 1

theorem physical_size (draft : Draft) (forest : Nat) (item : shake.slh.parallel.WorkItem) :
    ((physicalFields draft forest item).map Prod.fst).length=ticketSize item := by
  cases kind : item.kind <;> simp [physicalFields,destination,_root_.slhdsa.WorkerSetup.Destination.slots,
    kind,ticketSize,List.length_flatMap,Function.comp_def]

def writeCount (xs : List shake.slh.parallel.WorkItem) := (xs.map ticketSize).sum

/-- Splitting replaces a direct field with its chunk publications. Count
each metadata terminal and deduct its extra allocated split cells. -/
def fieldCount (s : ForestState) : Int := (writeCount s.1.val : Int)+s.2.1.val.length-s.2.2.val

private theorem count_single {jobs out : alloc.vec.Vec shake.slh.parallel.WorkItem} {item}
    (put : alloc.vec.Vec.push jobs item=ok out) : writeCount out.val=writeCount jobs.val+ticketSize item := by
  simp [writeCount,WorkerSetup.push_normal _ _ _ put]

private theorem count_range {S : Type} (body : core.ops.range.Range U32 × S →
    Result (ControlFlow (core.ops.range.Range U32 × S) S))
    (action : {T : Type} → U32 → S → (S → Result T) → Result T)
    (source : ∀ it s, body (it,s) = (do
      let (o,next) ← core.iter.range.IteratorRange.next core.iter.range.StepU32 it
      match o with | none => ok (done s) | some i => action i s (fun out => ok (cont (next,out)))))
    (lo hi : U32) (le : lo.val≤hi.val) (measure : S → Int) (stepCost : Nat)
    (cost : ∀ j : U32,j.val<hi.val → ∀ s, Sends (fun k => action j s k) (fun t => measure t=measure s+stepCost))
    (s out : S) (ran : loop body (⟨lo,hi⟩,s)=ok out) :
    measure out=measure s+(hi.val-lo.val)*stepCost := by
  apply WorkerSetup.loop_normal body (fun q => hi.val-q.1.start.val)
    (fun q => q.1.end=hi ∧ lo.val≤q.1.start.val ∧ q.1.start.val≤hi.val ∧
      measure q.2=measure s+(q.1.start.val-lo.val)*stepCost) _ _ _ _ _ ran
  · rintro ⟨it,st⟩ ⟨ends,above,below,inv⟩ flow step
    dsimp only at ends above below inv ⊢
    rw [source] at step
    by_cases live : it.start.val<hi.val
    · obtain ⟨⟨_,next⟩,nxt,tag,inc,e⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [ends]))
      rw [nxt,bind_ok] at step
      simp only [tag] at step
      obtain ⟨st1,delta,ret⟩ := cost it.start live st _ _ step
      cases Result.ok_injective ret
      dsimp only
      refine ⟨⟨e.trans ends,by omega,by omega,?_⟩,by omega⟩
      rw [delta,inv,inc]
      push_cast
      ring
    · obtain ⟨⟨_,_⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_none_spec it (by rw [ends];omega))
      rw [nxt,bind_ok] at step
      simp only [tag] at step
      cases Result.ok_injective step
      simpa only [show it.start.val=hi.val by omega] using inv
  · simp [le]

private theorem scalar_chunks_size (size : Usize) (z root split : U32) (base : Usize) (weight : U32)
    (jobs out : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (ran : shake.slh.parallel.sign_loop4_loop0_loop0 ⟨0#usize,size⟩ jobs z root split base weight=ok out) :
    writeCount out.val=writeCount jobs.val+size.val := by
  unfold shake.slh.parallel.sign_loop4_loop0_loop0 at ran
  apply WorkerSetup.loop_normal _ (fun q => size.val-q.1.start.val)
    (fun q => q.1.end=size ∧ q.1.start.val≤size.val ∧ writeCount q.2.val=writeCount jobs.val+q.1.start.val) _ _ _ _ _ ran
  · rintro ⟨it,js⟩ ⟨ends,le,inv⟩ flow step
    dsimp only at ends le inv step ⊢
    unfold shake.slh.parallel.sign_loop4_loop0_loop0.body at step
    by_cases live : it.start.val<size.val
    · obtain ⟨⟨_,next⟩,nxt,tag,inc,e⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [ends]))
      rw [nxt,bind_ok] at step
      simp only [tag,lift,bind_ok] at step
      iterate 3 (obtain ⟨_,_,step⟩ := WorkerSetup.split_normal _ _ _ step)
      obtain ⟨js1,push,ret⟩ := WorkerSetup.split_normal _ _ _ step
      cases Result.ok_injective ret
      have add := count_single push
      change writeCount js1.val=writeCount js.val+1 at add
      exact ⟨⟨e.trans ends,by dsimp;omega,by dsimp;omega⟩,by dsimp;omega⟩
    · obtain ⟨⟨_,next⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends];omega))
      rw [nxt,bind_ok] at step
      simp only [tag] at step
      cases Result.ok_injective step
      omega
  · simp

private theorem count_batch {first active : Usize} {j sub weight : U32} {start count : Usize}
    {jobs out : alloc.vec.Vec shake.slh.parallel.WorkItem}
    (queue : out.val=jobs.val++(List.range count.val).map (batchChunk first active j sub start count weight))
    (lanes : active.val≤8) :
    writeCount out.val=writeCount jobs.val+active.val*count.val := by
  have width : (UScalar.cast .U8 active).val=active.val := by scalar_tac
  simp [writeCount,queue,List.map_map,Function.comp_def,batchChunk,ticketSize,width,Nat.mul_comm]

end slhdsa.WorkerEffects
