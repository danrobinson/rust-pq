open ParallelWorkerHeap ParallelWorkerInterleave ParallelWorkerSplitCut ParallelDispatchWrites
def splitItem (N : Usize) (row : Usize × Array U8 N) : Publication N := ⟨.forsDirect row.1.val,row.2⟩

private theorem split_unroll {N A} (stride : Usize) (addr : address.Adrs) (seed : Array U8 N)
    (direct slots : alloc.vec.Vec (Physical N (Array U8 N)))
    (it : core.slice.iter.Iter shake.slh.parallel.ForsSplitMeta) (tail : Unit → Program (Shared N) A) :
    ((interpreted.reduce_loop0 (certifiedOps N) it stride addr seed direct slots).raw >>= tail) =
    ((interpreted.reduce_loop0.body (certifiedOps N) stride addr seed direct slots it).raw >>= fun flow =>
        match flow with
        | .done v => tail v
        | .cont i => (interpreted.reduce_loop0 (certifiedOps N) i stride addr seed direct slots).raw >>= tail) := by
  unfold interpreted.reduce_loop0
  change (runLoop (fun i => (interpreted.reduce_loop0.body (certifiedOps N) stride addr seed direct slots i).raw) it >>= _) = _
  rw [runLoop_unfold,bind_assoc]
  congr 1; funext flow; cases flow <;> simp only [pure_bind] <;> rfl

private theorem split_step {N A} (stride : Usize) (addr : address.Adrs) (seed : Array U8 N)
    (direct slots : alloc.vec.Vec (Physical N (Array U8 N))) (it next : core.slice.iter.Iter shake.slh.parallel.ForsSplitMeta)
    (m : shake.slh.parallel.ForsSplitMeta) (has : core.slice.iter.IteratorSliceIter.next it = ok (some m,next))
    (tail : Unit → Program (Shared N) A) :
    ((interpreted.reduce_loop0 (certifiedOps N) it stride addr seed direct slots).raw >>= tail) =
    ((splitRow (certifiedOps N) m slots seed addr stride).raw >>= fun row => do
       let tgt ← liftM (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) direct row.1)
       let answer ← (ParallelWorkerCounterSafety.set tgt row.2).raw
       let _ ← liftM (core.result.Result.expect (Array.Insts.CoreFmtDebug N core.fmt.DebugU8) answer (toStr "unique reduced FORS slot"))
       (interpreted.reduce_loop0 (certifiedOps N) next stride addr seed direct slots).raw >>= tail) := by
  rw [split_unroll]
  unfold interpreted.reduce_loop0.body splitRow
  simp only [has,raw_bind,raw_lift,ParallelWorkerInterleave.lifted_ok,pure_bind,bind_assoc]
  rfl

theorem split_segment {N A} (base : Shared N) (stride : Usize) (addr : address.Adrs) (seed : Array U8 N)
    (len : Usize) (slots : alloc.vec.Vec (Physical N (Array U8 N)))
    (rows : shake.slh.parallel.ForsSplitMeta → Usize × Array U8 N)
    (it : core.slice.iter.Iter shake.slh.parallel.ForsSplitMeta) (tail : Unit → Program (Shared N) A)
    (ready : ∀ m ∈ it.slice.val, Reads base (splitRow (certifiedOps N) m slots seed addr stride).raw (rows m) ∧
       (rows m).1.val<len.val) :
    Productive base (tail ())
      ((interpreted.reduce_loop0 (certifiedOps N) it stride addr seed
        (physicalTable N Key.forsDirect _ (fun _ => rfl) len) slots).raw >>= tail)
      ((it.slice.val.drop it.i).map (fun m => splitItem N (rows m))) := by
  let direct := physicalTable N Key.forsDirect _ (fun _ => rfl) len
  by_cases more : it.i < it.slice.length
  · let next := {it with i:=it.i+1}
    let m := it.slice.val[it.i]
    have step : core.slice.iter.IteratorSliceIter.next it=ok (some m,next) := by
      simp [core.slice.iter.IteratorSliceIter.next,more,next,m,Slice.length] <;> rfl
    rw [split_step stride addr seed _ slots it next m step tail]
    obtain ⟨read,live⟩ := ready m (List.getElem_mem ..)
    have rest := split_segment base stride addr seed len slots rows next tail ready
    rw [show it.slice.val.drop it.i=m :: it.slice.val.drop (it.i+1) from List.drop_eq_getElem_cons more,List.map_cons]
    apply Productive.read read
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) direct (rows m).1 =
        ok (⟨.forsDirect (rows m).1.val,rfl⟩ : Physical N (Array U8 N)) := by
      simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,
        direct,physicalTable,alloc.vec.Vec.from_val,List.getElem?_map,List.getElem?_range live,physicalSlot] <;> rfl
    change Productive base _ ((liftM (alloc.vec.Vec.index _ direct (rows m).1) : Program (Shared N) _) >>= _) _
    rw [idx,lifted_ok,pure_bind]
    exact Productive.store (physicalSlot N (.forsDirect (rows m).1.val)) (rows m).2 _ _ _ _ rest
  · have doneIt : core.slice.iter.IteratorSliceIter.next it=ok (none,it) := by simp [core.slice.iter.IteratorSliceIter.next,more,Slice.length]
    rw [split_unroll]
    simp only [interpreted.reduce_loop0.body,doneIt,raw_bind,raw_lift,ParallelWorkerInterleave.lifted_ok,pure_bind]
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt more),List.map_nil]
    exact .stop _ _
termination_by it.slice.length-it.i
decreasing_by change it.slice.length-(it.i+1) < it.slice.length-it.i; omega
