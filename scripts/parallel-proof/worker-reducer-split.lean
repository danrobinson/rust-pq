open ParallelWorkerHeap ParallelWorkerInterleave ParallelWorkerSplitCut ParallelDispatchWrites
abbrev splitMeta (m : shake.slh.parallel.ForsSplitMeta) : _root_.slhdsa.ParallelForsMerge.Meta :=
  ⟨m.tree,m.height,m.root_idx,m.sub_h,m.slot_start,m.chunks⟩

def splitRow {Cell M : Type → Type} [Monad M] [MonadLiftT Result M] (ops : Ops Cell M)
    {N : Usize} (m : shake.slh.parallel.ForsSplitMeta) (xs : alloc.vec.Vec (Cell (Array U8 N)))
    (seed : Array U8 N) (addr : address.Adrs) (stride : Usize) : M (Usize × Array U8 N) := do
  let stop ← m.slot_start + m.chunks
  let slice ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) xs ⟨m.slot_start,stop⟩
  let val ← ops.tree slice seed addr m.root_idx m.sub_h m.height
  let t ← lift (UScalar.cast .Usize m.tree)
  let start ← t * stride
  let pos ← start + 1#usize
  let h ← lift (UScalar.cast .Usize m.height)
  let idx ← pos+h
  ok (idx,val)

private theorem frozen_tree_eq {N} (base : Shared N) (s : Slice (Physical N (Array U8 N)))
    (full : ∀ p ∈ s.val, (p.ref.read base).isSome) (seed : Array U8 N)
    (addr : address.Adrs) (root sub height : U32) :
    (snapshotOps base).tree s seed addr root sub height =
      @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N
        (Slice.from (s.val.map fun p => p.ref.read base) (by simp)) seed (nativeAddress addr) root sub height := by
  simp only [snapshotOps,physical_tree_native]
  split <;> first | rfl | contradiction

private theorem split_slice_bind {N B} (base : Shared N) (slots : alloc.vec.Vec (Physical N (Array U8 N)))
    (full : ∀ p ∈ slots.val, (p.ref.read base).isSome) (r : core.ops.range.Range Usize)
    (seed : Array U8 N) (addr : address.Adrs) (root sub height : U32) (k : Array U8 N → Result B) :
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) slots r
        let v ← (snapshotOps base).tree s seed addr root sub height; k v) =
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) (inputRows base slots) r
        let v ← @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N s seed (nativeAddress addr) root sub height
        k v) := by
  trans (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) slots r >>= fun refs => do
    let v ← @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N (toRows base refs) seed (nativeAddress addr) root sub height
    k v)
  rotate_left
  · exact (slice_read base slots r (fun s => do
      let v ← @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N s seed (nativeAddress addr) root sub height
      k v)).symm
  simp only [slice_action]
  split
  · rw [frozen_tree_eq]
    · rfl
    · intro p h; simp only [Slice.from_val,List.slice] at h; exact full p (List.mem_of_mem_drop (List.mem_of_mem_take h))
  · rfl

theorem split_merge_eq {N} (base : Shared N) (m : shake.slh.parallel.ForsSplitMeta)
    (slots : alloc.vec.Vec (Physical N (Array U8 N))) (full : ∀ p ∈ slots.val, (p.ref.read base).isSome)
    (seed : Array U8 N) (addr : address.Adrs) (stride : Usize) :
    splitRow (snapshotOps base) m slots seed addr stride =
      _root_.FORS_MERGE_HOST.ForsMerge.slhdsa.ParallelForsMerge.merge_fors (splitMeta m) (inputRows base slots)
        seed (nativeAddress addr) stride := by
  have same {T : Type} (x : Result T) : (liftM x : Result T) = x := rfl
  unfold splitRow _root_.FORS_MERGE_HOST.ForsMerge.slhdsa.ParallelForsMerge.merge_fors
  simp only [same,splitMeta]
  congr 1; funext stop
  apply split_slice_bind base slots full

theorem native_split_row {N} (base : Shared N) (p : _root_.slhdsa.params.Params) (hp : _root_.slhdsa.PN p N)
    (m : shake.slh.parallel.ForsSplitMeta) (slots : alloc.vec.Vec (Physical N (Array U8 N)))
    (full : ∀ ref ∈ slots.val, (ref.ref.read base).isSome)
    (sk : Spec.Bytes) (seed : Array U8 N) (addr : address.Adrs) (stride : Usize)
    (tree : m.tree.val < p.k.val) (field : m.height.val < p.a.val) (shape : stride.val=1+p.a.val)
    (low : m.sub_h.val≤m.height.val) (count : m.chunks.val=2^(m.height.val-m.sub_h.val))
    (fits : m.slot_start.val+m.chunks.val ≤ slots.length)
    (room : (m.root_idx.val+1)*2^(m.height.val-m.sub_h.val)≤2^32)
    (children : ∀ c<m.chunks.val, ∃ v, (inputRows base slots).val[m.slot_start.val+c]! = some v ∧
      _root_.slhdsa.bytes v.val=Spec.forsNode (_root_.slhdsa.Shake.params p) sk
        (m.root_idx.val*m.chunks.val+c) m.sub_h.val (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr))) :
    ∃ row : Usize × Array U8 N, Reads base (splitRow (certifiedOps N) m slots seed addr stride).raw row ∧
      row.1.val=m.tree.val*(1+p.a.val)+1+m.height.val ∧
      _root_.slhdsa.bytes row.2.val=Spec.forsNode (_root_.slhdsa.Shake.params p) sk m.root_idx.val m.height.val
        (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr)) := by
  have capacity : (splitMeta m).slot_start.val+(splitMeta m).chunks.val≤(inputRows base slots).length := by
    simpa [inputRows,alloc.vec.Vec.length] using fits
  obtain ⟨⟨dest,row⟩,ran,correct⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.FORS_MERGE_HOST.ForsMerge.slhdsa.ParallelForsMerge.merge_spec p hp (splitMeta m) (inputRows base slots)
      seed sk (nativeAddress addr) stride tree field shape low count capacity room children)
  have read := Frozen.sound (splitRow (frozenOps base) m slots seed addr stride) (dest,row)
  have eq : (splitRow (frozenOps base) m slots seed addr stride).eval = splitRow (snapshotOps base) m slots seed addr stride := by
    unfold splitRow
    simp only [eval_bind,eval_lift,frozenOps,snapshotOps] <;> rfl
  have live : (splitRow (frozenOps base) m slots seed addr stride).actual =
      splitRow (certifiedOps N) m slots seed addr stride := by
    unfold splitRow
    simp only [actual_bind,actual_lift,frozenOps] <;> rfl
  exact ⟨(dest,row),live ▸ read (eq.trans ((split_merge_eq base m slots full seed addr stride).trans ran)),correct⟩
