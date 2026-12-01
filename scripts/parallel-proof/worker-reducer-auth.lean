abbrev nativeMeta (m : shake.slh.parallel.XmssAuthMeta) : _root_.slhdsa.ParallelAuthTable.XmssAuthMeta :=
  ⟨m.slot_start,m.split,m.root_idx,m.height⟩
def metaTable (ms : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) :=
  alloc.vec.Vec.from (ms.val.map nativeMeta) (by simp)
private def toRows (base : Shared N) (refs : Slice (Physical N (Array U8 N))) :=
  Slice.from (refs.val.map fun p => p.ref.read base) (by simp)

private theorem slice_action (xs : alloc.vec.Vec A) (r : core.ops.range.Range Usize) (k : Slice A → Result B) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) xs r >>= k) =
      if r.start≤r.end ∧ r.end.val≤xs.val.length then k (Slice.from (xs.val.slice r.start r.end) (by scalar_tac)) else fail .panic := by
  change ((if r.start ≤ r.end ∧ r.end.val ≤ xs.val.length then ok (Slice.from (xs.val.slice r.start r.end) _) else fail .panic) >>= k) = _
  split <;> simp_all

private theorem slice_read {N B} (base : Shared N) (xs : alloc.vec.Vec (Physical N (Array U8 N)))
    (r : core.ops.range.Range Usize) (k : Slice (Option (Array U8 N)) → Result B) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) (inputRows base xs) r >>= k) =
    (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) xs r >>= fun s => k (toRows base s)) := by
  simp only [slice_action]
  have eq : (inputRows base xs).val = xs.val.map (fun p => p.ref.read base) := alloc.vec.Vec.from_val ..
  simp only [eq,List.length_map]
  split
  · congr 1
    apply Slice.ext
    simp [toRows,List.slice,List.map_take,List.map_drop,Slice.from_val]
  · rfl

private theorem snapshot_tree {N} (base : Shared N) (xs : alloc.vec.Vec (Physical N (Array U8 N)))
    (full : ∀ p ∈ xs.val, (p.ref.read base).isSome) (r : core.ops.range.Range Usize)
    (seed : Array U8 N) (addr : address.Adrs) (root height : U32) (sub : Result U32)
    :
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) xs r
        let z ← sub
        (snapshotOps base).tree s seed addr root z height) =
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) (inputRows base xs) r
        let z ← sub
        @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N s seed (nativeAddress addr) root z height) := by
  trans (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) xs r >>= fun refs => do
    let z ← sub
    @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N (toRows base refs) seed (nativeAddress addr) root z height)
  rotate_left
  · exact (slice_read base xs r (fun s => do
      let z ← sub
      @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N s seed (nativeAddress addr) root z height)).symm
  simp only [slice_action]
  split
  · have occupied : ∀ p ∈ (xs.val.slice r.start r.end), (p.ref.read base).isSome := by
      intro p h; exact full p (List.mem_of_mem_drop (List.mem_of_mem_take h))
    simp only [snapshotOps,Slice.from_val,physical_tree_native,toRows]
    congr 1; funext z; split <;> first | rfl | contradiction
  · rfl

private def readAuthNode {N} (base : Shared N) (xs : alloc.vec.Vec (Physical N (Array U8 N)))
    (seed : Array U8 N) (addr : address.Adrs) (m : shake.slh.parallel.XmssAuthMeta) : Result (Array U8 N) :=
  if m.split = 0#u32 then do
    let ref ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) xs m.slot_start
    let val ← (snapshotOps base).get ref
    core.option.Option.expect val (toStr "XMSS auth slot filled")
  else do
    let count ← 1#usize <<< m.split
    let stop ← m.slot_start + count
    let slice ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) xs ⟨m.slot_start,stop⟩
    let sub ← m.height - m.split
    (snapshotOps base).tree slice seed addr m.root_idx sub m.height

private theorem node_equiv {N} (base : Shared N) (xs : alloc.vec.Vec (Physical N (Array U8 N)))
    (full : ∀ p ∈ xs.val, (p.ref.read base).isSome) (seed : Array U8 N)
    (addr : address.Adrs) (m : shake.slh.parallel.XmssAuthMeta) :
    readAuthNode base xs seed addr m =
      _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.read_node (inputRows base xs) seed (nativeAddress addr) (nativeMeta m) := by
  unfold readAuthNode _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.read_node
  simp only [nativeMeta]
  by_cases direct : m.split=0#u32
  · simp only [direct,if_true]
    simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,
      inputRows,alloc.vec.Vec.from_val,List.getElem?_map]
    cases found : xs.val[m.slot_start.val]? with
    | none => simp [found]
    | some ref => cases eq : ref.ref.read base <;>
        simp [found,snapshotOps,eq,core.option.Option.expect,ofOption,_root_.slhdsa.ParallelSignJoin.readCell]
  · simp only [direct,if_false]
    congr 1; funext n
    congr 1; funext stop
    exact snapshot_tree base xs full ⟨m.slot_start,stop⟩ seed addr m.root_idx m.height
      (m.height-m.split)


private theorem auth_inner_body {N} (base : Shared N) (xs : alloc.vec.Vec (Physical N (Array U8 N)))
    (full : ∀ p ∈ xs.val, (p.ref.read base).isSome) (hp : Usize) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (seed : Array U8 N) (j : Usize) (addr : address.Adrs) (it : core.ops.range.Range Usize)
    (acc : alloc.vec.Vec (Array U8 N)) :
    interpreted.reduce_loop2_loop0.body (snapshotOps base) hp seed metadata xs j addr it acc =
    _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.auth_table_loop0_loop0.body hp (metaTable metadata)
      (inputRows base xs) seed j (nativeAddress addr) it acc := by
  have same {T : Type} (x : Result T) : (liftM x : Result T) = x := rfl
  unfold interpreted.reduce_loop2_loop0.body _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.auth_table_loop0_loop0.body
  simp only [same]
  congr 1; funext pair; rcases pair with ⟨o,next⟩; cases o with
  | none => rfl
  | some h =>
    dsimp only
    congr 1; funext offset
    congr 1; funext i
    simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,
      metaTable,alloc.vec.Vec.from_val,List.getElem?_map]
    cases found : metadata.val[i.val]? with
    | none => simp [found]
    | some m =>
      simp only [Option.map_some,bind_tc_ok]
      trans (do let v ← readAuthNode base xs seed addr m
                let out ← alloc.vec.Vec.push acc v
                ok (cont (next,out)))
      · rfl
      · rw [node_equiv base xs full]; simp

private theorem auth_inner {N} (base : Shared N) (xs : alloc.vec.Vec (Physical N (Array U8 N)))
    (full : ∀ p ∈ xs.val, (p.ref.read base).isSome) (hp : Usize) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (seed : Array U8 N) (j : Usize) (addr : address.Adrs) (it : core.ops.range.Range Usize)
    (acc : alloc.vec.Vec (Array U8 N)) :
    interpreted.reduce_loop2_loop0 (snapshotOps base) it hp seed metadata xs acc j addr =
    _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.auth_table_loop0_loop0 it hp (metaTable metadata)
      (inputRows base xs) seed acc j (nativeAddress addr) := by
  unfold interpreted.reduce_loop2_loop0 _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.auth_table_loop0_loop0
  simp only [auth_inner_body base xs full]; rfl

private theorem auth_outer_body {N} (base : Shared N) (xs : alloc.vec.Vec (Physical N (Array U8 N)))
    (full : ∀ p ∈ xs.val, (p.ref.read base).isSome) (hp : Usize) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (seed : Array U8 N) (it : core.ops.range.Range Usize)
    (acc : alloc.vec.Vec (Array U8 N)) :
    interpreted.reduce_loop2.body (snapshotOps base) hp seed layers metadata xs it acc =
    _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.auth_table_loop0.body hp (nativeLayers layers) (metaTable metadata)
      (inputRows base xs) seed it acc := by
  have same {T : Type} (x : Result T) : (liftM x : Result T) = x := rfl
  have unwrap {A B : Type} (x : A) (k : A → Result B) : (ok x >>= k) = k x := by simp
  unfold interpreted.reduce_loop2.body _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.auth_table_loop0.body
  simp only [same]
  congr 1; funext pair; rcases pair with ⟨o,next⟩; cases o with
  | none => rfl
  | some j =>
    dsimp only
    simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,
      nativeLayers,alloc.vec.Vec.from_val,List.getElem?_map]
    cases found : layers.val[j.val]? with
    | none => simp [found]
    | some pair =>
      rcases pair with ⟨a,k⟩
      simp [found,unwrap,address.Adrs.with_type,_root_.slhdsa.address.Adrs.with_type,
        auth_inner base xs full,nativeAddress,address.TREE,_root_.slhdsa.address.TREE] <;> rfl

theorem checked_auth_table {N} (base : Shared N) (p : _root_.slhdsa.params.Params) (pn : _root_.slhdsa.PN p N)
    (seed : Array U8 N) (sk : Spec.Bytes) (tree leaf : Nat) (d hp : Usize)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (xs : alloc.vec.Vec (Physical N (Array U8 N))) (full : ∀ ref ∈ xs.val, (ref.ref.read base).isSome)
    (width : hp.val=(_root_.slhdsa.Shake.params p).hp)
    (layout : _root_.slhdsa.ParallelXmssTicket.LayerTable hp.val tree leaf d.val (nativeLayers layers))
    (fit : d.val*hp.val≤(metaTable metadata).length)
    (fields : ∀ j<d.val, ∀ h<hp.val,
      let m := (metaTable metadata).val[j*hp.val+h]!
      m.root_idx.val=_root_.slhdsa.ParallelXmssTicket.root (_root_.ParallelSigning.loc hp.val tree leaf j).2 h ∧
        m.height.val=h ∧ _root_.slhdsa.ParallelAuthTable.Chunks p sk seed
        (_root_.ParallelSigning.addr j (_root_.ParallelSigning.loc hp.val tree leaf j).1) m (inputRows base xs)) :
    ∃ out, Reads base ((do
        let cap ← liftM (d * hp)
        interpreted.reduce_loop2 (certifiedOps N) ⟨0#usize,d⟩ hp seed layers metadata xs
          (alloc.vec.Vec.with_capacity (Array U8 N) cap)) : Certified N _).raw out ∧
        _root_.slhdsa.ParallelRootWalk.PublishedAuth (_root_.slhdsa.Shake.params p) sk (_root_.slhdsa.bytes seed.val)
          tree leaf d.val out := by
  obtain ⟨out,ran,good⟩ := _root_.slhdsa.spec_imp_exists (_root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.published_auth
    p pn sk seed tree leaf d hp (nativeLayers layers) (metaTable metadata) (inputRows base xs) width layout fit fields)
  refine ⟨out,?_,good⟩
  unfold _root_.AUTH_TABLE_HOST.slhdsa.ParallelAuthTable.auth_table at ran
  cases cap : d * hp with
  | div => simp [cap] at ran
  | vis e k => cases e; simp [cap] at ran
  | ret size =>
    simp only [cap,bind_ok,bind_tc_ok] at ran
    simp only [raw_bind,raw_lift,ParallelWorkerInterleave.lifted_ok,pure_bind]
    apply reduce_loop2_snapshot
    unfold interpreted.reduce_loop2
    simp only [auth_outer_body base xs full]
    exact ran
