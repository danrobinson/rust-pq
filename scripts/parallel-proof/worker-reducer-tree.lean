abbrev nativeTreeFamily : _root_.slhdsa.ParallelReduceNative.Family :=
  ⟨fun n => Array U8 n, _root_.slhdsa.WorkerCrypto.hash⟩

abbrev stagedTreeFamily : ParallelReduceNative.Family := ⟨fun n => Array U8 n, shake.xmss.hash2⟩

private theorem tree_inner_body {N : Usize} (seed : Array U8 N) (a : address.Adrs)
    (level start : U32) (it : core.ops.range.Range Usize) (cur : alloc.vec.Vec (Array U8 N)) :
    @ParallelReduceNative.reduce_tree_loop0_loop0.body stagedTreeFamily N seed a level start it cur =
    @_root_.slhdsa.ParallelReduceNative.reduce_tree_loop0_loop0.body nativeTreeFamily N seed
      (nativeAddress a) level start it cur := by
  unfold ParallelReduceNative.reduce_tree_loop0_loop0.body _root_.slhdsa.ParallelReduceNative.reduce_tree_loop0_loop0.body
  have unwrap {A B : Type} (x : A) (f : A → Result B) : (ok x >>= f) = f x := by simp
  simp [address.Adrs.with_word2,address.Adrs.with_word3,_root_.slhdsa.address.Adrs.with_word2,
    _root_.slhdsa.address.Adrs.with_word3,stagedTreeFamily,nativeTreeFamily,shake.xmss.hash2,nativeAddress,unwrap] <;> rfl
private theorem tree_inner {N : Usize} (it : core.ops.range.Range Usize) (seed : Array U8 N)
    (a : address.Adrs) (cur : alloc.vec.Vec (Array U8 N)) (level start : U32) :
    @ParallelReduceNative.reduce_tree_loop0_loop0 stagedTreeFamily N it seed a cur level start =
    @_root_.slhdsa.ParallelReduceNative.reduce_tree_loop0_loop0 nativeTreeFamily N it seed
      (nativeAddress a) cur level start := by
  simp only [ParallelReduceNative.reduce_tree_loop0_loop0,_root_.slhdsa.ParallelReduceNative.reduce_tree_loop0_loop0,
    tree_inner_body]

private theorem tree_outer_body {N : Usize} (seed : Array U8 N) (a : address.Adrs)
    (root height : U32) (it : core.ops.range.RangeInclusive U32) (cur : alloc.vec.Vec (Array U8 N)) :
    @ParallelReduceNative.reduce_tree_loop0.body stagedTreeFamily N seed a root height it cur =
    @_root_.slhdsa.ParallelReduceNative.reduce_tree_loop0.body nativeTreeFamily N seed
      (nativeAddress a) root height it cur := by
  simp only [ParallelReduceNative.reduce_tree_loop0.body,_root_.slhdsa.ParallelReduceNative.reduce_tree_loop0.body,
    tree_inner,ParallelReduceNative.truncate,_root_.slhdsa.ParallelReduceNative.truncate] <;> rfl

private theorem tree_outer {N : Usize} (it : core.ops.range.RangeInclusive U32) (seed : Array U8 N)
    (a : address.Adrs) (root height : U32) (cur : alloc.vec.Vec (Array U8 N)) :
    @ParallelReduceNative.reduce_tree_loop0 stagedTreeFamily N it seed a root height cur =
    @_root_.slhdsa.ParallelReduceNative.reduce_tree_loop0 nativeTreeFamily N it seed
      (nativeAddress a) root height cur := by
  simp only [ParallelReduceNative.reduce_tree_loop0,_root_.slhdsa.ParallelReduceNative.reduce_tree_loop0,
    tree_outer_body]

theorem physical_tree_native {N : Usize} (slots : Slice (Option (Array U8 N))) (seed : Array U8 N)
    (a : address.Adrs) (root sub height : U32) :
    shakeReduction slots seed a root sub height =
    @_root_.slhdsa.ParallelReduceNative.reduce_tree nativeTreeFamily N slots seed (nativeAddress a) root sub height := by
  change @ParallelReduceNative.reduce_tree stagedTreeFamily N slots seed a root sub height = _
  simp only [ParallelReduceNative.reduce_tree, _root_.slhdsa.ParallelReduceNative.reduce_tree,tree_outer]
  rfl
