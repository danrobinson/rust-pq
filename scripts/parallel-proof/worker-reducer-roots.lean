def inputRows (base : Shared N) (cells : alloc.vec.Vec (Physical N (Array U8 N))) :
    alloc.vec.Vec (Option (Array U8 N)) :=
  alloc.vec.Vec.from (cells.val.map (fun p => p.ref.read base)) (by simp)

theorem snapshot_root_body {N : Usize} (base : Shared N) (width : Usize) (p : params.Params)
    (seed : Array U8 N) (layers : alloc.vec.Vec (address.Adrs × U32))
    (leaves : alloc.vec.Vec (Physical N (Array U8 N))) (auth : alloc.vec.Vec (Array U8 N))
    (iter : core.ops.range.Range Usize) (roots : alloc.vec.Vec (Array U8 N)) :
    interpreted.reduce_loop3.body (snapshotOps base) width p seed layers leaves auth iter roots =
    @_root_.slhdsa.ParallelRootWalk.all_roots_loop0.body
      (_root_.slhdsa.ParallelRootWalk.hosted _root_.slhdsa.WorkerCrypto.rootHost) N
      (nativeParams p) width seed (nativeLayers layers) (inputRows base leaves) auth iter roots := by
  have same {T : Type} (x : Result T) : (liftM x : Result T) = x := rfl
  have unwrap {A B : Type} (x : A) (f : A → Result B) : (ok x >>= f) = f x := by simp
  unfold interpreted.reduce_loop3.body _root_.slhdsa.ParallelRootWalk.all_roots_loop0.body
  simp only [same]
  congr 1
  funext pair; rcases pair with ⟨o,next⟩
  cases o with
  | none => rfl
  | some j =>
    dsimp only
    simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,
      nativeLayers,inputRows,alloc.vec.Vec.from_val,List.getElem?_map]
    cases found : layers.val[j.val]? with
    | none => simp [found]
    | some val =>
      obtain ⟨addr,idx⟩ := val
      simp only [found,Option.map_some,unwrap,address.Adrs.with_type,_root_.slhdsa.address.Adrs.with_type]
      cases leaf : leaves.val[j.val]? with
      | none => simp [leaf,found,unwrap]
      | some target =>
        cases h : target.ref.read base with
        | none => simp [leaf,found,unwrap,h,snapshotOps,core.option.Option.expect,ofOption,_root_.slhdsa.ParallelSignJoin.readCell]
        | some row =>
          simp only [found,Option.map_some,unwrap,_root_.slhdsa.ParallelSignJoin.readCell,h,core.option.Option.expect,ofOption]
          have load : (snapshotOps base).get target = ok (some row) := by simp [snapshotOps,h]
          simp only [load,unwrap,core.option.Option.expect,ofOption]
          rw [native_root_climb (snapshotOps base) (fun _ => rfl)]
          simp [found,leaf,h,_root_.slhdsa.ParallelSignJoin.readCell,core.option.Option.expect,ofOption,unwrap,nativeAddress,nativeParams,address.TREE,_root_.slhdsa.address.TREE] <;> rfl

theorem physical_native_roots {N : Usize} (base : Shared N) (width : Usize) (p : params.Params)
    (seed : Array U8 N) (layers : alloc.vec.Vec (address.Adrs × U32))
    (leaves : alloc.vec.Vec (Physical N (Array U8 N))) (auth : alloc.vec.Vec (Array U8 N))
    (iter : core.ops.range.Range Usize) (roots out : alloc.vec.Vec (Array U8 N))
    (computed : @_root_.slhdsa.ParallelRootWalk.all_roots_loop0
      (_root_.slhdsa.ParallelRootWalk.hosted _root_.slhdsa.WorkerCrypto.rootHost) N
      iter (nativeParams p) width seed (nativeLayers layers) (inputRows base leaves) auth roots = ok out) :
    Reads base (interpreted.reduce_loop3 (certifiedOps N) iter width p seed layers leaves auth roots).raw out := by
  apply reduce_loop3_snapshot
  unfold interpreted.reduce_loop3
  simp only [snapshot_root_body]
  simpa only [snapshotOps, _root_.slhdsa.ParallelRootWalk.all_roots_loop0] using computed

private theorem success_parts (x : Result A) (k : A → Result B) {b : B}
    (ran : (x >>= k)=ok b) : ∃ a, x=ok a ∧ k a=ok b := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using ran⟩
  | div => simp at ran
  | vis e k => cases e; simp at ran

open _root_.slhdsa.ParallelRootWalk in
theorem checked_root_table {N : Usize} (base : Shared N) (p : params.Params)
    (hp : _root_.slhdsa.PN (nativeParams p) N) (d width : Usize) (sig : alloc.vec.Vec U8)
    (md : Slice U8) (seed : Array U8 N) (a : address.Adrs) (layers : alloc.vec.Vec (address.Adrs × U32))
    (leaves : alloc.vec.Vec (Physical N (Array U8 N))) (count : Usize)
    (auth : alloc.vec.Vec (Array U8 N)) (sk : Spec.Bytes) (tree leaf : Nat)
    (shape : width.val=p.hp.val) (num : count.val+1=p.d.val) (leafBound : leaf<2^p.hp.val)
    (layout : _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree leaf p.d.val (nativeLayers layers))
    (live : PublishedLeaves (_root_.slhdsa.Shake.params (nativeParams p)) sk (_root_.slhdsa.bytes seed.val)
      tree leaf count.val (inputRows base leaves))
    (siblings : PublishedAuth (_root_.slhdsa.Shake.params (nativeParams p)) sk (_root_.slhdsa.bytes seed.val)
      tree leaf count.val auth)
    (size : sig.length=p.k.val*(1+p.a.val)*N.val) (digest : md.length=(p.k.val*p.a.val+7)/8)
    (domain : (nativeAddress a).typ=_root_.slhdsa.address.FORS_TREE ∧ a.word2=0#u32 ∧ a.word3=0#u32) :
    let P := _root_.slhdsa.Shake.params (nativeParams p)
    ∃ out, Reads base ((do
        let value ← liftM (shake.fors.fors_pk_from_sig p sig.deref md seed a)
        let first ← liftM (alloc.vec.Vec.push (alloc.vec.Vec.with_capacity (Array U8 N) d) value)
        interpreted.reduce_loop3 (certifiedOps N) ⟨0#usize,count⟩ width p seed layers leaves auth first) :
          Certified N (alloc.vec.Vec (Array U8 N))).raw out ∧
      Roots (_root_.ParallelFused.message P (Spec.forsPkFromSig P (_root_.slhdsa.bytes sig.val)
        (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))
        sk (_root_.slhdsa.bytes seed.val) tree leaf) p.d.val out := by
  intro P
  obtain ⟨out,ran,correct⟩ := _root_.slhdsa.spec_imp_exists (hosted_table _root_.slhdsa.WorkerCrypto.rootHost
    (nativeParams p) hp d width sig md seed (nativeAddress a) (nativeLayers layers) (inputRows base leaves)
    count auth sk tree leaf shape num leafBound layout live siblings size digest domain)
  refine ⟨out,?_,correct⟩
  unfold all_roots at ran
  change (do let row ← shake.fors.fors_pk_from_sig p sig.deref md seed a
             let init ← alloc.vec.Vec.push (alloc.vec.Vec.with_capacity (Array U8 N) d) row
             @all_roots_loop0 (hosted _root_.slhdsa.WorkerCrypto.rootHost) N ⟨0#usize,count⟩
               (nativeParams p) width seed (nativeLayers layers) (inputRows base leaves) auth init) = ok out at ran
  obtain ⟨row,recovered,rest⟩ := success_parts _ _ ran
  obtain ⟨init,pushed,done⟩ := success_parts _ _ rest
  simp only [raw_bind,raw_lift,recovered,pushed,ParallelWorkerInterleave.lifted_ok,pure_bind]
  exact physical_native_roots base width p seed layers leaves auth _ init out done
