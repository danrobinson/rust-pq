abbrev Nodes (N : Usize) := alloc.vec.Vec (Array U8 N)
abbrev NodeRefs (N : Usize) := alloc.vec.Vec (Physical N (Array U8 N))
abbrev Tables (N : Usize) := alloc.vec.Vec U8 × Nodes N × Nodes N

def readForest {N} (p : params.Params) (direct : NodeRefs N) : Certified N (alloc.vec.Vec U8) := do
  let size ← liftM (params.Params.fors_sig_bytes p)
  let it ← liftM (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global direct)
  interpreted.reduce_loop1 (certifiedOps N) it (alloc.vec.Vec.with_capacity U8 size)

def readAuth {N} (d hp : Usize) (seed : Array U8 N) (layers : alloc.vec.Vec (address.Adrs × U32))
    (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (slots : NodeRefs N) : Certified N (Nodes N) := do
  let cap ← liftM (d * hp)
  interpreted.reduce_loop2 (certifiedOps N) ⟨0#usize,d⟩ hp seed layers metadata slots
    (alloc.vec.Vec.with_capacity (Array U8 N) cap)

def readRoots {N} (p : params.Params) (md : Slice U8) (seed : Array U8 N) (a : address.Adrs)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (leaves : NodeRefs N) (count d hp : Usize)
    (sig : alloc.vec.Vec U8) (auth : Nodes N) : Certified N (Nodes N) := do
  let v ← liftM (shake.fors.fors_pk_from_sig p sig.deref md seed a)
  let first ← liftM (alloc.vec.Vec.push (alloc.vec.Vec.with_capacity (Array U8 N) d) v)
  interpreted.reduce_loop3 (certifiedOps N) ⟨0#usize,count⟩ hp p seed layers leaves auth first

def readTables {N} (p : params.Params) (md : Slice U8) (seed : Array U8 N) (a : address.Adrs)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (slots leaves direct : NodeRefs N) (count d hp : Usize) : Certified N (Tables N) := do
  let sig ← readForest p direct
  let auth ← readAuth d hp seed layers metadata slots
  let roots ← readRoots p md seed a layers leaves count d hp sig auth
  pure (sig,auth,roots)

theorem reduce_factors {N} (p : params.Params) (md : Slice U8) (seed : Array U8 N) (a : address.Adrs)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (splitMeta : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (slots leaves direct split : NodeRefs N) (count d hp stride : Usize)
    (f : Physical N (alloc.vec.Vec U8)) (x z : Physical N (Nodes N)) :
    (interpreted.reduce (certifiedOps N) d hp count stride a p md seed layers metadata splitMeta slots leaves direct split f x z).raw =
    (do let it ← liftM (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global splitMeta)
        let _ ← (interpreted.reduce_loop0 (certifiedOps N) it stride a seed direct split).raw
        let values ← (readTables p md seed a layers metadata slots leaves direct count d hp).raw
        (publishOutputs (certifiedOps N) f x z values.1 values.2.1 values.2.2).raw) := by
  unfold interpreted.reduce readTables readForest readAuth readRoots
  simp only [raw_bind,raw_lift,raw_pure,bind_assoc,pure_bind]

open _root_.slhdsa.ParallelRootWalk in
theorem post_split_tables {N} (base : Shared N) (p : params.Params) (pn : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (seed : Array U8 N) (a : address.Adrs) (sk : Spec.Bytes) (tree leaf : Nat)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (slots leaves direct : NodeRefs N) (count d hp : Usize)
    (depth : d.val=p.d.val) (width : hp.val=p.hp.val) (num : count.val+1=p.d.val) (leafBound : leaf<2^p.hp.val)
    (digest : md.length=(p.k.val*p.a.val+7)/8)
    (domain : (nativeAddress a).typ=_root_.slhdsa.address.FORS_TREE ∧ a.word2=0#u32 ∧ a.word3=0#u32)
    (layout : _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree leaf p.d.val (nativeLayers layers))
    (live : PublishedLeaves (_root_.slhdsa.Shake.params (nativeParams p)) sk (_root_.slhdsa.bytes seed.val)
      tree leaf count.val (inputRows base leaves))
    (authFull : ∀ ref ∈ slots.val, (ref.ref.read base).isSome)
    (fit : d.val*hp.val≤(metaTable metadata).length)
    (fields : ∀ j<d.val, ∀ h<hp.val,
      let m := (metaTable metadata).val[j*hp.val+h]!
      m.root_idx.val=_root_.slhdsa.ParallelXmssTicket.root (_root_.ParallelSigning.loc hp.val tree leaf j).2 h ∧
        m.height.val=h ∧ _root_.slhdsa.ParallelAuthTable.Chunks (nativeParams p) sk seed
        (_root_.ParallelSigning.addr j (_root_.ParallelSigning.loc hp.val tree leaf j).1) m (inputRows base slots))
    (directSize : direct.deref.length=p.k.val*(1+p.a.val))
    (written : ∀ i (hi : i<direct.deref.length), ∃ row, direct.deref.val[i].ref.read base=some row ∧
      _root_.slhdsa.bytes row.val=(_root_.ParallelCached.forsRows (_root_.slhdsa.Shake.params (nativeParams p))
        (_root_.slhdsa.bytes md.val) sk (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))[i]!) :
    let P := _root_.slhdsa.Shake.params (nativeParams p)
    let pk := _root_.slhdsa.bytes seed.val
    let addr := _root_.slhdsa.adrsS (nativeAddress a)
    ∃ values, Reads base (readTables p md seed a layers metadata slots leaves direct count d hp).raw values ∧
      _root_.slhdsa.bytes values.1.val=Spec.forsSign P (_root_.slhdsa.bytes md.val) sk pk addr ∧
      PublishedAuth P sk pk tree leaf d.val values.2.1 ∧
      Roots (_root_.ParallelFused.message P
        (Spec.forsPkFromSig P (_root_.slhdsa.bytes values.1.val) (_root_.slhdsa.bytes md.val) pk addr)
        sk pk tree leaf) p.d.val values.2.2 := by
  intro P pk addr
  obtain ⟨cap,capOk,_⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.fors_sig_bytes_spec (nativeParams p) pn.valid)
  have generatedSize : params.Params.fors_sig_bytes p = ok cap := capOk
  obtain ⟨sig,packed,data⟩ := physical_pack_fips base (nativeParams p) pn direct.deref cap
    (_root_.slhdsa.bytes md.val) sk pk addr directSize written
  have forest : Reads base (readForest p direct).raw sig := by
    unfold readForest
    have beginIter : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global direct =
        ok ⟨direct.deref,0⟩ := rfl
    simpa only [generatedSize,beginIter,raw_bind,raw_lift,ParallelWorkerInterleave.lifted_ok,pure_bind] using packed
  obtain ⟨auth,readA,correctA⟩ := checked_auth_table base (nativeParams p) pn seed sk tree leaf d hp layers metadata
    slots authFull width (by simpa [width,depth] using layout) fit fields
  have size : sig.length=p.k.val*(1+p.a.val)*N.val := by
    have b := congrArg List.length data
    rw [Spec.forsSign_length P (_root_.slhdsa.Suite.valid .shake pn),_root_.slhdsa.bytes_length] at b
    simpa only [Spec.Params.forsSigBytes,show P.k=p.k.val from rfl,show P.a=p.a.val from rfl,show P.n=N.val from pn.n] using b
  have part : PublishedAuth P sk pk tree leaf count.val auth := by
    have le : count.val ≤ d.val := by omega
    exact ⟨(Nat.mul_le_mul_right _ le).trans correctA.1,fun j hj => correctA.2 j (hj.trans_le le)⟩
  obtain ⟨roots,readR,correctR⟩ := checked_root_table base p pn d hp sig md seed a layers leaves count auth sk
    tree leaf width num leafBound layout live part size digest domain
  refine ⟨(sig,auth,roots),?_,data,correctA,correctR⟩
  unfold readTables
  rw [raw_bind]
  apply forest.bind
  rw [raw_bind]
  apply readA.bind
  rw [raw_bind]
  apply readR.bind
  exact .done _
