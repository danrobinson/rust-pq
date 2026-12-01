open ParallelWorkerInterleave ParallelWorkerCounterSafety ParallelWorkerSplitCut ParallelDispatchWrites
open ParallelPhaseOne ParallelReducerPeers ParallelWorkerRuntime ParallelWorkerHeap ParallelWorkerFrozenReads
open _root_.slhdsa.ParallelRootWalk _root_.slhdsa.WidthEight.Ticket

private theorem stable_ref {T : Type} {start later : Shared N} (ext : Extends start later)
    (r : Physical N T) (v : T) (initial : r.ref.read start=some v) : r.ref.read later=some v := by
  obtain ⟨key,ty⟩ := r; subst T; exact ext key v initial

private theorem stable_inputs {start later : Shared N} (ext : Extends start later) (refs : NodeRefs N)
    (full : ∀ r ∈ refs.val, (r.ref.read start).isSome) :
    inputRows later refs=inputRows start refs ∧ ∀ r ∈ refs.val, (r.ref.read later).isSome := by
  have keep (r) (hr : r∈refs.val) : r.ref.read later = r.ref.read start := by
    obtain ⟨v,first⟩ := Option.isSome_iff_exists.mp (full r hr)
    exact (stable_ref ext r v first).trans first.symm
  constructor
  · apply alloc.vec.Vec.ext
    simp only [inputRows,alloc.vec.Vec.from_val]
    exact List.map_congr_left keep
  · intro r hr; rw [keep r hr]; exact full r hr

open _root_.slhdsa.ParallelRootWalk in
private theorem stable_leaves {start later : Shared N} (ext : Extends start later) (refs : NodeRefs N)
    {P : Spec.Params} {sk pk : Spec.Bytes} {tree leaf count : Nat}
    (live : PublishedLeaves P sk pk tree leaf count (inputRows start refs)) :
    PublishedLeaves P sk pk tree leaf count (inputRows later refs) := by
  have sz (h : Shared N) : (inputRows h refs).length=refs.length := by simp [inputRows,alloc.vec.Vec.length]
  refine ⟨by simpa only [sz] using live.1,?_⟩
  intro j hj
  have fit : j<refs.val.length := (lt_of_lt_of_le hj (by simpa only [sz] using live.1 : count ≤ refs.val.length))
  obtain ⟨v,old,correct⟩ := live.2 j hj
  have row (h : Shared N) : (inputRows h refs).val[j]! = refs.val[j].ref.read h := by
    simp [inputRows,alloc.vec.Vec.from_val,getElem!_pos,fit]
  refine ⟨v,?_,correct⟩
  rw [row]; apply stable_ref ext; rwa [row] at old

def expectedRow {N} (p : params.Params) (md : Slice U8) (sk : Spec.Bytes) (seed : Array U8 N)
    (a : address.Adrs) (i : Nat) := (_root_.ParallelCached.forsRows (_root_.slhdsa.Shake.params (nativeParams p))
    (_root_.slhdsa.bytes md.val) sk (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))[i]!

/-- Every direct output position was either computed by a dispatch worker, or is
owned by a split record whose subtree is the signature row at that position. -/
def ForestCoverage {N} (base : Shared N) (p : params.Params) (md : Slice U8) (sk : Spec.Bytes)
    (seed : Array U8 N) (a : address.Adrs) (ms : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (len : Usize) :=
  ∀ i<len.val, (∃ v, base.cells (.forsDirect i)=some v ∧ _root_.slhdsa.bytes v.val=expectedRow p md sk seed a i) ∨
    (∃ m ∈ ms.val, mergedIndex (nativeParams p) m=i ∧ mergedBytes (nativeParams p) seed a sk m=expectedRow p md sk seed a i)

private theorem covered_forest {N} {base later : Shared N} (ext : Extends base later)
    (p : params.Params) (md : Slice U8) (sk : Spec.Bytes) (seed : Array U8 N) (a : address.Adrs)
    (ms : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (len : Usize)
    (coverage : ForestCoverage base p md sk seed a ms len)
    (writes : ∀ m∈ms.val, ∃ row, later.cells (.forsDirect (mergedIndex (nativeParams p) m))=some row ∧
        _root_.slhdsa.bytes row.val=mergedBytes (nativeParams p) seed a sk m) :
    let refs := (physicalTable N Key.forsDirect _ (fun _ => rfl) len).deref
    ∀ i (hi : i<refs.length), ∃ row, refs.val[i].ref.read later=some row ∧ _root_.slhdsa.bytes row.val=expectedRow p md sk seed a i := by
  intro refs i hi
  have valid : i<len.val := by simpa [refs,physicalTable,Slice.length,alloc.vec.Vec.deref] using hi
  have which : refs.val[i] = physicalSlot N (.forsDirect i) := by
    simp [refs,physicalTable,alloc.vec.Vec.deref,alloc.vec.Vec.from_val,Slice.from_val,physicalSlot] <;> rfl
  rw [which]
  rcases coverage i valid with ⟨v,cell,val⟩|⟨m,hm,idx,expected⟩
  · exact ⟨v,ext _ _ cell,val⟩
  · obtain ⟨v,cell,eq⟩ := writes m hm
    exact ⟨v,idx ▸ cell,eq.trans expected⟩

open _root_.slhdsa.ParallelRootWalk in
theorem tables_after_split {N} (base later : Shared N) (ext : Extends base later) (p : params.Params) (pn : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (seed : Array U8 N) (a : address.Adrs) (sk : Spec.Bytes) (tree leaf : Nat)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (metadata : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (slots leaves : NodeRefs N) (splitRecords : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (len : Usize) (count d hp : Usize)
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
    (directSize : len.val=p.k.val*(1+p.a.val))
    (coverage : ForestCoverage base p md sk seed a splitRecords len)
    (writes : ∀ m∈splitRecords.val, ∃ row, later.cells (.forsDirect (mergedIndex (nativeParams p) m))=some row ∧
        _root_.slhdsa.bytes row.val=mergedBytes (nativeParams p) seed a sk m) :
    let P := _root_.slhdsa.Shake.params (nativeParams p)
    let pk := _root_.slhdsa.bytes seed.val
    let addr := _root_.slhdsa.adrsS (nativeAddress a)
    ∃ values, Reads later (readTables p md seed a layers metadata slots leaves (physicalTable N Key.forsDirect _ (fun _ => rfl) len) count d hp).raw values ∧
      _root_.slhdsa.bytes values.1.val=Spec.forsSign P (_root_.slhdsa.bytes md.val) sk pk addr ∧
      PublishedAuth P sk pk tree leaf d.val values.2.1 ∧
      Roots (_root_.ParallelFused.message P
        (Spec.forsPkFromSig P (_root_.slhdsa.bytes values.1.val) (_root_.slhdsa.bytes md.val) pk addr)
        sk pk tree leaf) p.d.val values.2.2 := by
  obtain ⟨stable,full⟩ := stable_inputs ext slots authFull
  apply post_split_tables later p pn md seed a sk tree leaf layers metadata slots leaves _ count d hp depth width num
    leafBound digest domain layout (stable_leaves ext leaves live) full fit
  · simpa only [stable] using fields
  · simpa [physicalTable,Slice.length,alloc.vec.Vec.deref] using directSize
  · exact covered_forest ext p md sk seed a splitRecords len coverage writes

/-- The actual invocation's checked setup and the rows already supplied by phase-one jobs.
The split metadata describes input chunks and ownership, and carries no reduced outputs. -/
structure ReducerInputs {N} (h : Shared N) (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (a : address.Adrs) (tree : U64) (leaf : U32) (layers : alloc.vec.Vec (address.Adrs × U32))
    (xm : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (fm : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (slots leaves split : NodeRefs N) (d hp leafCount stride directLen : Usize) : Prop where
  depth : d.val=p.d.val
  width : hp.val=p.hp.val
  num : leafCount.val+1=p.d.val
  leafBound : leaf.val<2^p.hp.val
  digest : md.length=(p.k.val*p.a.val+7)/8
  domain : (nativeAddress a).typ=_root_.slhdsa.address.FORS_TREE ∧ a.word2=0#u32 ∧ a.word3=0#u32
  layout : _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree.val leaf.val p.d.val (nativeLayers layers)
  live : PublishedLeaves (_root_.slhdsa.Shake.params (nativeParams p)) (_root_.slhdsa.bytes sk.val)
      (_root_.slhdsa.bytes seed.val) tree.val leaf.val leafCount.val (inputRows h leaves)
  authFull : ∀ ref ∈ slots.val, (ref.ref.read h).isSome
  fit : d.val*hp.val≤(metaTable xm).length
  fields : ∀ j<d.val, ∀ level<hp.val, let m := (metaTable xm).val[j*hp.val+level]!
    m.root_idx.val=_root_.slhdsa.ParallelXmssTicket.root (_root_.ParallelSigning.loc hp.val tree.val leaf.val j).2 level ∧
      m.height.val=level ∧ _root_.slhdsa.ParallelAuthTable.Chunks (nativeParams p) (_root_.slhdsa.bytes sk.val) seed
      (_root_.ParallelSigning.addr j (_root_.ParallelSigning.loc hp.val tree.val leaf.val j).1) m (inputRows h slots)
  strideOk : stride.val=1+p.a.val
  directSize : directLen.val=p.k.val*(1+p.a.val)
  splitFull : ∀ ref ∈ split.val, (ref.ref.read h).isSome
  chunks : ∀ m∈fm.val, SplitInputs h (nativeParams p) seed a (_root_.slhdsa.bytes sk.val) split m
  coverage : ForestCoverage h p md (_root_.slhdsa.bytes sk.val) seed a fm directLen

def saveResult {N} (values : Tables N) (after : Unit → Program (Shared N) Unit) : Program (Shared N) Unit :=
  (publishOutputs (certifiedOps N) (physicalSlot N .sigFors) (physicalSlot N .xmssAuth)
    (physicalSlot N .roots) values.1 values.2.1 values.2.2).raw >>= after

private theorem reducer_phases {N} (h : Shared N) (p : params.Params) (pn : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs) (tree : U64) (leaf : U32)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (xm : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (fm : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (slots leaves split : NodeRefs N)
    (d hp leafCount stride directLen : Usize) (schedule : Schedule p.d.val)
    (ready : ReducerInputs h p md sk seed a tree leaf layers xm fm slots leaves split d hp leafCount stride directLen)
    (after : Unit → Program (Shared N) Unit) :
    let direct := physicalTable N Key.forsDirect _ (fun _ => rfl) directLen
    let leader := (interpreted.reduce (certifiedOps N) d hp leafCount stride a p md seed layers xm fm slots leaves direct split
      (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots)).raw >>= after
    ∃ (writes : List (Publication N)) (tail : Program (Shared N) Unit),
      writes.map Publication.key=fm.val.map (fun m => Key.forsDirect (mergedIndex (nativeParams p) m)) ∧
      Productive h tail leader writes ∧ ∀ s1, Changed h s1 writes →
      ∃ s : PublishedInputs N, s.layers=nativeLayers layers ∧
        InputsCorrect (nativeParams p) md sk seed (nativeAddress a) tree leaf s ∧
        Productive s1 (saveResult (s.forest,s.auth,s.roots) after) tail [] := by
  intro direct leader
  let read := readTables p md seed a layers xm slots leaves direct leafCount d hp
  let tail := fun (_ : Unit) => read.raw >>= fun vals => saveResult vals after
  have factored : leader = (interpreted.reduce_loop0 (certifiedOps N) ⟨fm.deref,0⟩ stride a seed direct split).raw >>= tail := by
    dsimp only [leader]
    have step := reduce_factors p md seed a layers xm fm slots leaves direct split leafCount d hp stride
      (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots)
    refine (congrArg (fun code : Program (Shared N) Unit => code >>= after) step).trans ?_
    have start : SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global fm =
        ok ⟨fm.deref,0⟩ := rfl
    simp only [start,lifted_ok,pure_bind,bind_assoc,tail,read,saveResult] <;> rfl
  obtain ⟨rows,values,segment⟩ := split_phase_segment h (nativeParams p) pn seed a (_root_.slhdsa.bytes sk.val)
    stride directLen ready.strideOk ready.directSize split ready.splitFull fm ready.chunks tail
  rw [←factored] at segment
  refine ⟨_,tail (),?_,segment,?_⟩
  · rw [List.map_map]
    apply List.map_congr_left
    intro m mem
    change Key.forsDirect (rows m).1.val=_
    rw [(values m mem).1]
  intro s1 changed
  have installed (m) (hm : m∈fm.val) : ∃ row, s1.cells (.forsDirect (mergedIndex (nativeParams p) m))=some row ∧
      _root_.slhdsa.bytes row.val=mergedBytes (nativeParams p) seed a (_root_.slhdsa.bytes sk.val) m := by
    have saved := changed.installed (splitItem N (rows m)) (List.mem_map.mpr ⟨m,hm,rfl⟩)
    change s1.cells (.forsDirect (rows m).1.val) = some (rows m).2 at saved
    rw [(values m hm).1] at saved
    exact ⟨(rows m).2,saved,(values m hm).2⟩
  obtain ⟨vals,computes,forest,auth,roots⟩ := tables_after_split h s1 changed.kept p pn md seed a
    (_root_.slhdsa.bytes sk.val) tree.val leaf.val layers xm slots leaves fm directLen leafCount d hp
    ready.depth ready.width ready.num ready.leafBound ready.digest ready.domain ready.layout ready.live
    ready.authFull ready.fit ready.fields ready.directSize ready.coverage installed
  let s : PublishedInputs N := ⟨vals.1,vals.2.1,nativeLayers layers,vals.2.2,schedule.issued,schedule.completed⟩
  have correct : InputsCorrect (nativeParams p) md sk seed (nativeAddress a) tree leaf s := by
    refine ⟨forest.trans (_root_.ParallelCached.fors_bytes ..).symm,?_,?_,ready.layout,roots.1.ge,roots.2,schedule.trace,schedule.drained⟩
    · change p.d.val * (_root_.slhdsa.Shake.params (nativeParams p)).hp ≤ vals.2.1.length; rw [←ready.depth]; exact auth.1
    · rw [ready.depth] at auth; exact auth.2
  exact ⟨s,rfl,correct,Productive.read computes (fun v => saveResult v after) (.stop _ _)⟩

/-- In every normally joined source run the unique reducer reaches the three actual output
stores with the correct forest, authentication rows, layer addresses and WOTS message roots.
All peers and both halves of that schedule remain available at the cut. -/
theorem reducer_outputs_cut {N J} (plan : Plan N J) (next : Bool → Program (Shared N) Unit)
    (h last : Shared N) (roles : List Role) (p : params.Params) (pn : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs) (tree : U64) (leaf : U32)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (xm : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (fm : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (slots leaves split : NodeRefs N)
    (d hp leafCount stride directLen : Usize) (schedule : Schedule p.d.val)
    (ready : ReducerInputs h p md sk seed a tree leaf layers xm fm slots leaves split d hp leafCount stride directLen)
    (after : Unit → Program (Shared N) Unit) (out : List (Program (Shared N) Unit))
    (valid : ParallelReducerPeers.Valid plan h roles) (normal : ∀ t∈out,t=pure ()) :
    let direct := physicalTable N Key.forsDirect _ (fun _ => rfl) directLen
    let leader := (interpreted.reduce (certifiedOps N) d hp leafCount stride a p md seed layers xm fm slots leaves direct split
      (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots)).raw >>= after
    Steps h (roles.map (Role.code plan next leader)) last out →
    ∃ s : PublishedInputs N, s.layers=nativeLayers layers ∧
      InputsCorrect (nativeParams p) md sk seed (nativeAddress a) tree leaf s ∧
      ∃ mid roles', ParallelReducerPeers.Valid plan mid roles' ∧ roles'.length=roles.length ∧
        mid.counts .phase2Next=h.counts .phase2Next ∧
        (∀ k, (∀ i, .forsDirect i≠k) → mid.cells k=h.cells k) ∧
        Steps h (roles.map (Role.code plan next leader)) mid
          (roles'.map (Role.code plan next (saveResult (s.forest,s.auth,s.roots) after))) ∧
        Steps mid (roles'.map (Role.code plan next (saveResult (s.forest,s.auth,s.roots) after))) last out := by
  intro direct leader history
  obtain ⟨writes,tail,keys,segment,afterSplit⟩ := reducer_phases h p pn md sk seed a tree leaf layers xm fm slots leaves split d hp leafCount stride directLen schedule ready after
  obtain ⟨s1,r1,valid1,changed,len1,beginning,rest⟩ :=
    ParallelReducerPeers.segment_cut next segment.segment (fun _ _ => id) valid history normal
  obtain ⟨s,layerEq,correct,reads⟩ := afterSplit s1 changed
  obtain ⟨mid,rr,good,unchanged,len2,readTrace,endTrace⟩ :=
    ParallelReducerPeers.segment_cut next reads.segment (fun _ _ => id) valid1 rest normal
  refine ⟨s,layerEq,correct,mid,rr,good,len2.trans len1,unchanged.count.trans changed.count,?_,beginning.trans readTrace,endTrace⟩
  intro key separate
  rw [unchanged.frame key (by simp)]
  apply changed.frame
  intro w hw eq
  have member := List.mem_map_of_mem (f:=Publication.key) hw
  rw [keys,eq] at member
  obtain ⟨m,_,hit⟩ := List.mem_map.mp member
  exact separate _ hit

/-- Construct a finite execution of the extracted reducer from the actual input rows.
Every split destination is fresh and distinct, so all its checked stores return. -/
theorem reducer_outputs_run {N} (h : Shared N) (p : params.Params) (pn : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs) (tree : U64) (leaf : U32)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (xm : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta)
    (fm : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (slots leaves split : NodeRefs N)
    (d hp leafCount stride directLen : Usize) (schedule : Schedule p.d.val)
    (ready : ReducerInputs h p md sk seed a tree leaf layers xm fm slots leaves split d hp leafCount stride directLen)
    (after : Unit → Program (Shared N) Unit)
    (available : (fm.val.map (fun m => Key.forsDirect (mergedIndex (nativeParams p) m))).Nodup ∧
      ∀ m∈fm.val,h.cells (.forsDirect (mergedIndex (nativeParams p) m))=none) :
    let direct := physicalTable N Key.forsDirect _ (fun _ => rfl) directLen
    let leader := (interpreted.reduce (certifiedOps N) d hp leafCount stride a p md seed layers xm fm slots leaves direct split
      (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots)).raw >>= after
    ∃ s : PublishedInputs N, s.layers=nativeLayers layers ∧
      InputsCorrect (nativeParams p) md sk seed (nativeAddress a) tree leaf s ∧
      ∃ mid : Shared N, mid.counts=h.counts ∧ mid.ready=h.ready ∧
        (∀ k, (∀ i, .forsDirect i≠k) → mid.cells k=h.cells k) ∧
        Steps h [leader] mid [saveResult (s.forest,s.auth,s.roots) after] := by
  intro direct leader
  obtain ⟨writes,tail,keys,segment,afterSplit⟩ := reducer_phases h p pn md sk seed a tree leaf layers xm fm slots leaves split d hp leafCount stride directLen schedule ready after
  have lookup (w : Publication N) (mem : w∈writes) : ∃ m∈fm.val,Key.forsDirect (mergedIndex (nativeParams p) m)=w.key := by
    apply List.mem_map.mp
    rw [←keys]
    exact List.mem_map_of_mem mem
  obtain ⟨s1,first,changed,count,readyEq⟩ := segment.perform h (fun _ _ => id) (keys ▸ available.1) (by
    intro w mem
    obtain ⟨m,hm,eq⟩ := lookup w mem
    exact eq ▸ available.2 m hm)
  obtain ⟨s,layerEq,ok,reads⟩ := afterSplit s1 changed
  obtain ⟨t,last,frame,count',ready'⟩ := reads.perform s1 (fun _ _ => id) (by simp) (by simp)
  refine ⟨s,layerEq,ok,t,count'.trans count,ready'.trans readyEq,?_,first.trans last⟩
  intro k other
  rw [frame.frame k (by simp)]
  apply changed.frame
  intro w mem eq
  obtain ⟨m,_,hit⟩ := lookup w mem
  exact other _ (hit.trans eq)

/-- Classify each tree/column by the source owner's published native field or by its
actual emitted sibling metadata. Digest decoding identifies the corresponding FIPS row. -/
theorem forest_coverage_from_fields {N} (h : Shared N) (p : params.Params) (md : Slice U8)
    (sk seed : Array U8 N) (a : address.Adrs) (ms : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (len : Usize) (size : len.val=p.k.val*(1+p.a.val)) (choices : alloc.vec.Vec U32)
    (decoded : _root_.slhdsa.nats choices.val=Spec.base2b (_root_.slhdsa.bytes md.val) p.a.val p.k.val)
    (num : choices.length=p.k.val)
    (cover : ∀ t<p.k.val,∀ c≤p.a.val,
      (∃ v, h.cells (.forsDirect (t*(1+p.a.val)+c))=some v ∧ _root_.slhdsa.bytes v.val=
        _root_.slhdsa.ParallelLowFors.field (nativeParams p) sk seed (nativeAddress a) choices t c) ∨
      (∃ m ∈ ms.val, m.tree.val=t ∧ c=m.height.val+1 ∧ m.root_idx.val=
        _root_.slhdsa.ForsDriver.sibling choices.slice p.a t m.height.val)) :
    ForestCoverage h p md (_root_.slhdsa.bytes sk.val) seed a ms len := by
  intro i hi
  let w := 1+p.a.val
  let t := i/w
  let c := i%w
  have positive : 0<w := by dsimp [w]; omega
  have tr : t<p.k.val := Nat.div_lt_of_lt_mul (by simpa [w,Nat.mul_comm,size] using hi)
  have col : c≤p.a.val := by have := Nat.mod_lt i positive; dsimp [c,w] at *; omega
  have index : t*(1+p.a.val)+c=i := by simpa [t,w,c,Nat.mul_comm] using Nat.div_add_mod i w
  have eq := _root_.slhdsa.RawFors.field_eq (nativeParams p) md sk seed (nativeAddress a) choices decoded num t c tr col
  change _ = _[t*(p.a.val+1)+c]! at eq
  rw [Nat.add_comm p.a.val 1,index] at eq
  rcases cover t tr c col with ⟨v,cell,field⟩|⟨m,hm,tree,height,root⟩
  · exact Or.inl ⟨v,index ▸ cell,field.trans eq⟩
  · refine Or.inr ⟨m,hm,?_,?_⟩
    · unfold mergedIndex; change m.tree.val*(1+p.a.val)+1+m.height.val=i
      rw [tree,←index,height]; omega
    · rw [height] at eq
      simpa only [mergedBytes,expectedRow,_root_.slhdsa.ParallelLowFors.field,nativeParams,root] using eq

/-- The arithmetic and FIPS subtrees already proved for emitted metadata suffice for
the physical reducer's complete split-input contract. -/
theorem split_inputs_from_record {N} (h : Shared N) (p : params.Params) (pn : _root_.slhdsa.PN (nativeParams p) N)
    (sk : Spec.Bytes) (seed : Array U8 N) (a : address.Adrs) (slots : NodeRefs N)
    (m : shake.slh.parallel.ForsSplitMeta) (choices : alloc.vec.Vec U32) (t start : Nat) (j sub : U32)
    (record : _root_.slhdsa.ForsMetadata.Record choices p.a j sub t start (splitMeta m))
    (tree : t<p.k.val) (size : choices.length=p.k.val) (selected : choices.val[t]!.val<2^p.a.val)
    (height : j.val<p.a.val) (lower : sub.val≤j.val) (fits : start+2^(j.val-sub.val)≤slots.length)
    (children : _root_.slhdsa.ForsMetadata.ChunkCells (nativeParams p) sk seed (nativeAddress a)
      choices t j sub start (inputRows h slots)) : SplitInputs h (nativeParams p) seed a sk slots m := by
  obtain ⟨tv,hv,rv,sv,pv,cv⟩ := record
  dsimp only [splitMeta] at tv hv rv sv pv cv
  have lim := _root_.slhdsa.ParallelForsTicket.sibling_room choices p.a j t pn.valid.a_le height
    (by rw [size];exact pn.valid.k_le) (by omega) selected
  change (_root_.slhdsa.ForsDriver.sibling choices.slice p.a t j.val+1)*2^j.val≤1048576 at lim
  have small := Nat.mul_le_mul_left (_root_.slhdsa.ForsDriver.sibling choices.slice p.a t j.val+1)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le j.val sub.val))
  refine ⟨tv ▸ tree,hv ▸ height,by rwa [sv,hv],by rwa [hv,sv],by rwa [pv,cv],?_,?_⟩
  · rw [rv,hv,sv]; omega
  · intro c hc; rw [rv,cv,pv,sv]; exact children _ (by omega)
