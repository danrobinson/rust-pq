local instance : Inhabited address.Adrs := ⟨⟨0#u32,0#u64,0#u32,0#u32,0#u32,0#u32⟩⟩

def nodeBytes {N} (a : address.Adrs) (sk seed : Array U8 N) : NodePosition → Spec.Bytes
  | .xmss base i z => Spec.xmssNode (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes sk.val) i z (_root_.slhdsa.bytes seed.val) base
  | .fors i z => Spec.forsNode (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes sk.val) i z (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a))
  | .secret i => Spec.forsSkGen (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)) i

theorem positions_eval {N} (d : WorkerSetup.Draft) (a : address.Adrs) (sk seed : Array U8 N)
    (item : shake.slh.parallel.WorkItem) :
    (positions d item).map (fun (k,e) => (k,nodeBytes a sk seed e))=expectedRows d a sk seed item := by
  cases kind : item.kind <;>
    simp [positions,kind,expectedRows,List.map_flatMap,List.map_map,Function.comp_def,nodeBytes,
      positionField,_root_.slhdsa.ParallelLowFors.field]

def draftMeta (d : WorkerSetup.Draft) (j z : Nat) :=
  (metaTable d.xmss_meta1).val[j*specialization.p.hp.val+z]!

/-- All fields concern public ticket arguments, offsets and allocation sizes. -/
structure DraftOwnership (d : WorkerSetup.Draft) (tree : U64) (leaf : U32) : Prop where
  leaves : ∀ j<d.leaf_pk_count.val, let q := _root_.ParallelSigning.loc specialization.p.hp.val tree.val leaf.val j
    Planned d (.leafPks j) (.xmss (_root_.ParallelSigning.addr j q.1) q.2 0)
  allXmss : ∀ i<d.xmss_slot_count.val, ∃ n, Planned d (.xmssSlots i) n
  allSplit : ∀ i<d.fors_split_count.val, ∃ n, Planned d (.forsSplit i) n
  xmss : ∀ j<specialization.p.d.val,∀ z<specialization.p.hp.val,
    let m := draftMeta d j z
    let q := _root_.ParallelSigning.loc specialization.p.hp.val tree.val leaf.val j
    m.split.val≤m.height.val ∧ m.slot_start.val+2^m.split.val≤d.xmss_slot_count.val ∧
      (m.root_idx.val+1)*2^m.split.val≤2^32 ∧
      ∀ c<2^m.split.val, Planned d (.xmssSlots (m.slot_start.val+c))
        (.xmss (_root_.ParallelSigning.addr j q.1) (m.root_idx.val*2^m.split.val+c) (m.height.val-m.split.val))
  splits : ∀ m∈d.fors_split_meta.val, m.tree.val<specialization.p.k.val ∧ m.height.val<specialization.p.a.val ∧
    m.sub_h.val≤m.height.val ∧ (m.root_idx.val+1)*2^(m.height.val-m.sub_h.val)≤2^32 ∧
    m.slot_start.val+m.chunks.val≤d.fors_split_count.val ∧ m.chunks.val=2^(m.height.val-m.sub_h.val) ∧
    ∀ c<m.chunks.val, Planned d (.forsSplit (m.slot_start.val+c)) (.fors (m.root_idx.val*m.chunks.val+c) m.sub_h.val)
  fors : ∀ t<specialization.p.k.val,∀ c≤specialization.p.a.val,
    Planned d (.forsDirect (t*(1+specialization.p.a.val)+c)) (positionField specialization.p d.fors_indices t c) ∨
    ∃ m∈d.fors_split_meta.val, m.tree.val=t ∧ c=m.height.val+1 ∧ m.root_idx.val=
      _root_.slhdsa.ForsDriver.sibling d.fors_indices.slice specialization.p.a t m.height.val

local instance : Inhabited shake.slh.parallel.XmssAuthMeta := ⟨⟨0#usize,0#u32,0#u32,0#u32⟩⟩

private theorem xmss_location (d : WorkerSetup.Draft) (tree : U64) (leaf : U32)
    (layers : _root_.slhdsa.ParallelXmssTicket.LayerTable specialization.p.hp.val tree.val leaf.val specialization.p.d.val (nativeLayers d.layers1))
    (xm : WorkerSetup.XmssLayout d.layers1 specialization.p.hp.val (specialization.p.d.val*specialization.p.hp.val) d.xmss_meta1 d.xmss_slot_count)
    (j z : Nat) (layer : j<specialization.p.d.val) (row : z<specialization.p.hp.val) :
    let m := draftMeta d j z
    let q := _root_.ParallelSigning.loc specialization.p.hp.val tree.val leaf.val j
    m.root_idx.val=_root_.slhdsa.ParallelXmssTicket.root q.2 z ∧ m.height.val=z := by
  intro m q
  let w := specialization.p.hp.val
  have pos : 0<w := by omega
  have hi : j*w+z<specialization.p.d.val*w := by
    have := Nat.mul_le_mul_right w layer
    rw [Nat.succ_mul] at this; omega
  obtain ⟨li,read,_,_,root,height⟩ := xm.2.2 _ hi
  have div : (j*w+z)/w=j := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt row,Nat.zero_add]
  have remd : (j*w+z)%w=z := by simp [Nat.add_mod]; exact Nat.mod_eq_of_lt row
  change d.layers1.val[(j*w+z)/w]?=some li at read
  rw [div] at read
  have liidx := List.getElem?_eq_some_iff.mp read
  obtain ⟨jl,e⟩ := liidx
  have loc := layers.2 j layer
  have st : (nativeLayers d.layers1).val[j]! = (nativeAddress li.1,li.2) := by
    simp [nativeLayers,alloc.vec.Vec.from_val,getElem!_pos,jl,e]
  rw [st] at loc
  have eqleaf := congrArg Prod.snd loc
  have mi : (metaTable d.xmss_meta1).val[j*w+z]! = nativeMeta d.xmss_meta1.val[j*w+z]! := by
    have bounds : j*w+z<d.xmss_meta1.val.length := by rw [xm.1]; exact hi
    simp [metaTable,alloc.vec.Vec.from_val,getElem!_pos,bounds]
  dsimp [m,draftMeta]; change ((metaTable d.xmss_meta1).val[j*w+z]!).root_idx.val = _ ∧ _
  rw [mi]
  change (d.xmss_meta1.val[j*w+z]!).root_idx.val = _ ∧ (d.xmss_meta1.val[j*w+z]!).height.val=z
  change (d.xmss_meta1.val[j*w+z]!).root_idx.val=_root_.slhdsa.ParallelXmssTicket.root li.2.val ((j*w+z)%w) at root
  change (d.xmss_meta1.val[j*w+z]!).height.val=(j*w+z)%w at height
  change li.2.val=q.2 at eqleaf
  simpa only [remd,eqleaf] using And.intro root height

private theorem planned_field {N} (d : WorkerSetup.Draft) (a : address.Adrs) (sk seed : Array U8 N) (h : Shared N)
    (issued : ∀ item∈d.jobs.val, ∀ k v, (k,v)∈expectedRows d a sk seed item → heapField h k=some v)
    {key n} (owned : Planned d key n) : heapField h key=some (nodeBytes a sk seed n) := by
  obtain ⟨job,hj,member⟩ := owned
  apply issued _ hj
  rw [←positions_eval]
  exact List.mem_map.mpr ⟨_,member,rfl⟩

private theorem physical_rows {N} (h : Shared N) (key : Nat → Key) (ty : ∀ i,Payload N (key i)=Array U8 N) (len : Usize) :
    let refs := physicalTable N key _ ty len
    (inputRows h refs).length=len.val ∧
    ∀ i (hi : i<len.val), (inputRows h refs).val[i]! = (h.cells (key i)).map (cast (ty i)) := by
  intro refs
  constructor
  · simp [refs,physicalTable,inputRows,alloc.vec.Vec.length]
  · intro i hi
    have eq : (inputRows h refs).val[i]! =(⟨key i, ty i⟩ : Physical N (Array U8 N)).ref.read h := by
      simp [inputRows,refs,physicalTable,alloc.vec.Vec.from_val,getElem!_pos,hi,physicalSlot]
    rw [eq]
    have atKey {T : Type} (k : Key) (e : Payload N k=T) :
        (⟨k,e⟩ : Physical N T).ref.read h=(h.cells k).map (cast e) := by
      subst T; change h.cells k = (h.cells k).map (fun v => v); simp
    exact atKey _ _

private theorem full_refs {N} (h : Shared N) (key : Nat → Key) (len : Usize) (ty : ∀ i,Payload N (key i)=Array U8 N)
    (full : ∀ i<len.val, (h.cells (key i)).isSome) :
    ∀ r ∈ (physicalTable N key _ ty len).val, (r.ref.read h).isSome := by
  intro r member
  simp only [physicalTable,alloc.vec.Vec.from_val,List.mem_map,List.mem_range] at member
  obtain ⟨i,hi,rfl⟩ := member
  have atKey {T} (k : Key) (e : Payload N k=T) : ((⟨k,e⟩ : Physical N T).ref.read h).isSome = (h.cells k).isSome := by
    subst T; rfl
  rw [atKey]; exact full i hi

private theorem field_some {N} (h : Shared N) (key : Nat → Key) (ty : ∀ i,Payload N (key i)=Array U8 N)
    (dec : ∀ i v,(byteField (N:=N) ⟨key i,v⟩).2=_root_.slhdsa.bytes (cast (ty i) v).val)
    (i : Nat) {v : Spec.Bytes} (atCell : heapField h (key i)=some v) :
    ∃ row, (h.cells (key i)).map (cast (ty i))=some row ∧ _root_.slhdsa.bytes row.val=v := by
  unfold heapField at atCell
  cases eq : h.cells (key i) with
  | none => simp [eq] at atCell
  | some value =>
    refine ⟨cast (ty i) value,rfl,?_⟩
    simp [eq,dec] at atCell
    exact atCell

theorem inputs_from_positions {N} (draft : WorkerSetup.Draft) (forest : Usize) (h : Shared N)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs) (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (leafBound : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (direct : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (dim : draft.leaf_pk_count.val+1=specialization.p.d.val ∧ draft.fors_stride.val=1+specialization.p.a.val)
    (owned : DraftOwnership draft tree leaf)
    (issued : ∀ item∈draft.jobs.val, ∀ k v, (k,v)∈expectedRows draft a sk seed item → heapField h k=some v) :
    ReducerInputs h (stagedParams specialization.p) md sk seed a tree leaf draft.layers1 draft.xmss_meta1 draft.fors_split_meta
      (physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
      (physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
      (physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count)
      draft.d draft.hp draft.leaf_pk_count draft.fors_stride forest := by
  let p := specialization.p
  let emit := @planned_field _ _ draft a sk seed h issued
  have readAt (key : Nat → Key) (ty : ∀ i,Payload N (key i)=Array U8 N)
      (dec : ∀ i v,(byteField (N:=N) ⟨key i,v⟩).2=_root_.slhdsa.bytes (cast (ty i) v).val)
      (len : Usize) (i : Nat) (hi : i<len.val) (n) (ownership : Planned draft (key i) n) :
      ∃ v, (inputRows h (physicalTable N key _ ty len)).val[i]! = some v ∧ _root_.slhdsa.bytes v.val=nodeBytes a sk seed n := by
    rw [(physical_rows h key ty len).2 i hi]
    exact field_some h key ty dec i (emit ownership)
  have occupied (key : Nat → Key) (len : Usize)
      (cover : ∀ i<len.val, ∃ n, Planned draft (key i) n) : ∀ i<len.val,(h.cells (key i)).isSome := by
    intro i hi
    obtain ⟨n,own⟩ := cover i hi
    have v := emit own
    cases eq : h.cells (key i) <;> simp_all [heapField]
  obtain ⟨layers,decoder,dval,hval,kval⟩ := WorkerSetup.prepared_inputs (stagedParams p) pn.valid.hp_le md tree leaf pol draft built
  have dEq : draft.d.val=p.d.val := by rw [dval]; simp [stagedParams]
  have wEq : draft.hp.val=p.hp.val := by rw [hval]; simp [stagedParams]
  have xm := WorkerSetup.prepared_xmss N (stagedParams p) pn.valid.hp_le md tree leaf pol draft built
  refine ⟨dEq,wEq,dim.1,leafBound,digest,domain,layers,?_,full_refs h _ _ _ (occupied _ _ owned.allXmss),?_,?_,
    dim.2,direct,full_refs h _ _ _ (occupied _ _ owned.allSplit),?_,?_⟩
  · refine ⟨(physical_rows h Key.leafPks _ _).1.ge,?_⟩
    intro j hj
    exact readAt .leafPks (fun _ => rfl) (fun _ _ => rfl) _ j hj _ (owned.leaves _ hj)
  · change draft.d.val*draft.hp.val ≤ (metaTable draft.xmss_meta1).val.length
    rw [dEq,wEq]; simp only [metaTable,alloc.vec.Vec.from_val,List.length_map,xm.1]; rfl
  · rw [dEq,wEq]; intro j hj z hz
    let m := draftMeta draft j z
    obtain ⟨root,height⟩ := xmss_location draft tree leaf layers xm j z hj hz
    obtain ⟨bound,fit,room,children⟩ := owned.xmss j hj z hz
    refine ⟨root,height,bound,?_,?_,room,?_⟩
    · change (draftMeta draft j z).height.val≤9; rw [height]; exact (Nat.le_of_lt hz).trans pn.valid.hp_le
    · rw [(physical_rows h Key.xmssSlots (fun _ => rfl) _).1]; exact fit
    · intro c hc
      change c<2^m.split.val at hc
      exact readAt .xmssSlots (fun _ => rfl) (fun _ _ => rfl) draft.xmss_slot_count (m.slot_start.val+c) (by  change m.slot_start.val+2^m.split.val≤draft.xmss_slot_count.val at fit; omega) _ (children c hc)
  · intro m hm
    obtain ⟨tr,z,sub,room,fit,count,children⟩ := owned.splits m hm
    refine ⟨tr,z,sub,count,?_,room,?_⟩
    · simpa [physicalTable,alloc.vec.Vec.length] using fit
    · intro c hc
      exact readAt .forsSplit (fun _ => rfl) (fun _ _ => rfl) draft.fors_split_count (m.slot_start.val+c) (by omega) _ (children c hc)
  · have bits : p.k.val*p.a.val≤8*md.length := by change md.length=(p.k.val*p.a.val+7)/8 at digest; omega
    have ap : 1≤p.a.val := pn.valid.a_pos
    have az : p.a.val≤14 := pn.valid.a_le
    obtain ⟨digits,ran,decs,len,vals⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec md p.a (UScalar.cast .Usize p.k)
      (by omega) (by simpa using bits))
    change _root_.slhdsa.util.base_2b md p.a (UScalar.cast .Usize p.k)=ok draft.fors_indices at decoder
    rw [decoder] at ran
    cases Result.ok_injective ran
    apply forest_coverage_from_fields h (stagedParams p) md sk seed a draft.fors_split_meta forest direct draft.fors_indices
    · simpa [stagedParams] using decs
    · simpa [stagedParams] using len
    · intro t ht c hc
      rcases owned.fors t ht c hc with owner|merged
      · left
        obtain ⟨v,cell,eq⟩ := field_some h Key.forsDirect (fun _ => rfl) (fun _ _ => rfl) _ (emit owner)
        refine ⟨v,by simpa [stagedParams,p] using cell,?_⟩
        cases c <;> exact eq
      · exact Or.inr merged

open _root_.slhdsa.ParallelXmssTicket _root_.slhdsa.ParallelRawChunks

/-- Only source work item membership is required. The checked planners derive row
bounds, interval coverage, sibling indices and the physical table dimensions. -/
structure TicketOwnership (d : WorkerSetup.Draft) (tree : U64) (leaf : U32) : Prop where
  leaves : ∀ j<d.leaf_pk_count.val, let q := _root_.ParallelSigning.loc specialization.p.hp.val tree.val leaf.val j
    Planned d (.leafPks j) (.xmss (_root_.ParallelSigning.addr j q.1) q.2 0)
  xmss : ∀ j<specialization.p.d.val,∀ z<specialization.p.hp.val,
    let m := draftMeta d j z
    let q := _root_.ParallelSigning.loc specialization.p.hp.val tree.val leaf.val j
    ∀ c<2^m.split.val, Planned d (.xmssSlots (m.slot_start.val+c))
      (.xmss (_root_.ParallelSigning.addr j q.1) (m.root_idx.val*2^m.split.val+c) (m.height.val-m.split.val))
  splits : ∀ m∈d.fors_split_meta.val, ∀ c<m.chunks.val, Planned d (.forsSplit (m.slot_start.val+c)) (.fors (m.root_idx.val*m.chunks.val+c) m.sub_h.val)
  fors : ∀ t<specialization.p.k.val,∀ c≤specialization.p.a.val,
    Planned d (.forsDirect (t*(1+specialization.p.a.val)+c)) (positionField specialization.p d.fors_indices t c) ∨
    ∃ m∈d.fors_split_meta.val, m.tree.val=t ∧ c=m.height.val+1

private theorem slot_owner (w n i : Nat) (hi : i<offset w n) :
    ∃ q<n, ∃ c<2^depth w (q%w), offset w q+c=i := by
  induction n generalizing i with
  | zero => simp [offset,slots] at hi
  | succ n ih =>
    by_cases old : i<offset w n
    · obtain ⟨q,live,c,inside,eq⟩ := ih i old; exact ⟨q,by omega,c,inside,eq⟩
    · have eq : offset w (n+1)=offset w n+2^depth w (n%w) := by
        simp [offset,slots,List.range_succ,group]
      exact ⟨n,by omega,i-offset w n,by omega,by omega⟩

private theorem geometry (d : WorkerSetup.Draft) (tree : U64) (leaf : U32) (below : leaf.val<2^specialization.p.hp.val)
    (maxW : specialization.p.hp.val≤9)
    (layers : LayerTable specialization.p.hp.val tree.val leaf.val specialization.p.d.val (nativeLayers d.layers1))
    (xm : WorkerSetup.XmssLayout d.layers1 specialization.p.hp.val (specialization.p.d.val*specialization.p.hp.val) d.xmss_meta1 d.xmss_slot_count)
    (j z : Nat) (layer : j<specialization.p.d.val) (row : z<specialization.p.hp.val) :
    let m := draftMeta d j z
    let w := specialization.p.hp.val
    m.slot_start.val=offset w (j*w+z) ∧ m.split.val=depth w z ∧ m.split.val≤m.height.val ∧
    m.slot_start.val+2^m.split.val≤d.xmss_slot_count.val ∧ (m.root_idx.val+1)*2^m.split.val≤2^32 := by
  intro m w
  have pos : 0<w := by omega
  have hi : j*w+z<specialization.p.d.val*w := by
    have := Nat.mul_le_mul_right w layer
    rw [Nat.succ_mul] at this; omega
  obtain ⟨li,_,start,split,rootAt,height⟩ := xm.2.2 _ hi
  have modz : (j*w+z)%w=z := by simp [Nat.add_mod]; exact Nat.mod_eq_of_lt row
  have mi : m=nativeMeta d.xmss_meta1.val[j*w+z]! := by
    have bounds : j*w+z<d.xmss_meta1.val.length := by rw [xm.1]; exact hi
    simp [m,draftMeta,metaTable,alloc.vec.Vec.from_val,getElem!_pos,bounds,w]
  have s : m.slot_start.val=offset w (j*w+z) := by rw [mi]; exact start
  have dep : m.split.val=depth w z := by rw [mi]; exact split.trans (congrArg (depth w) modz)
  have h : m.height.val=z := by rw [mi]; exact height.trans modz
  have rootAt' : m.root_idx.val=root (_root_.ParallelSigning.loc w tree.val leaf.val j).2 z := by
    obtain ⟨li,read,_,_,rootAt,_⟩ := xm.2.2 _ hi
    have div : (j*w+z)/w=j := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt row,Nat.zero_add]
    change d.layers1.val[(j*w+z)/w]?=some li at read
    rw [div] at read
    obtain ⟨jl,e⟩ := List.getElem?_eq_some_iff.mp read
    have loc := layers.2 j layer
    have st : (nativeLayers d.layers1).val[j]! = (nativeAddress li.1,li.2) := by
      simp [nativeLayers,alloc.vec.Vec.from_val,getElem!_pos,jl,e]
    rw [st] at loc
    have pick := congrArg Prod.snd loc
    change li.2.val=(_root_.ParallelSigning.loc w tree.val leaf.val j).2 at pick
    rw [mi,←pick]; exact rootAt.trans (congrArg (root li.2.val) modz)
  refine ⟨s,dep,by rw [dep,h];exact Nat.sub_le ..,?_,?_⟩
  · rw [s,dep,xm.2.1]
    change offset w (j*w+z)+2^depth w z≤(slots w (specialization.p.d.val*w)).length
    simpa only [modz] using @room w _ _ hi
  · rw [rootAt',dep]
    let l := (_root_.ParallelSigning.loc w tree.val leaf.val j).2
    have lb : l<2^w := leaf_bounded w tree.val leaf.val j below
    let ch := 2^depth w z
    have positive : 0<ch := Nat.two_pow_pos _
    have hb := chunk_bound w l z (ch-1) maxW row lb (by omega)
    change (root l z*ch+(ch-1)+1)*2^(z-depth w z)≤512 at hb
    have p := Nat.le_mul_of_pos_right (root l z*ch+(ch-1)+1) (Nat.two_pow_pos (z-depth w z))
    change (root l z+1)*ch≤2^32
    rw [Nat.add_mul,Nat.one_mul]; omega

theorem prepared_ownership {N} (d : WorkerSetup.Draft) (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (md : Slice U8) (pn : _root_.slhdsa.PN specialization.p N)
    (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (below : leaf.val<2^specialization.p.hp.val)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,d)))
    (tickets : TicketOwnership d tree leaf) : DraftOwnership d tree leaf := by
  let p := specialization.p
  let w := p.hp.val
  have wl : 0<w := pn.valid.hp_pos
  have xm := WorkerSetup.prepared_xmss N (stagedParams p) pn.valid.hp_le md tree leaf pol d built
  have layers := (WorkerSetup.prepared_inputs (stagedParams p) pn.valid.hp_le md tree leaf pol d built).1
  have forest := WorkerSetup.prepared_forest (stagedParams p) pn md digest tree leaf pol d built
  have ap : 1≤p.a.val := pn.valid.a_pos
  have am : p.a.val≤14 := pn.valid.a_le
  have bits : p.k.val*p.a.val≤8*md.length := by change md.length=(p.k.val*p.a.val+7)/8 at digest; omega
  obtain ⟨choices,ran,_,sz,small⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec md p.a (UScalar.cast .Usize p.k) (by omega) (by simpa using bits))
  have decoded := (WorkerSetup.prepared_inputs (stagedParams p) pn.valid.hp_le md tree leaf pol d built).2.1
  change _root_.slhdsa.util.base_2b md p.a (UScalar.cast .Usize p.k)=ok d.fors_indices at decoded
  rw [decoded] at ran; cases Result.ok_injective ran
  have sz' : d.fors_indices.length=p.k.val := by simpa using sz
  have geom := geometry d tree leaf below pn.valid.hp_le layers xm
  refine ⟨tickets.leaves,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,c,hc,eq⟩ := slot_owner w (p.d.val*w) i (xm.2.1 ▸ hi)
    let j := q/w
    let z := q%w
    have hj : j<p.d.val := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hz : z<w := Nat.mod_lt _ wl
    have coord : j*w+z=q := by simpa only [Nat.mul_comm] using Nat.div_add_mod q w
    obtain ⟨start,dep,_⟩ := geom j z hj hz
    change (draftMeta d j z).slot_start.val=offset w (j*w+z) at start
    have num : c<2^(draftMeta d j z).split.val := by rw [dep]; exact hc
    have row := tickets.xmss j hj z hz c num
    rw [start,coord,eq] at row
    exact ⟨_,row⟩
  · intro i hi
    have mem : i∈d.fors_split_meta.val.flatMap (fun m => List.range' m.slot_start.val m.chunks.val) := forest.intervals ▸ List.mem_range.mpr hi
    obtain ⟨m,hm,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨low,high⟩ := List.mem_range'_1.mp inside
    have range : i-m.slot_start.val<m.chunks.val := by omega
    have row := tickets.splits m hm (i-m.slot_start.val) range
    rw [Nat.add_sub_cancel' low] at row
    exact ⟨_,row⟩
  · intro j hj z hz
    obtain ⟨_,_,sub,fit,room⟩ := geom j z hj hz
    exact ⟨sub,fit,room,tickets.xmss j hj z hz⟩
  · intro m hm
    obtain ⟨tree,height,lower,sibling,count,fit⟩ := forest.record m hm
    have chosen : d.fors_indices.val[m.tree.val]!.val<2^p.a.val := by
      rw [getElem!_pos d.fors_indices.val _ tree]; exact small _ (List.getElem_mem tree)
    have lim := _root_.slhdsa.ParallelForsTicket.sibling_room d.fors_indices p.a m.height m.tree.val am height
      (by rw [sz'];exact pn.valid.k_le) tree chosen
    change (_root_.slhdsa.ForsDriver.sibling d.fors_indices.slice p.a m.tree.val m.height.val+1)*2^m.height.val≤1048576 at lim
    have le := Nat.mul_le_mul_left (_root_.slhdsa.ForsDriver.sibling d.fors_indices.slice p.a m.tree.val m.height.val+1)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le m.height.val m.sub_h.val))
    refine ⟨tree.trans_eq sz',height,lower.le,?_,fit,count,tickets.splits m hm⟩
    change m.root_idx.val=_root_.slhdsa.ForsDriver.sibling d.fors_indices.slice p.a m.tree.val m.height.val at sibling
    rw [sibling]; omega
  · intro t ht c hc
    rcases tickets.fors t ht c hc with job|⟨m,hm,tree,col⟩
    · exact Or.inl job
    · exact Or.inr ⟨m,hm,tree,col,tree ▸ (forest.record m hm).2.2.2.1⟩

/-- The complete ticket ownership is a consequence of a successful source setup.
Every membership is in the actual combined work queue. -/
theorem prepared_ticket_ownership {N} (d : WorkerSetup.Draft) (forest : Usize) (md : Slice U8)
    (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy) (pn : _root_.slhdsa.PN specialization.p N)
    (below : leaf.val<2^specialization.p.hp.val)
    (length : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (allocated : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,d))) :
    TicketOwnership d tree leaf := by
  let p := specialization.p
  let w := p.hp.val
  obtain ⟨split,order⟩ := prepared_split_children d forest md tree leaf pol built pn length allocated
  obtain ⟨initial,before,forestRun⟩ := WorkerSetup.prepared_xmss_prefix (stagedParams p) pn md tree leaf below pol d built
  obtain ⟨kept,_⟩ := order initial forestRun
  obtain ⟨leaves,subtrees⟩ := before.members kept
  have tab := (WorkerSetup.prepared_inputs (stagedParams p) pn.valid.hp_le md tree leaf pol d built).1
  have xm := WorkerSetup.prepared_xmss N (stagedParams p) pn.valid.hp_le md tree leaf pol d built
  change LayerTable w tree.val leaf.val p.d.val (nativeLayers d.layers1) at tab
  have len : d.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  have pos : 0<w := pn.valid.hp_pos
  have coords (j : Nat) (hj : j<p.d.val) :
      (_root_.slhdsa.adrsS (nativeAddress d.layers1.val[j]!.1),d.layers1.val[j]!.2.val)=
      (_root_.ParallelSigning.addr j (_root_.ParallelSigning.loc w tree.val leaf.val j).1,(_root_.ParallelSigning.loc w tree.val leaf.val j).2) := by
    have live : j<d.layers1.val.length := len ▸ hj
    simpa [nativeLayers,getElem!_pos,live] using tab.2 j hj
  refine ⟨?_,?_,split,prepared_fors_fields d md tree leaf pol pn length built⟩
  · intro j hj
    have dims := WorkerSetup.prepared_dimensions (stagedParams p) (by have v : 2≤p.d.val := pn.valid.d_ge;change 0<p.d.val;omega)
      pn.valid.a_le md tree leaf pol d built
    have jd : j<p.d.val := by have count : d.leaf_pk_count.val+1=p.d.val := dims.1;omega
    have j16 : (⟨BitVec.ofNat 16 j⟩ : U16).val=j := by
      change j%2^16=j
      have up : p.d.val≤22 := pn.valid.d_le
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨WorkerSetup.leafJob j,leaves _ hj,?_⟩
    have base := congrArg Prod.fst (coords j jd)
    have idx := congrArg Prod.snd (coords j jd)
    dsimp only at base idx
    simp only [WorkerSetup.leafJob,positions,j16,base,idx,List.mem_singleton] <;> rfl
  · intro j hj z hz
    let q := j*w+z
    let m := draftMeta d j z
    have div : q/w=j := by dsimp [q];rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hz,Nat.zero_add]
    have modz : q%w=z := by dsimp [q];simp [Nat.add_mod];exact Nat.mod_eq_of_lt hz
    obtain ⟨start,dep,_,_,_⟩ := geometry d tree leaf below pn.valid.hp_le tab xm j z hj hz
    obtain ⟨idx,height⟩ := xmss_location d tree leaf tab xm j z hj hz
    dsimp only
    intro c active
    have hi : q<d.layers1.val.length*w := by
      rw [len]; change j*w+z < p.d.val*w
      have order := Nat.mul_le_mul_right w (show j+1≤p.d.val from hj)
      rw [Nat.succ_mul] at order; change z<w at hz; omega
    obtain ⟨job,mem,l,x,h,s,tag,ly,num,level,dest⟩ := subtrees q hi c (by change c<2^depth w (q%w); rw [modz]; exact dep ▸ active)
    change l.val=q/w at ly
    change x.val=root (WorkerSetup.selectedIndex d.layers1 (q/w)).val (q%w)*2^depth w (q%w)+c at num
    change h.val=q%w-depth w (q%w) at level
    change s.val=offset w q+c at dest
    rw [div] at ly
    have select := WorkerSetup.selectedIndex_loc (p:=stagedParams p) tab j (len ▸ hj)
    rw [div,modz,select] at num
    rw [modz] at level
    have base := congrArg Prod.fst (coords j hj); dsimp only at base
    refine ⟨job,mem,?_⟩
    change (_,_ )∈positions d job
    simp only [positions,tag,List.mem_singleton,ly,base,num,level,dest,start,dep,height,idx,w,p] <;> rfl

/-- The successful queue preparation and the joined phase-one run establish every
physical input required by the actual reducer from public ticket ownership. -/
theorem prepared_reducer_inputs {N} (draft : WorkerSetup.Draft) (forest total : Usize)
    (a : address.Adrs) (md : Slice U8) (sk seed : Array U8 N) (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) (permutation : jobs.val.Perm draft.jobs.val)
    (size : jobs.length=total.val)
    {lift : ParallelWorkerInterleave.Program (Shared N) Unit → ParallelWorkerInterleave.Program (Shared N) Unit}
    {h threads} (ready : ParallelPhaseOne.Mixed.ReadyAt lift
      (draftPlan draft forest total a (stagedParams specialization.p) md sk seed jobs size) h threads)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (leafBound : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (direct : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (owned : TicketOwnership draft tree leaf)
    (shapes : ∀ item∈draft.jobs.val,RowShape draft forest item)
    (features : ∀ item∈draft.jobs.val,RowFeature item) :
    ReducerInputs h (stagedParams specialization.p) md sk seed a tree leaf draft.layers1 draft.xmss_meta1 draft.fors_split_meta
      (physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
      (physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
      (physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count)
      draft.d draft.hp draft.leaf_pk_count draft.fors_stride forest := by
  have bits : specialization.p.k.val*specialization.p.a.val≤8*md.length := by omega
  have dims := WorkerSetup.prepared_dimensions (stagedParams specialization.p) (by have h : 2≤specialization.p.d.val := pn.valid.d_ge; change 0<specialization.p.d.val; omega)
    pn.valid.a_le md tree leaf pol draft built
  apply inputs_from_positions draft forest h md sk seed a tree leaf pol built pn domain leafBound digest direct dims
    (prepared_ownership draft tree leaf pol md pn digest leafBound built owned)
  exact prepared_reducer_fields draft forest total a md sk seed tree leaf pol built jobs permutation size ready pn domain bits shapes REDUCER_FEATURES
