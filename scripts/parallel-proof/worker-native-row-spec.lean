/-- Read the typed payload of a phase-one node as the FIPS byte string. -/
def byteField {N : Usize} (w : Publication N) : Key × Spec.Bytes :=
  (w.key,match w.key,w.value with
    | .xmssSlots _,v | .leafPks _,v | .forsDirect _,v | .forsSplit _,v => _root_.slhdsa.bytes v.val
    | _,_ => [])

/-- Physical addresses and FIPS 205 values of the complete work item, in
publication order. Node arguments come from the draft consumed by the worker. -/
def expectedRows {N : Usize} (d : WorkerSetup.Draft) (addr : address.Adrs) (sk seed : Array U8 N)
    (item : shake.slh.parallel.WorkItem) : List (Key × Spec.Bytes) :=
  let p := specialization.p
  let xnode := fun (layer : U16) (i z : Nat) => Spec.xmssNode (_root_.slhdsa.Shake.params p)
    (_root_.slhdsa.bytes sk.val) i z (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress d.layers1.val[layer.val]!.1))
  let fnode := fun (i z : Nat) => Spec.forsNode (_root_.slhdsa.Shake.params p)
    (_root_.slhdsa.bytes sk.val) i z (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr))
  let field := _root_.slhdsa.ParallelLowFors.field p sk seed (nativeAddress addr) d.fors_indices
  let path := fun t j => _root_.slhdsa.ForsDriver.sibling d.fors_indices.slice p.a t j
  let direct := fun t c => Key.forsDirect (t*d.fors_stride.val+c)
  match item.kind with
  | .XmssSubtree l i z s => [(.xmssSlots s.val,xnode l i.val z.val)]
  | .XmssLeafPk l => [(.leafPks l.val,xnode l d.layers1.val[l.val]!.2.val 0)]
  | .ForsNodeDirect i z s => [(.forsDirect s.val,fnode i.val z.val)]
  | .ForsNodeSplit i z s => [(.forsSplit s.val,fnode i.val z.val)]
  | .ForsTreeLow t low =>
    [(direct t.val 0,field t.val 0)] ++ (List.range low.val).flatMap
      (fun j => [(direct t.val (j+1),field t.val (j+1))])
  | .ForsShakeLow first active low =>
    let column := fun c => (List.range active.val).flatMap fun l =>
      [(direct (first.val+l) c,field (first.val+l) c)]
    column 0 ++ (List.range low.val).flatMap (fun j => column (j+1))
  | .ForsShakeDirect f n z => (List.range n.val).flatMap fun l =>
    [(direct (f.val+l) (1+z.val),fnode (path (f.val+l) z.val) z.val)]
  | .ForsShakeSplit f n h sub chunk base chunks => (List.range n.val).flatMap fun l =>
    [(.forsSplit (base.val+l*chunks.val+chunk.val),
      fnode (path (f.val+l) h.val*2^(h.val-sub.val)+chunk.val) sub.val)]

/-- Bounds allow Rust's checked indexing, shifts and target hash selection.
They refer only to the inputs and dimensions, including the actual split and
lane shape. -/
def RowShape (draft : WorkerSetup.Draft) (forest : Usize) (item : shake.slh.parallel.WorkItem) : Prop :=
  let a := specialization.p.a.val
  let stride := draft.fors_stride.val
  let batch := fun (f : U16) (n : U8) => 0<n.val ∧ n.val≤WIDTH ∧ f.val+n.val≤draft.fors_indices.length
  match item.kind with
  | .XmssSubtree l i z s => l.val<draft.layers1.length ∧ s.val<draft.xmss_slot_count.val ∧ (i.val+1)*2^z.val≤512
  | .XmssLeafPk l => l.val<draft.layers1.length ∧ l.val<draft.leaf_pk_count.val ∧ draft.layers1.val[l.val]!.2.val+1≤512
  | .ForsNodeDirect i z s => s.val<forest.val ∧ z.val≤14 ∧ (i.val+1)*2^z.val≤1048576
  | .ForsNodeSplit i z s => s.val<draft.fors_split_count.val ∧ z.val≤14 ∧ (i.val+1)*2^z.val≤1048576
  | .ForsTreeLow t h => t.val<draft.fors_indices.length ∧ h.val≤a ∧ t.val*stride+h.val<forest.val
  | .ForsShakeLow f n h => batch f n ∧ h.val≤a ∧ ((WIDTH#usize)≠8#usize ∨ h.val≤3) ∧
      ∀ l<n.val, (f.val+l)*stride+h.val<forest.val
  | .ForsShakeDirect f n h => batch f n ∧ h.val<a ∧ ((WIDTH#usize)≠8#usize ∨ h.val<3) ∧
      ∀ l<n.val, (f.val+l)*stride+1+h.val<forest.val
  | .ForsShakeSplit f n h sub c base chunks => batch f n ∧ h.val<a ∧ sub.val≤h.val ∧ c.val<2^(h.val-sub.val) ∧
      ((WIDTH#usize)≠8#usize ∨ sub.val<3) ∧ ∀ l<n.val, base.val+l*chunks.val+c.val<draft.fors_split_count.val

private theorem same_range {T : Type} {n : Nat} {f g : Nat → List T} (eq : ∀ j<n, f j=g j) :
    (List.range n).flatMap f=(List.range n).flatMap g := List.flatMap_congr (fun j mem => eq _ (List.mem_range.mp mem))

private theorem field_direct (i : Nat) (v : Array U8 N) :
    byteField (directRow i v)=(Key.forsDirect i,_root_.slhdsa.bytes v.val) := rfl

private theorem field_split (i : Nat) (v : Array U8 N) :
    byteField (splitRow i v)=(Key.forsSplit i,_root_.slhdsa.bytes v.val) := rfl

/-- Only the grouped work items call the horizontal SHAKE kernel. -/
def RowFeature (item : shake.slh.parallel.WorkItem) : Prop :=
  match item.kind with
  | .ForsShakeLow .. | .ForsShakeDirect .. | .ForsShakeSplit .. => TARGET_FEATURE
  | _ => True

/-- One theorem for all eight work kinds, usable at the mixed last finisher.
Both the exact typed receipt and every FIPS byte follow from the real input
rows and the bounds of this source work item. -/
theorem physical_fips_receipt {N : Usize} (d : WorkerSetup.Draft) (forest : Usize)
    (addr : address.Adrs) (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem)
    (hp : _root_.slhdsa.PN specialization.p N) (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (count : d.fors_indices.length≤35) (digits : ∀ t<d.fors_indices.length, d.fors_indices.val[t]!.val<2^specialization.p.a.val)
    (shape : RowShape d forest item) ITEM_GUARD :
    ∃ ws bound, (∀ budget≥bound, (physicalRowJob d forest addr sk seed item).receipt budget=ok (ws,())) ∧
      ws.map byteField = expectedRows d addr sk seed item := by
  cases kind : item.kind with
  | XmssSubtree l i z s =>
    obtain ⟨inside,fits,room⟩ := (by simpa only [RowShape,kind] using shape :
      l.val<d.layers1.length ∧ s.val<d.xmss_slot_count.val ∧ (i.val+1)*2^z.val≤512)
    obtain ⟨row,value,result⟩ := xmss_subtree_fips_row d forest addr sk seed item l i z s kind hp inside fits room
    exact ⟨_,0,fun budget _ => result budget,by simp [expectedRows,kind,byteField,value]⟩
  | XmssLeafPk l =>
    simp only [RowShape,kind] at shape
    obtain ⟨row,value,result⟩ := xmss_leaf_fips_row d forest addr sk seed item l kind hp shape.1
      (by rw [U16.cast_Usize_val_eq]; exact shape.2.1) (by simpa using shape.2.2)
    exact ⟨_,0,fun budget _ => result budget,by simp [expectedRows,kind,byteField,value,U16.cast_Usize_val_eq]⟩
  | ForsNodeDirect i z s =>
    simp only [RowShape,kind] at shape
    obtain ⟨row,value,result⟩ := fors_direct_fips_row d forest addr sk seed item i z s kind hp dom shape.2.1 shape.1 shape.2.2
    exact ⟨_,0,fun budget _ => result budget,by simp [expectedRows,kind,byteField,value]⟩
  | ForsNodeSplit i z s =>
    simp only [RowShape,kind] at shape
    obtain ⟨row,value,result⟩ := fors_split_fips_row d forest addr sk seed item i z s kind hp dom shape.2.1 shape.1 shape.2.2
    exact ⟨_,0,fun budget _ => result budget,by simp [expectedRows,kind,byteField,value]⟩
  | ForsTreeLow t h =>
    simp only [RowShape,kind] at shape
    obtain ⟨secret,rows,key,path,result⟩ := scalar_low_fips_rows d forest addr sk seed item t h kind hp dom count
      shape.1 (digits _ shape.1) shape.2.1 shape.2.2
    refine ⟨_,h.val+1,fun budget enough => result budget (by omega),?_⟩
    simp only [expectedRows,kind,List.singleton_append,List.map_cons,List.map_flatMap,List.range_eq_range'.symm,
      field_direct,Nat.add_zero,_root_.slhdsa.ParallelLowFors.field,key,List.cons.injEq,true_and]
    apply same_range
    intro j hj
    simp [field_direct,path j hj,Nat.add_assoc,Nat.add_comm]
  | ForsShakeDirect f n z =>
    simp only [RowShape,kind] at shape
    obtain ⟨⟨pos,w,cap⟩,below,guard,fits⟩ := shape
    obtain ⟨rows,values,result⟩ := group_direct_fips_rows d forest addr sk seed item f n z kind hp dom count digits pos w cap
      below guard fits GROUP_FEATURE
    refine ⟨_,n.val+1,fun budget enough => result budget (by omega),?_⟩
    simp only [expectedRows,kind,List.map_flatMap,←List.range_eq_range']
    apply same_range
    intro l hl
    simp [field_direct,Nat.add_assoc]
    simpa [sibling,core.convert.num.FromU32U8.from_val_eq] using values l hl
  | ForsShakeSplit f n h z c base chunks =>
    simp only [RowShape,kind] at shape
    obtain ⟨⟨pos,w,cap⟩,below,lower,part,guard,fits⟩ := shape
    obtain ⟨rows,values,result⟩ := group_split_fips_rows d forest addr sk seed item f n h z c base chunks kind hp dom
      count digits pos w cap below lower part guard fits GROUP_FEATURE
    refine ⟨_,n.val+1,fun budget enough => result budget (by omega),?_⟩
    simp only [expectedRows,kind,List.map_flatMap,←List.range_eq_range']
    apply same_range
    intro l hl
    simp [field_split]
    simpa [sibling,core.convert.num.FromU32U8.from_val_eq] using values l hl
  | ForsShakeLow f n h =>
    simp only [RowShape,kind] at shape
    obtain ⟨⟨pos,w,cap⟩,height,guard,fits⟩ := shape
    obtain ⟨secrets,rows,first,path,result⟩ := group_low_fips_rows d forest addr sk seed item f n h kind hp dom count digits
      pos w cap height guard fits GROUP_FEATURE
    refine ⟨_,max n.val h.val+1,fun budget enough => result budget (by omega),?_⟩
    simp only [expectedRows,kind,List.map_append,List.map_flatMap,←List.range_eq_range']
    congr 1
    · apply same_range; intro l hl; simp [field_direct]; simpa using first l hl
    · apply same_range; intro j hj; apply same_range
      intro l hl; simp [field_direct,Nat.add_assoc,Nat.add_comm]; simpa [Nat.add_comm] using path j hj l hl

def heapField {N : Usize} (h : Shared N) (key : Key) : Option Spec.Bytes :=
  (h.cells key).map (fun value => (byteField (N:=N) ⟨key,value⟩).2)

/-- At the last-finisher cut, every FIPS field contributed by this actual
physical ticket is readable from the same heap passed to the reducer. -/
theorem mixed_fips_fields {N : Usize} {J : Type} {p : ParallelPhaseOne.Plan N J}
    {d : ParallelPhaseOne.Mixed.Dispatch p} (i : Fin p.total.val)
    {lift : ParallelWorkerInterleave.Program (Shared N) Unit → ParallelWorkerInterleave.Program (Shared N) Unit}
    {h threads} (ready : ParallelPhaseOne.Mixed.ReadyAt lift d h threads)
    (draft : WorkerSetup.Draft) (forest : Usize) (addr : address.Adrs) (sk seed : Array U8 N)
    (item : shake.slh.parallel.WorkItem) (job : d.jobAt i = physicalRowJob draft forest addr sk seed item)
    (hp : _root_.slhdsa.PN specialization.p N) (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (count : draft.fors_indices.length≤35)
    (digits : ∀ t<draft.fors_indices.length, draft.fors_indices.val[t]!.val<2^specialization.p.a.val)
    (shape : RowShape draft forest item) ITEM_GUARD :
    ∀ k v, (k,v) ∈ expectedRows draft addr sk seed item → heapField h k = some v := by
  obtain ⟨n,actual,stored⟩ := ready.2.2.1 i
  rw [job] at actual
  obtain ⟨ws,m,checked,fields⟩ := physical_fips_receipt draft forest addr sk seed item hp dom count digits shape ITEM_FEATURE
  have same := StableReceipt.unique actual checked
  rw [←same] at fields
  intro k v found
  rw [←fields,List.mem_map] at found
  obtain ⟨w,member,eq⟩ := found
  have pub : h.cells w.key = some w.value := stored w member
  have sameKey := congrArg Prod.fst eq
  change w.key=k at sameKey
  subst k
  simp only [heapField, pub,Option.map_some]
  exact congrArg some (congrArg Prod.snd eq)

/-- Flattening the four typed tables in their planner order yields exactly
the source work item's physical destination projection. -/
def flattened (xmss leaves direct : Nat) (key : Key) : Nat :=
  match key with
  | .xmssSlots i => i | .leafPks i => xmss+i
  | .forsDirect i => xmss+leaves+i | .forsSplit i => xmss+leaves+direct+i
  | _ => 0

theorem expected_physical_fields {N : Usize} (draft : WorkerSetup.Draft) (forest : Usize)
    (addr : address.Adrs) (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem) :
    (expectedRows draft addr sk seed item).map
      (fun row => (flattened draft.xmss_slot_count.val draft.leaf_pk_count.val forest.val row.1,())) =
      WorkerSetup.physicalFields draft forest.val item := by
  cases kind : item.kind <;>
    simp [WorkerSetup.physicalFields,WorkerSetup.destination,_root_.slhdsa.WorkerSetup.Destination.slots,
      expectedRows,kind,flattened,List.range_succ_eq_map,List.map_flatMap,List.flatMap_map,List.map_map,
      Function.comp_def,Nat.add_assoc]
  all_goals simp only [List.map_eq_flatMap]

/-- Instantiate the certified parallel callback with the exact draft inputs,
sorted tickets and physically allocated tables used by the caller. -/
abbrev draftPlan {N : Usize} (draft : WorkerSetup.Draft) (forest total : Usize)
    (addr : address.Adrs) (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) (size : jobs.length=total.val) :=
  recordedPlan draft.d draft.hp draft.leaf_pk_count draft.fors_stride total specialization.p.a
    addr p md sk seed jobs draft.layers1 draft.fors_indices draft.xmss_meta1 draft.fors_split_meta
    (physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
    (physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
    (physicalTable N .forsDirect _ (fun _ => rfl) forest)
    (physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count)
    (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots) size

/-- Any legal schedule reaching the reducer has all expected FIPS rows from
the sorted source queue. Neither the resulting receipts nor the ticket's
identity relative to the actual dispatch are premises. -/
theorem draft_reducer_fields {N : Usize} (draft : WorkerSetup.Draft) (forest total : Usize)
    (addr : address.Adrs) (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) (size : jobs.length=total.val)
    {lift : ParallelWorkerInterleave.Program (Shared N) Unit → ParallelWorkerInterleave.Program (Shared N) Unit}
    {h threads} (ready : ParallelPhaseOne.Mixed.ReadyAt lift (draftPlan draft forest total addr p md sk seed jobs size) h threads)
    (hp : _root_.slhdsa.PN specialization.p N) (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (count : draft.fors_indices.length≤35)
    (digits : ∀ t<draft.fors_indices.length, draft.fors_indices.val[t]!.val<2^specialization.p.a.val)
    (shapes : ∀ item∈jobs.val, RowShape draft forest item) JOBS_GUARD :
    ∀ item∈jobs.val, ∀ k v, (k,v)∈expectedRows draft addr sk seed item → heapField h k = some v := by
  intro item member
  obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp member
  have ticket : i<total.val := by rw [←size]; exact inside
  exact mixed_fips_fields ⟨i,ticket⟩ ready draft forest addr sk seed _ rfl hp dom count digits
    (shapes _ (List.getElem_mem inside)) JOB_FEATURE

/-- The source preparation computes the digit bounds required by each
physical work item. The sorter can return any permutation of its input. -/
theorem prepared_reducer_fields {N : Usize} (draft : WorkerSetup.Draft) (forest total : Usize)
    (addr : address.Adrs) (md : Slice U8) (sk seed : Array U8 N)
    (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf = ok (some (pol,draft)))
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) (permutation : jobs.val.Perm draft.jobs.val)
    (size : jobs.length=total.val)
    {lift : ParallelWorkerInterleave.Program (Shared N) Unit → ParallelWorkerInterleave.Program (Shared N) Unit}
    {h threads} (ready : ParallelPhaseOne.Mixed.ReadyAt lift
      (draftPlan draft forest total addr (stagedParams specialization.p) md sk seed jobs size) h threads)
    (hp : _root_.slhdsa.PN specialization.p N) (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (bits : specialization.p.k.val*specialization.p.a.val≤8*md.length)
    (shapes : ∀ item∈draft.jobs.val, RowShape draft forest item) DRAFT_GUARD :
    ∀ item∈draft.jobs.val, ∀ k v, (k,v)∈expectedRows draft addr sk seed item → heapField h k = some v := by
  have decoded := (WorkerSetup.prepared_inputs (stagedParams specialization.p) hp.valid.hp_le md tree leaf pol draft built).2.1
  have lo : 1≤specialization.p.a.val := hp.valid.a_pos
  have hi : specialization.p.a.val≤14 := hp.valid.a_le
  obtain ⟨choices,read,_,len,values⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec
    md specialization.p.a (UScalar.cast .Usize specialization.p.k) (by omega) (by simpa using bits))
  change _root_.slhdsa.util.base_2b md specialization.p.a (UScalar.cast .Usize specialization.p.k)=ok draft.fors_indices at decoded
  rw [decoded] at read
  cases Result.ok_injective read
  simp only [U32.cast_Usize_val_eq] at len
  have count := len.trans_le hp.valid.k_le
  have digits (t) (ht : t<draft.fors_indices.length) : draft.fors_indices.val[t]!.val<2^specialization.p.a.val := by
    rw [getElem!_pos draft.fors_indices.val t ht]
    exact values _ (List.getElem_mem ht)
  intro item member
  exact draft_reducer_fields draft forest total addr _ md sk seed jobs size ready hp dom count digits
    (fun item h => shapes item (permutation.mem_iff.mp h)) DRAFT_FEATURE item (permutation.mem_iff.mpr member)

def PhaseOneKey : Key → Prop
  | .xmssSlots _ | .leafPks _ | .forsDirect _ | .forsSplit _ => True
  | _ => False

private theorem expected_keys {N : Usize} (draft : WorkerSetup.Draft) (addr : address.Adrs)
    (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem) :
    ∀ row∈expectedRows draft addr sk seed item, PhaseOneKey row.1 := by
  rintro ⟨k,v⟩
  cases k <;> cases kind : item.kind <;> simp [expectedRows,kind,List.mem_flatMap,PhaseOneKey]

/-- At the reducer cut, the source phase-one queue can have published only
into the four node tables. This includes all possible WOTS output indices. -/
theorem draft_outputs_empty {N : Usize} (draft : WorkerSetup.Draft) (forest total : Usize)
    (addr : address.Adrs) (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) (size : jobs.length=total.val)
    {lift : ParallelWorkerInterleave.Program (Shared N) Unit → ParallelWorkerInterleave.Program (Shared N) Unit}
    {h threads} (ready : ParallelPhaseOne.Mixed.ReadyAt lift (draftPlan draft forest total addr p md sk seed jobs size) h threads)
    (hp : _root_.slhdsa.PN specialization.p N) (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (count : draft.fors_indices.length≤35)
    (digits : ∀ t<draft.fors_indices.length, draft.fors_indices.val[t]!.val<2^specialization.p.a.val)
    (shapes : ∀ item∈jobs.val, RowShape draft forest item) JOBS_GUARD :
    h.cells .sigFors=none ∧ h.cells .xmssAuth=none ∧ h.cells .roots=none ∧ ∀ i,h.cells (.wotsSigs i)=none := by
  have absent (key : Key) (other : ¬PhaseOneKey key) : h.cells key=none := by
    cases held : h.cells key with
    | none => rfl
    | some value =>
      exfalso
      obtain ⟨i,written⟩ := ready.2.2.2.2.2.2.2.2 key value held
      let inside : i.val<jobs.length := by rw [size]; exact i.isLt
      let item := jobs.val[i.val]'inside
      have found : item∈jobs.val := List.getElem_mem inside
      obtain ⟨ws,n,checked,fields⟩ := physical_fips_receipt draft forest addr sk seed item hp dom count digits
        (shapes item found) MEMBER_FEATURE
      obtain ⟨m,actual,_⟩ := ready.2.2.1 i
      have eq := StableReceipt.unique actual checked
      rw [←eq] at fields
      have listed := List.mem_map_of_mem (f:=byteField) written
      rw [fields] at listed
      exact other (expected_keys _ _ _ _ _ _ listed)
  exact ⟨absent _ id,absent _ id,absent _ id,fun _ => absent _ id⟩
