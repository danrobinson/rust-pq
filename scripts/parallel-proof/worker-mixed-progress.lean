namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ParallelWorkerRuntime ParallelWorkerInterleave ParallelPhaseOne ParallelDispatchWrites

/-- Each sorted physical work item terminates symbolically and its exact
publication key sequence agrees with the planner's flattened slots. -/
theorem prepared_job_receipts {N : Usize} (draft : WorkerSetup.Draft) (forest total : Usize)
    (addr : address.Adrs) (md : Slice U8) (sk seed : Array U8 N)
    (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy) (hp : _root_.slhdsa.PN specialization.p N)
    (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (mdlen : md.length=(_root_.slhdsa.Shake.params specialization.p).mdBytes) (leafBound : leaf.val<2^specialization.p.hp.val)
    (slots : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (order : sorted.val.Perm draft.jobs.val) (size : sorted.length=total.val) :
    let d := draftPlan draft forest total addr (stagedParams specialization.p) md sk seed sorted size
    ∀ i : Fin total.val, StableReceipt (d.jobAt i).receipt () ∧
      ((d.writes i).map Publication.key).map (flattened draft.xmss_slot_count.val draft.leaf_pk_count.val forest.val) =
        (WorkerSetup.physicalFields draft forest.val (sorted.val[i.val]'(by change i.val<sorted.length;rw [size];exact i.isLt))).map Prod.fst := by
  intro d i
  have ix : i.val<sorted.length := by rw [size];exact i.isLt
  let item := sorted.val[i.val]'ix
  have member : item∈draft.jobs.val := order.mem_iff.mp (List.getElem_mem ix)
  have shape := prepared_row_shapes draft forest md tree leaf pol built hp mdlen leafBound slots item member
  have valid : _root_.slhdsa.PN (nativeParams (stagedParams specialization.p)) N := by simpa [native_params_roundtrip] using hp
  have feature := prepared_row_features (stagedParams specialization.p) valid md tree leaf leafBound pol draft built item member
  have decoded := (WorkerSetup.prepared_inputs (stagedParams specialization.p) hp.valid.hp_le md tree leaf pol draft built).2.1
  have lo : 1≤specialization.p.a.val := hp.valid.a_pos
  have hi : specialization.p.a.val≤14 := hp.valid.a_le
  have bits : specialization.p.k.val*specialization.p.a.val≤8*md.length := by
    change md.length=(specialization.p.k.val*specialization.p.a.val+7)/8 at mdlen;omega
  obtain ⟨xs,res,_,len,bounds⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec md specialization.p.a
    (UScalar.cast .Usize specialization.p.k) (by omega) (by simpa using bits))
  change _root_.slhdsa.util.base_2b md specialization.p.a (UScalar.cast .Usize specialization.p.k)=ok draft.fors_indices at decoded
  rw [decoded] at res
  cases Result.ok_injective res
  simp only [U32.cast_Usize_val_eq] at len
  have digits (t) (live : t<draft.fors_indices.length) : draft.fors_indices.val[t]!.val<2^specialization.p.a.val := by
    rw [getElem!_pos draft.fors_indices.val t live];exact bounds _ (List.getElem_mem live)
  obtain ⟨ws,b,checked,rows⟩ := physical_fips_receipt draft forest addr sk seed item hp dom
    (len.trans_le hp.valid.k_le) digits shape FEATURE_ARG
  have stable : StableReceipt (d.jobAt i).receipt () := ⟨ws,b,checked⟩
  refine ⟨stable,?_⟩
  obtain ⟨bound,canonical⟩ := stable.choose_spec
  have same := StableReceipt.unique canonical checked
  have dw : d.writes i=ws := by simpa only [Mixed.Dispatch.writes,dite_eq_left stable] using same
  have locations := congrArg (List.map Prod.fst) (expected_physical_fields draft forest addr sk seed item)
  rw [←rows] at locations
  simpa only [dw,List.map_map,Function.comp_def,byteField] using locations

/-- All direct destinations reserved for the split reducer are distinct and
still empty in the actual heap where the last finisher enters reduction. -/
theorem prepared_split_available {N : Usize} (d : WorkerSetup.Draft) (forest total : Usize)
    (addr : address.Adrs) (md : Slice U8) (sk seed : Array U8 N)
    (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy) (pn : _root_.slhdsa.PN specialization.p N)
    (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,d)))
    (length : md.length=(_root_.slhdsa.Shake.params specialization.p).mdBytes) (below : leaf.val<2^specialization.p.hp.val)
    (allocated : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (order : sorted.val.Perm d.jobs.val) (size : sorted.length=total.val)
    {lift : Program (Shared N) Unit → Program (Shared N) Unit} {h threads}
    (ready : Mixed.ReadyAt lift (draftPlan d forest total addr (stagedParams specialization.p) md sk seed sorted size) h threads) :
    (d.fors_split_meta.val.map (fun m => ParallelWorkerHeap.Key.forsDirect (mergedIndex specialization.p m))).Nodup ∧
    ∀ m∈d.fors_split_meta.val, h.cells (.forsDirect (mergedIndex specialization.p m))=none := by
  let flat := flattened d.xmss_slot_count.val d.leaf_pk_count.val forest.val
  let terminal := fun m => ParallelWorkerHeap.Key.forsDirect (mergedIndex specialization.p m)
  have partitions := prepared_key_partition d forest md tree leaf pol pn below length allocated built
  obtain ⟨_,distinct,apart⟩ := List.nodup_append.mp (partitions.nodup_iff.mp List.nodup_range)
  have keys : terminalKeys d=(d.fors_split_meta.val.map terminal).map flat := by
    simp only [terminalKeys,List.map_map];apply List.map_congr_left;intro m _
    change _=d.xmss_slot_count.val+d.leaf_pk_count.val+(m.tree.val*(1+specialization.p.a.val)+1+m.height.val)
    omega
  rw [keys] at distinct apart
  have receipts := prepared_job_receipts d forest total addr md sk seed tree leaf pol pn domain built length below allocated sorted order size
  constructor
  · exact (List.pairwise_map.mp distinct).imp (fun ne eq => ne (congrArg flat eq))
  · intro m member
    cases held : h.cells (.forsDirect (mergedIndex specialization.p m)) with
    | none => rfl
    | some v =>
      exfalso
      obtain ⟨i,wrote⟩ := ready.2.2.2.2.2.2.2.2 _ _ held
      have hx := List.mem_map_of_mem (f := flat) (List.mem_map_of_mem (f := Publication.key) wrote)
      rw [(receipts i).2] at hx
      have present : flat (terminal m)∈workKeys d forest :=
        List.mem_flatMap.mpr ⟨_,order.mem_iff.mp (List.getElem_mem _),hx⟩
      have reserved := List.mem_map_of_mem (f:=flat) (List.mem_map_of_mem (f:=terminal) member)
      exact apart _ present _ reserved rfl

/-- Every successful production plan admits an actual callback schedule into
the reducer. The source partition and pool size bound discharge uniqueness
and arithmetic for all worker counts admitted by the launcher. -/
theorem prepared_reducer_reachable {N : Usize} (draft : WorkerSetup.Draft) (forest total : Usize)
    (addr : address.Adrs) (md : Slice U8) (sk seed : Array U8 N)
    (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy) (hp : _root_.slhdsa.PN specialization.p N)
    (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (mdlen : md.length=(_root_.slhdsa.Shake.params specialization.p).mdBytes) (leafBound : leaf.val<2^specialization.p.hp.val)
    (slots : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (order : sorted.val.Perm draft.jobs.val) (size : sorted.length=total.val)
    (next : Bool → Program (Shared N) Unit) (workers : Nat) (active : 0<workers)
    (workersLe : workers≤max 1 total.val) :
    let d := draftPlan draft forest total addr (stagedParams specialization.p) md sk seed sorted size
    let p := certifiedPlan draft.d draft.hp draft.leaf_pk_count draft.fors_stride total specialization.p.a
      addr (stagedParams specialization.p) md sk seed sorted draft.layers1 draft.fors_indices draft.xmss_meta1 draft.fors_split_meta
      (ParallelWorkerCounterSafety.physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
      (ParallelWorkerCounterSafety.physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
      (ParallelWorkerCounterSafety.physicalTable N .forsDirect _ (fun _ => rfl) forest)
      (ParallelWorkerCounterSafety.physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count)
      (ParallelWorkerCounterSafety.physicalSlot N .sigFors) (ParallelWorkerCounterSafety.physicalSlot N .xmssAuth)
      (ParallelWorkerCounterSafety.physicalSlot N .roots)
    ∃ h threads, Steps (fresh N) (List.replicate workers (Mixed.throughWait p.worker next)) h threads ∧
      Mixed.ReadyAt (Mixed.throughWait · next) d h threads := by
  intro d p
  let fields := fun item => (WorkerSetup.physicalFields draft forest.val item).map Prod.fst
  have info := prepared_job_receipts draft forest total addr md sk seed tree leaf pol hp dom built mdlen leafBound slots
    sorted order size
  have partitions := prepared_key_partition draft forest md tree leaf pol hp leafBound mdlen slots built
  have unique := (partitions.nodup_iff.mp List.nodup_range).sublist
    (List.prefix_append (workKeys draft forest) (terminalKeys draft)).sublist
  have dg : 2≤specialization.p.d.val := hp.valid.d_ge
  have leafCount := (WorkerSetup.prepared_dimensions (stagedParams specialization.p)
    (by change 0<specialization.p.d.val;omega) hp.valid.a_le md tree leaf pol draft built).1
  change draft.leaf_pk_count.val+1=specialization.p.d.val at leafCount
  have owns := prepared_ticket_ownership draft forest md tree leaf pol hp leafBound mdlen slots built
  obtain ⟨first,member,_⟩ := owns.leaves 0 (by omega)
  have totalSize : total.val=draft.jobs.val.length := size.symm.trans order.length_eq
  have positive : 0<total.val := totalSize ▸ List.length_pos_of_mem member
  have bounds := WorkerSetup.prepared_ticket_room (stagedParams specialization.p)
    (by simpa only [native_params_roundtrip] using hp) md tree leaf leafBound pol draft built workers
    (totalSize ▸ workersLe)
  have room : total.val+workers<2^System.Platform.numBits := by omega
  exact Mixed.reachableOfQueue d next (fun i => (info i).1) fields _ (fun i => (info i).2)
    ((order.flatMap_right fields).nodup_iff.mpr unique) workers positive active room

end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_job_receipts
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_reducer_reachable
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_split_available
