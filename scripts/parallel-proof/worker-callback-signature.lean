namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ControlFlow ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave
open ParallelWorkerCounterSafety ParallelPhaseOne Aeneas.Data.Coinductive ParallelReducerPeers ParallelDispatchWrites
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Complete scheduler refinement, from the original callbacks in a fresh
invocation to the signature bytes. The input interface concerns only setup
metadata and the first queue's rows at the derived reducer-entry cut. -/
theorem callback_signature {N : Std.Usize} (plan : Plan N J) (jobs : Mixed.Dispatch plan)
    (pn : _root_.slhdsa.PN specialization.p N)
    (md : Slice Std.U8) (sk seed : Array Std.U8 N) (a : address.Adrs) (r : Array Std.U8 N)
    (tree : Std.U64) (leaf : Std.U32) (threads : Std.Usize) (enabled : 2≤threads.val)
    (layers : alloc.vec.Vec (address.Adrs × Std.U32))
    (xm : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (fm : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (slots leaves split : NodeRefs N) (d hp leafCount stride directLen : Std.Usize)
    (reduce : plan.reduce=(interpreted.reduce (certifiedOps N) d hp leafCount stride a (stagedParams specialization.p) md seed
      layers xm fm slots leaves (physicalTable N Key.forsDirect _ (fun _ => rfl) directLen) split
      (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots)).raw)
    (workers : Nat) (final : Shared N) (out : List (Program (Shared N) Unit))
    (positive : 0<plan.total.val) (active : 0<workers) (room : plan.total.val+workers+workers<2^System.Platform.numBits)
    (wotsRoom : d.val+workers<2^System.Platform.numBits)
    (layout : ∀ h ts, Mixed.ReadyAt (Mixed.throughWait · (releasedWorker sk seed layers d)) jobs h ts →
      ReducerInputs h (stagedParams specialization.p) md sk seed a tree leaf layers xm fm slots leaves split d hp leafCount stride directLen ∧
      h.cells .sigFors=none ∧ h.cells .xmssAuth=none ∧ h.cells .roots=none ∧ ∀ i,h.cells (.wotsSigs i)=none)
    (run : Steps (fresh N) (List.replicate workers (Mixed.throughWait plan.worker (releasedWorker sk seed layers d))) final out)
    (normal : ∀ x∈out,x=pure ()) :
    let p := specialization.p
    ∃ sig, _root_.slhdsa.ParallelSignJoin.run (ok threads) (_root_.slhdsa.WorkerPayload.heapJoin final.toHeap)
      p md sk seed (nativeAddress a) r tree leaf=ok (some sig) ∧
      _root_.slhdsa.bytes sig.val = _root_.slhdsa.bytes r.val ++
        Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
          (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)) ++ Spec.htSign (_root_.slhdsa.Shake.params p)
          (Spec.forsPkFromSig (_root_.slhdsa.Shake.params p)
            (Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
              (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))
            (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))
          (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes seed.val) tree.val leaf.val := by
  let next := releasedWorker sk seed layers d
  obtain ⟨base,ts,first,cut,rest⟩ := Mixed.callback_joined jobs next positive active (by omega) run normal
  have nWorkers : ts.length=workers := by simpa using scheduler_length first
  obtain ⟨input,emptyF,emptyA,emptyR,emptyW⟩ := layout base ts cut
  obtain ⟨rs,shape,valid⟩ := ready_roles jobs next cut (by rwa [nWorkers])
  rw [shape] at rest
  have size : rs.length=workers := by simpa [shape] using nWorkers
  let after : Unit → Program (Shared N) Unit := fun _ => releasing plan next
  have normalized : Mixed.throughWait plan.reducing next = plan.reduce >>= after := by
    simp only [Mixed.throughWait,Plan.reducing,after,releasing,bind_assoc]
  rw [normalized,reduce] at rest
  obtain ⟨s,layerEq,correct,mid,roles,valid',n,phase,untouched,_,suffix⟩ :=
    reducer_outputs_cut plan next base final rs (stagedParams specialization.p) pn md sk seed a tree leaf
      layers xm fm slots leaves split d hp leafCount stride directLen (_root_.slhdsa.WidthEight.Ticket.inOrder _)
      input after out valid normal rest
  have zero : base.counts .phase2Next=0 := cut.2.2.2.2.2.2.1
  exact output_signature plan jobs.size pn md sk seed (nativeAddress a) r tree leaf input.leafBound threads enabled
    s correct layers layerEq.symm d input.depth mid final roles out (by rwa [n,size]) valid'
    ((untouched .sigFors (by simp)).trans emptyF) ((untouched .xmssAuth (by simp)).trans emptyA)
    ((untouched .roots (by simp)).trans emptyR) (phase.trans zero)
    (fun i => (untouched (.wotsSigs i) (by simp)).trans (emptyW i)) suffix normal

/-- Interpret the branch-selected caller's three read operands against the joined heap. -/
def joinedReadback {N : Std.Usize} (pol : WorkerSetup.Policy) (p : _root_.slhdsa.params.Params)
    (r : Array Std.U8 N) (d hp : Std.Usize) (h : Shared N) :=
  let read := match pol with
    | .eight => @readBranch0_tail Option (@_root_.slhdsa.ParallelSignJoin.readCell) N
    | .vertical => @readBranch1_tail Option (@_root_.slhdsa.ParallelSignJoin.readCell) N
    | .scalar => @readBranch2_tail Option (@_root_.slhdsa.ParallelSignJoin.readCell) N
  read (stagedParams p) r d hp (h.cells .sigFors) (h.cells .xmssAuth) (_root_.slhdsa.WorkerPayload.wotsView p h.toHeap)

theorem prepared_readback {N : Std.Usize} (d : WorkerSetup.Draft) (pol : WorkerSetup.Policy)
    (p : _root_.slhdsa.params.Params) (md : Slice Std.U8) (sk seed r : Array Std.U8 N)
    (a : address.Adrs) (tree : Std.U64) (leaf : Std.U32) (h : Shared N)
    (small : p.hp.val≤9) (built : WorkerSetup.prepare N (stagedParams p) md tree leaf=ok (some (pol,d))) :
    _root_.slhdsa.ParallelSignJoin.run (ok d.threads) (_root_.slhdsa.WorkerPayload.heapJoin h.toHeap)
      p md sk seed (nativeAddress a) r tree leaf = joinedReadback pol p r d.d d.hp h := by
  obtain ⟨_,active,width⟩ := WorkerSetup.prepare_report _ _ _ _ _ built
  obtain ⟨depth,height,_⟩ := (WorkerSetup.prepared_inputs (stagedParams p) small md tree leaf pol d built).2.2
  have on : ¬ d.threads<2#usize := by change ¬d.threads.val<2;omega
  rw [depth,height]
  cases pol with
  | eight => exact copyBranch0_reads_final_heap p md sk seed (nativeAddress a) r tree leaf d.threads h.toHeap on width
  | vertical => exact copyBranch1_reads_final_heap p md sk seed (nativeAddress a) r tree leaf d.threads h.toHeap on width
  | scalar => exact copyBranch2_reads_final_heap p md sk seed (nativeAddress a) r tree leaf d.threads h.toHeap on width

private theorem prepared_layout {N : Std.Usize} (draft : WorkerSetup.Draft) (forest total : Std.Usize)
    (a : address.Adrs) (md : Slice Std.U8) (sk seed r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32)
    (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (perm : sorted.val.Perm draft.jobs.val)
    (size : sorted.length=total.val)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (leafBound : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (direct : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    {lift : Program (Shared N) Unit → Program (Shared N) Unit} {h ts}
    (cut : Mixed.ReadyAt lift (draftPlan draft forest total a (stagedParams specialization.p) md sk seed sorted size) h ts) :
    ReducerInputs h (stagedParams specialization.p) md sk seed a tree leaf draft.layers1 draft.xmss_meta1 draft.fors_split_meta
      (physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
      (physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
      (physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count)
      draft.d draft.hp draft.leaf_pk_count draft.fors_stride forest ∧
    h.cells .sigFors=none ∧ h.cells .xmssAuth=none ∧ h.cells .roots=none ∧ ∀ i,h.cells (.wotsSigs i)=none := by
  have owned := prepared_ticket_ownership draft forest md tree leaf pol pn leafBound digest direct built
  have features := prepared_row_features (stagedParams specialization.p) (by simpa only [native_params_roundtrip] using pn) md tree leaf leafBound pol draft built
  have shapes := prepared_row_shapes draft forest md tree leaf pol built pn digest leafBound direct
  refine ⟨prepared_reducer_inputs draft forest total a md sk seed tree leaf pol built sorted perm size cut pn domain
    leafBound digest direct owned shapes features, ?_⟩
  have decoded := (WorkerSetup.prepared_inputs (stagedParams specialization.p) pn.valid.hp_le md tree leaf pol draft built).2.1
  have lo : 1≤specialization.p.a.val := pn.valid.a_pos
  have hi : specialization.p.a.val≤14 := pn.valid.a_le
  have bits : specialization.p.k.val*specialization.p.a.val≤8*md.length := by omega
  obtain ⟨choices,read,_,len,values⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec
    md specialization.p.a (UScalar.cast .Usize specialization.p.k) (by omega) (by simpa using bits))
  change _root_.slhdsa.util.base_2b md specialization.p.a (UScalar.cast .Usize specialization.p.k)=ok draft.fors_indices at decoded
  rw [decoded] at read
  cases Result.ok_injective read
  simp only [U32.cast_Usize_val_eq] at len
  have digits (t) (ht : t<draft.fors_indices.length) : draft.fors_indices.val[t]!.val<2^specialization.p.a.val := by
    rw [getElem!_pos draft.fors_indices.val t ht]
    exact values _ (List.getElem_mem ht)
  exact draft_outputs_empty draft forest total a (stagedParams specialization.p) md sk seed sorted size cut pn domain
    (len.trans_le pn.valid.k_le) digits (fun i hi => shapes i (perm.mem_iff.mp hi)) SORTED_FEATURES


/-- A normally joined pool execution over the sorted source queue produces the
FIPS signature. All intermediate shared-cell contents are derived. -/
theorem prepared_callback_signature {N : Std.Usize} (draft : WorkerSetup.Draft) (forest total : Std.Usize)
    (a : address.Adrs) (md : Slice Std.U8) (sk seed r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32)
    (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (perm : sorted.val.Perm draft.jobs.val)
    (size : sorted.length=total.val)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (leafBound : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (direct : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (workers : Nat) (final : Shared N) (out : List (Program (Shared N) Unit))
    (active : 0<workers) (room : total.val+workers+workers<2^System.Platform.numBits)
    (run : Steps (fresh N) (List.replicate workers (interpreted.flat_worker (certifiedOps N) (certifiedSync N)
      draft.d draft.hp draft.leaf_pk_count draft.fors_stride total specialization.p.a
      a (stagedParams specialization.p) md sk seed sorted draft.layers1 draft.fors_indices draft.xmss_meta1 draft.fors_split_meta
      (physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
      (physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
      (physicalTable N .forsDirect _ (fun _ => rfl) forest)
      (physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count)
      .phase1Next .phase1Done .phase2Next () () ()
      (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots)
      (physicalTable N .wotsSigs _ (fun _ => rfl) draft.d)).raw) final out)
    (normal : ∀ x∈out,x=pure ()) :
    let p := specialization.p
    ∃ sig, joinedReadback pol p r draft.d draft.hp final=ok (some sig) ∧
      _root_.slhdsa.bytes sig.val = _root_.slhdsa.bytes r.val ++
        Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
          (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)) ++ Spec.htSign (_root_.slhdsa.Shake.params p)
          (Spec.forsPkFromSig (_root_.slhdsa.Shake.params p)
            (Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
              (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))
            (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))
          (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes seed.val) tree.val leaf.val := by
  dsimp only
  rw [←prepared_readback draft pol specialization.p md sk seed r a tree leaf final pn.valid.hp_le built]
  have owned := prepared_ticket_ownership draft forest md tree leaf pol pn leafBound digest direct built
  have dg : 2≤specialization.p.d.val := pn.valid.d_ge
  obtain ⟨leaves,_⟩ := WorkerSetup.prepared_dimensions (stagedParams specialization.p)
    (by change 0<specialization.p.d.val;omega) pn.valid.a_le md tree leaf pol draft built
  change draft.leaf_pk_count.val+1=specialization.p.d.val at leaves
  obtain ⟨item,member,_⟩ := owned.leaves 0 (by omega)
  have nonempty := List.length_pos_of_mem (perm.mem_iff.mpr member)
  have positive : 0<total.val := size ▸ nonempty
  have dd := (WorkerSetup.prepared_inputs (stagedParams specialization.p) pn.valid.hp_le md tree leaf pol draft built).2.2.1
  have upper : specialization.p.d.val≤22 := pn.valid.d_le
  have height : draft.d.val≤22 := by rw [dd];simpa only [stagedParams,U32.cast_Usize_val_eq] using upper
  have word : 44<2^System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> decide
  have wotsRoom : draft.d.val+workers<2^System.Platform.numBits := by omega
  rw [mixed_callback_eq] at run
  apply callback_signature _ (draftPlan draft forest total a (stagedParams specialization.p) md sk seed sorted size)
    pn md sk seed a r tree leaf draft.threads (WorkerSetup.prepare_report _ _ _ _ _ built).2.1 draft.layers1 draft.xmss_meta1 draft.fors_split_meta _ _ _
    draft.d draft.hp draft.leaf_pk_count draft.fors_stride forest rfl workers final out positive active room wotsRoom _ run normal
  exact fun _ _ cut => prepared_layout draft forest total a md sk seed r tree leaf pol built sorted perm size pn domain leafBound digest direct cut

abbrev planOfDispatch {plan : Plan N J} (_ : Mixed.Dispatch plan) := plan

/-- A scheduler can execute the actual queue and reducer up to the output stores,
with any allowed positive pool size. The peer continuations stay in the trace. -/
theorem output_reachable {N : Std.Usize} (draft : WorkerSetup.Draft) (forest total : Std.Usize)
    (a : address.Adrs) (md : Slice Std.U8) (sk seed r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32)
    (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (perm : sorted.val.Perm draft.jobs.val)
    (size : sorted.length=total.val)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (leafBound : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (direct : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (workers : Nat) (active : 0<workers) (allowed : workers≤max 1 total.val) :
    let plan := planOfDispatch (draftPlan draft forest total a (stagedParams specialization.p) md sk seed sorted size)
    let next := releasedWorker sk seed draft.layers1 draft.d
    ∃ (mid : Shared N) (roles : List Role) (s : _root_.slhdsa.WidthEight.Ticket.PublishedInputs N),
      Steps (fresh N) (List.replicate workers (Mixed.throughWait plan.worker next)) mid
        (roles.map (Role.code plan next (saveResult (s.forest,s.auth,s.roots) (fun _ => releasing plan next)))) ∧
      Valid plan mid roles ∧ roles.length=workers ∧ s.layers=nativeLayers draft.layers1 ∧
      _root_.slhdsa.WidthEight.Ticket.InputsCorrect specialization.p md sk seed (nativeAddress a) tree leaf s ∧
      mid.cells .sigFors=none ∧ mid.cells .xmssAuth=none ∧ mid.cells .roots=none ∧
      mid.counts .phase2Next=0 ∧ ∀ i,mid.cells (.wotsSigs i)=none := by
  intro plan next
  let jobs := draftPlan draft forest total a (stagedParams specialization.p) md sk seed sorted size
  obtain ⟨h,ts,prefixRun,cut⟩ := prepared_reducer_reachable draft forest total a md sk seed tree leaf pol pn domain built digest
    leafBound direct sorted perm size next workers active allowed
  have n : ts.length=workers := by simpa using scheduler_length prefixRun
  have sz : draft.jobs.val.length=total.val := perm.length_eq.symm.trans size
  have cap := WorkerSetup.prepared_ticket_room (stagedParams specialization.p) (by simpa only [native_params_roundtrip] using pn)
    md tree leaf leafBound pol draft built workers (by rwa [sz])
  obtain ⟨roles,eq,good⟩ := ready_roles jobs next cut (by change total.val+ts.length+ts.length < _; rwa [n,←sz])
  have count : roles.length=workers := by simpa only [eq,List.length_map] using n
  have avail := prepared_split_available draft forest total a md sk seed tree leaf pol pn domain built digest leafBound direct
    sorted perm size cut
  obtain ⟨inputs,emptyF,emptyA,emptyR,emptyW⟩ := prepared_layout draft forest total a md sk seed r tree leaf pol built sorted perm size
    pn domain leafBound digest direct cut
  let after := fun (_ : Unit) => releasing plan next
  obtain ⟨s,layers,correct,mid,counters,flag,unchanged,solo⟩ := reducer_outputs_run h (stagedParams specialization.p) pn md sk seed a
    tree leaf draft.layers1 draft.xmss_meta1 draft.fors_split_meta _ _ _ draft.d draft.hp draft.leaf_pk_count draft.fors_stride
    forest (_root_.slhdsa.WidthEight.Ticket.inOrder _) inputs after avail
  have normalized : Mixed.throughWait plan.reducing next=plan.reduce >>= after := by
    simp only [Mixed.throughWait,Plan.reducing,after,releasing,bind_assoc]
  have one : Steps h [Mixed.throughWait plan.reducing next] mid [saveResult (s.forest,s.auth,s.roots) after] := by
    rw [normalized];exact solo
  rw [eq] at prefixRun
  refine ⟨mid,roles,s,prefixRun.trans (leader_run next good.unique one),?_,count,layers,correct,?_,?_,?_,?_,?_⟩
  · exact ⟨good.unique,flag.trans good.waiting,counters ▸ good.used,counters ▸ good.space⟩
  · exact (unchanged _ (by simp)).trans emptyF
  · exact (unchanged _ (by simp)).trans emptyA
  · exact (unchanged _ (by simp)).trans emptyR
  · exact (congrFun counters _).trans cut.2.2.2.2.2.2.1
  · intro i;exact (unchanged _ (by simp)).trans (emptyW i)

/-- Every prepared worker count admits a complete physical execution. -/
theorem prepared_workers_complete {N : Std.Usize} (draft : WorkerSetup.Draft) (forest total : Std.Usize)
    (a : address.Adrs) (md : Slice Std.U8) (sk seed r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32)
    (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (perm : sorted.val.Perm draft.jobs.val)
    (size : sorted.length=total.val)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (leafBound : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (direct : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (workers : Nat) (active : 0<workers) (allowed : workers≤max 1 total.val) :
    ∃ final, Steps (fresh N) (List.replicate workers (interpreted.flat_worker (certifiedOps N) (certifiedSync N)
      draft.d draft.hp draft.leaf_pk_count draft.fors_stride total specialization.p.a
      a (stagedParams specialization.p) md sk seed sorted draft.layers1 draft.fors_indices draft.xmss_meta1 draft.fors_split_meta
      (physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
      (physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
      (physicalTable N .forsDirect _ (fun _ => rfl) forest)
      (physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count)
      .phase1Next .phase1Done .phase2Next () () ()
      (physicalSlot N .sigFors) (physicalSlot N .xmssAuth) (physicalSlot N .roots)
      (physicalTable N .wotsSigs _ (fun _ => rfl) draft.d)).raw) final (List.replicate workers (pure ())) := by
  rw [mixed_callback_eq]
  let jobs := draftPlan draft forest total a (stagedParams specialization.p) md sk seed sorted size
  let plan := planOfDispatch jobs
  obtain ⟨mid,roles,s,before,valid,count,layers,correct,freeF,freeA,freeR,zero,freeW⟩ :=
    output_reachable draft forest total a md sk seed r tree leaf pol built sorted perm size pn domain leafBound digest direct
      workers active allowed
  have dd := (WorkerSetup.prepared_inputs (stagedParams specialization.p) pn.valid.hp_le md tree leaf pol draft built).2.2.1
  have length : draft.d.val=specialization.p.d.val := by rw [dd]; simp [stagedParams]
  have sz : draft.jobs.val.length=total.val := perm.length_eq.symm.trans size
  have cap := WorkerSetup.prepared_ticket_room (stagedParams specialization.p) (by simpa only [native_params_roundtrip] using pn)
    md tree leaf leafBound pol draft built workers (by rwa [sz])
  have hi : specialization.p.d.val≤22 := pn.valid.d_le
  have word : 44<2^System.Platform.numBits := by rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> decide
  obtain ⟨final,after⟩ := save_result_complete plan jobs.size pn md sk seed (nativeAddress a) tree leaf s correct
    draft.layers1 layers.symm draft.d length mid roles (by omega) valid freeF freeA freeR zero freeW
  exact ⟨final,count ▸ before.trans after⟩

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.callback_signature
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_callback_signature
