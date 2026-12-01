/-- Each vertical batch issues the active trees' FIPS sibling, or all their
consecutive split children, within the exact split counter increment. -/
theorem groupHeight_shapes (draft : WorkerSetup.Draft) (forest : Usize) (sub j : U32) (first active : Usize)
    (ha : specialization.p.a.val≤14) (hj : j.val<specialization.p.a.val) (small : draft.fors_indices.length≤35)
    (pos : 0<active.val) (lanes : active.val≤WIDTH) (trees : first.val+active.val≤draft.fors_indices.length)
    (narrow : WIDTH#usize≠8#usize)
    (capacity : ∀ i<draft.fors_indices.length,i*draft.fors_stride.val+specialization.p.a.val<forest.val)
    (s : WorkerSetup.ForestState) (inv : ShapePrefix initial draft forest s) :
    WorkerSetup.Sends (fun k => WorkerSetup.groupHeight specialization.p.a draft.fors_indices sub first active j s k)
      (ShapePrefix initial draft forest) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold WorkerSetup.groupHeight at returned
  simp only [lift,bind_ok] at returned
  obtain ⟨split,delta,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨chunks,c,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  have ⟨lower,sv⟩ := WorkerSetup.sub_value delta
  have cv := WorkerSetup.count_value j sub split chunks (by omega) sv c
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    refine ⟨(js1,ms,start),?_,returned⟩
    refine ⟨coverage_extend inv.witnesses ⟨_,(WorkerSetup.push_normal _ _ _ push).symm⟩,?_⟩
    intro last le item mem
    change item∈js1.val at mem
    rw [WorkerSetup.push_normal _ _ _ push,List.mem_append] at mem
    rcases mem with old | new
    · exact inv.shaped last le item old
    · obtain rfl := List.mem_singleton.mp new
      right
      have fc : (UScalar.cast .U16 first).val=first.val := by scalar_tac
      have ac : (UScalar.cast .U8 active).val=active.val := by scalar_tac
      have jc : (UScalar.cast .U8 j).val=j.val := by scalar_tac
      simp only [RowShape,fc,ac,jc]
      refine ⟨⟨pos,lanes,trees⟩,hj,Or.inl narrow,?_⟩
      intro l hl
      have fit := capacity (first.val+l) (by omega)
      try dsimp only
      omega
  · simp only [zero,ite_false] at returned
    obtain ⟨n,mul,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨next,add,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨ms1,metaCall,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,call,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have smallPow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j.val-sub.val≤14)
    have queue := batch_fors_chunks first active j sub weight start chunks js js1 (by rw [cv];omega) call
    have strict : sub.val<j.val := by
      by_contra bad;apply zero;apply UScalar.eq_of_val_eq;change split.val=0;omega
    have ⟨metadata,records⟩ := WorkerSetup.group_lanes_exact _ _ _ _ first active chunks start ms ms1 ha hj small trees
      strict cv inv.witnesses.layout metaCall
    refine ⟨(js1,ms1,next),⟨?_,?_⟩,returned⟩
    · exact coverage_batch inv.witnesses queue records (by simpa [WorkerSetup.add_value add,WorkerSetup.mul_value mul] using metadata)
        (by omega) (by omega) lower cv
    intro last le item mem
    change next.val≤last.val at le
    rw [WorkerSetup.add_value add,WorkerSetup.mul_value mul] at le
    change item∈js1.val at mem
    rw [queue,List.mem_append] at mem
    rcases mem with old | new
    · exact inv.shaped last (by change start.val≤_;omega) item old
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp new
      right
      exact batch_chunk_shape {draft with fors_split_count:=last} forest first active j sub weight
        start chunks c small pos lanes trees hj ha lower cv (List.mem_range.mp hc) (Or.inl narrow) le

theorem forestGroup_shapes (draft : WorkerSetup.Draft) (forest k first : Usize) (sub lo : U32)
    (inside : first.val<k.val) (size : k.val≤draft.fors_indices.length)
    (small : draft.fors_indices.length≤35) (ha : specialization.p.a.val≤14)
    (depth : lo.val≤specialization.p.a.val) (narrow : WIDTH#usize≠8#usize)
    (capacity : ∀ i<draft.fors_indices.length,i*draft.fors_stride.val+specialization.p.a.val<forest.val)
    (s : WorkerSetup.ForestState) (inv : ShapePrefix initial draft forest s) :
    WorkerSetup.Sends (fun kf => WorkerSetup.forestGroup k specialization.p.a draft.fors_indices sub lo first s kf)
      (ShapePrefix initial draft forest) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold WorkerSetup.forestGroup at returned
  simp only [lift,bind_ok] at returned
  obtain ⟨rem,left,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨⟨jobs,ms1,last⟩,inner,ret⟩ := WorkerSetup.split_normal _ _ _ returned
  let active := core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH
  obtain ⟨_,remEq⟩ := WorkerSetup.sub_value left
  have dim : shake256.parallel.WIDTH.val=WIDTH := by decide +kernel
  have activeEq : active.val=min rem.val WIDTH := by
    change (if shake256.parallel.WIDTH<rem then _ else rem).val=_
    split <;> rename_i h <;> simp_all [UScalar.lt_equiv] <;> omega
  have pos : 0<active.val := by rw [activeEq];omega
  have lanes : active.val≤WIDTH := activeEq ▸ Nat.min_le_right _ _
  have range : first.val+active.val≤draft.fors_indices.length := by rw [activeEq];omega
  have lowInv : ShapePrefix initial draft forest (js1,ms,start) := by
    refine ⟨coverage_extend inv.witnesses ⟨_,(WorkerSetup.push_normal _ _ _ push).symm⟩,?_⟩
    intro final le item member
    change item∈js1.val at member
    rw [WorkerSetup.push_normal _ _ _ push,List.mem_append] at member
    rcases member with old | new
    · exact inv.shaped final le item old
    · obtain rfl := List.mem_singleton.mp new
      right
      have f : (UScalar.cast .U16 first).val=first.val := by scalar_tac
      have a : (UScalar.cast .U8 active).val=active.val := by scalar_tac
      have l : (UScalar.cast .U8 lo).val=lo.val := by scalar_tac
      change RowShape _ _ ⟨weight,.ForsShakeLow _ (UScalar.cast .U8 active) _⟩
      simp only [RowShape,f,a,l]
      refine ⟨⟨pos,lanes,range⟩,depth,Or.inl narrow,?_⟩
      intro lane hl
      have cap := capacity (first.val+lane) (by omega)
      try dsimp only
      omega
  refine ⟨(jobs,ms1,last),?_,ret⟩
  unfold shake.slh.parallel.sign_loop6_loop0 at inner
  apply WorkerSetup.checked_range _
    (fun j st cont => WorkerSetup.groupHeight specialization.p.a draft.fors_indices sub first active j st cont)
    _ _ _ _ _ _ _ lowInv inner
  · rintro it ⟨xs,rows,count⟩
    exact WorkerSetup.groupHeight_source _ _ _ _ _ _ _ _ _
  · intro j hj old good
    exact groupHeight_shapes draft forest sub j first active ha hj small pos lanes range narrow capacity old good

theorem vertical_ticket_queue (draft : WorkerSetup.Draft) (forest k : Usize) (sub lo : U32)
    (size : k.val≤draft.fors_indices.length) (small : draft.fors_indices.length≤35)
    (ha : specialization.p.a.val≤14) (depth : lo.val≤specialization.p.a.val) (narrow : WIDTH#usize≠8#usize)
    (capacity : ∀ i<draft.fors_indices.length,i*draft.fors_stride.val+specialization.p.a.val<forest.val)
    (s out : WorkerSetup.ForestState) (inv : ShapePrefix initial draft forest s)
    (ran : shake.slh.parallel.sign_loop6 ⟨⟨0#usize,k⟩,shake256.parallel.WIDTH⟩ k specialization.p.a
      draft.fors_indices s.1 s.2.1 s.2.2 sub lo=ok out) : ShapePrefix initial draft forest out := by
  unfold shake.slh.parallel.sign_loop6 at ran
  let I := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
  apply WorkerSetup.loop_normal _ (fun q : I × WorkerSetup.ForestState => k.val-q.1.iter.start.val)
    (fun q => q.1.iter.end=k ∧ 0<q.1.step_by.val ∧ ShapePrefix initial draft forest q.2) _ _ _ _ _ ran
  · rintro ⟨it,js,ms,start⟩ ⟨last,width,good⟩ flow step
    dsimp only at last width good step ⊢
    rw [WorkerSetup.forestGroup_source] at step
    obtain ⟨⟨opt,next⟩,read,info,ends,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it width)
    rw [read,bind_ok] at step
    by_cases live : it.iter.start.val < it.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag] at step
      obtain ⟨s1,valid,ret⟩ := forestGroup_shapes draft forest k it.iter.start sub lo (last ▸ live)
        size small ha depth narrow capacity (js,ms,start) good (fun s => ok (cont (next,s))) flow step
      cases Result.ok_injective ret
      try dsimp only
      exact ⟨⟨ends.trans last,(by rw [stride];exact width),valid⟩,by rw [inc,last];rw [last] at live;omega⟩
    · simp only [ite_eq_right live] at info
      simp only [info.1] at step
      cases Result.ok_injective step
      exact good
  · exact ⟨rfl,(show 0<shake256.parallel.WIDTH.val from by decide +kernel),inv⟩

/-- The separately scheduled eight-lane low FORS pass appends only live
groups and preserves all previously issued XMSS and leaf tickets. -/
theorem wide_low_queue (draft : WorkerSetup.Draft) (forest k : Usize) (lo : U32)
    (size : k.val≤draft.fors_indices.length) (small : draft.fors_indices.length≤35)
    (depth : lo.val≤specialization.p.a.val) (low : lo.val≤3)
    (capacity : ∀ i<draft.fors_indices.length,i*draft.fors_stride.val+specialization.p.a.val<forest.val)
    (js out : Tickets) (inv : ShapePrefix initial draft forest (js,alloc.vec.Vec.new _,0#usize))
    (ran : shake.slh.parallel.sign_loop3 ⟨⟨0#usize,k⟩,shake256.parallel.WIDTH⟩ k js lo=ok out) :
    ShapePrefix initial draft forest (out,alloc.vec.Vec.new _,0#usize) := by
  let P (xs : Tickets) := ShapePrefix initial draft forest (xs,alloc.vec.Vec.new _,0#usize)
  change P out
  let I := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
  unfold shake.slh.parallel.sign_loop3 at ran
  apply WorkerSetup.loop_normal _ (fun q : I × Tickets => q.1.iter.end.val-q.1.iter.start.val)
    (fun q => q.1.iter.end=k ∧ 0<q.1.step_by.val ∧ P q.2) P _ _ _ _ ran
  · rintro ⟨it,xs⟩ ⟨last,width,good⟩ flow step
    dsimp only at last width good step ⊢
    unfold shake.slh.parallel.sign_loop3.body at step
    obtain ⟨⟨opt,next⟩,read,info,ends,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it width)
    rw [read,bind_ok] at step
    by_cases live : it.iter.start.val < it.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag,lift,bind_ok] at step
      obtain ⟨rem,sub,step⟩ := WorkerSetup.split_normal _ _ _ step
      obtain ⟨weight,_,step⟩ := WorkerSetup.split_normal _ _ _ step
      obtain ⟨xs1,push,step⟩ := WorkerSetup.split_normal _ _ _ step
      cases Result.ok_injective step
      have decrease : next.iter.end.val-next.iter.start.val < it.iter.end.val-it.iter.start.val := by rw [ends,inc];omega
      refine ⟨⟨ends.trans last,(by rw [stride];exact width),?_⟩,decrease⟩
      let n := core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH
      have dv := (WorkerSetup.sub_value sub).2
      have dim : shake256.parallel.WIDTH.val=WIDTH := by decide +kernel
      have nv : n.val=min rem.val WIDTH := by
        change (if shake256.parallel.WIDTH < rem then _ else rem).val=_
        split <;> rename_i h <;> simp_all [UScalar.lt_equiv] <;> omega
      have pos : 0<n.val := by rw [last] at live;rw [nv];omega
      have cap : it.iter.start.val+n.val≤draft.fors_indices.length := by rw [nv];omega
      have fc : (UScalar.cast .U16 it.iter.start).val=it.iter.start.val := by scalar_tac
      have nc : (UScalar.cast .U8 n).val=n.val := by scalar_tac
      have lc : (UScalar.cast .U8 lo).val=lo.val := by scalar_tac
      refine ⟨coverage_extend good.witnesses ⟨_,(WorkerSetup.push_normal _ _ _ push).symm⟩,?_⟩
      intro bound enough item mem
      change item∈xs1.val at mem
      rw [WorkerSetup.push_normal _ _ _ push,List.mem_append] at mem
      rcases mem with old | new
      · exact good.shaped bound enough item old
      · obtain rfl := List.mem_singleton.mp new
        right
        change RowShape _ _ ⟨weight,.ForsShakeLow _ (UScalar.cast .U8 n) _⟩
        simp only [RowShape,fc,nc,lc]
        refine ⟨⟨pos,nv ▸ Nat.min_le_right _ _,cap⟩,depth,Or.inr low,?_⟩
        intro lane inside
        have fit := capacity (it.iter.start.val+lane) (by omega)
        omega
    · simp only [ite_eq_right live] at info
      simp only [info.1] at step
      cases Result.ok_injective step
      exact good
  · exact ⟨rfl,(show 0<shake256.parallel.WIDTH.val from by decide +kernel),inv⟩

/-- Every actual FORS split record has a retained source job for every
requested child. The only tickets exempted from FORS shape checking are
those already present before FORS planning began. -/
theorem forest_ticket_ownership {N : Usize} (draft : WorkerSetup.Draft) (forest : Usize)
    (pol : WorkerSetup.Policy) (initial : Tickets)
    (fromPlan : WorkerSetup.ForestFrom N (stagedParams specialization.p) pol draft initial)
    (ha : specialization.p.a.val≤14) (length : draft.fors_indices.length=specialization.p.k.val)
    (small : draft.fors_indices.length≤35)
    (digits : ∀ i<draft.fors_indices.length,draft.fors_indices.val[i]!.val<2^specialization.p.a.val)
    (capacity : ∀ i<draft.fors_indices.length,i*draft.fors_stride.val+specialization.p.a.val<forest.val) :
    initial.val.Sublist draft.jobs.val ∧
    (∀ item∈draft.jobs.val,item∈initial.val ∨ RowShape draft forest item) ∧
    ∀ m∈draft.fors_split_meta.val,∀ c<m.chunks.val, Planned draft (.forsSplit (m.slot_start.val+c))
      (.fors (m.root_idx.val*m.chunks.val+c) m.sub_h.val) := by
  let empty := alloc.vec.Vec.new shake.slh.parallel.ForsSplitMeta
  have base : ShapePrefix initial.val draft forest (initial,empty,0#usize) := by
    refine ⟨⟨List.Sublist.refl _,.nil,?_⟩,?_⟩
    · intro m member
      exact False.elim (List.not_mem_nil member)
    · intro _ _ item mem;exact Or.inl mem
  have shallow (a b : U32) : (core.cmp.impls.OrdU32.min a b).val=min a.val b.val := by
    change (if b<a then b else a).val=_
    split <;> rename_i h <;> simp_all [UScalar.lt_equiv] <;> omega
  have checked : ShapePrefix initial.val draft forest (draft.jobs,draft.fors_split_meta,draft.fors_split_count) := by
    cases pol with
    | scalar =>
      obtain ⟨sub,call⟩ := fromPlan
      apply scalarTree_ticket_queue draft forest sub (core.cmp.impls.OrdU32.min specialization.p.a sub)
        specialization.p.k ha (shallow _ _ ▸ Nat.min_le_left _ _) length.ge small digits capacity _ _ base call
    | eight =>
      obtain ⟨_,_,grouped,sub,low,call⟩ := fromPlan
      let lo := core.cmp.impls.OrdU32.min specialization.p.a 3#u32
      have lowA : lo.val≤specialization.p.a.val := shallow _ _ ▸ Nat.min_le_left _ _
      have low3 : lo.val≤3 := shallow _ _ ▸ Nat.min_le_right _ _
      have afterLow := wide_low_queue draft forest (UScalar.cast .Usize specialization.p.k) lo
        (by simpa using length.ge) small lowA low3 capacity initial grouped base low
      exact wideTree_ticket_queue draft forest sub lo specialization.p.k ha lowA length.ge small digits capacity
        _ _ afterLow call
    | vertical =>
      obtain ⟨_,width,sub,call⟩ := fromPlan
      exact vertical_ticket_queue draft forest (UScalar.cast .Usize specialization.p.k) sub
        (core.cmp.impls.OrdU32.min specialization.p.a sub) (by simpa using length.ge) small ha
        (shallow _ _ ▸ Nat.min_le_left _ _) (by rwa [show shake256.parallel.WIDTH=WIDTH#usize from by decide +kernel] at width) capacity _ _ base call
  exact ⟨checked.witnesses.retained,checked.shaped _ (Nat.le_refl _),checked.witnesses.children⟩

/-- On a source-prepared draft, the exact child-ticket theorem needs only
the public parameter set, message-digest size, and actual FORS allocation. -/
theorem prepared_split_children {N : Usize} (draft : WorkerSetup.Draft) (forest : Usize)
    (md : Slice U8) (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (hp : _root_.slhdsa.PN specialization.p N)
    (mdlen : md.length=(_root_.slhdsa.Shake.params specialization.p).mdBytes)
    (slots : forest.val=specialization.p.k.val*(1+specialization.p.a.val)) :
    (∀ m∈draft.fors_split_meta.val,∀ c<m.chunks.val, Planned draft (.forsSplit (m.slot_start.val+c))
      (.fors (m.root_idx.val*m.chunks.val+c) m.sub_h.val)) ∧
    ∀ initial, WorkerSetup.ForestFrom N (stagedParams specialization.p) pol draft initial →
      initial.val.Sublist draft.jobs.val ∧ (∀ item∈draft.jobs.val,item∈initial.val ∨ RowShape draft forest item) := by
  have decoded := (WorkerSetup.prepared_inputs (stagedParams specialization.p) hp.valid.hp_le md tree leaf pol draft built).2.1
  have aPos : 1≤specialization.p.a.val := hp.valid.a_pos
  have aMax : specialization.p.a.val≤14 := hp.valid.a_le
  have dPos : 2≤specialization.p.d.val := hp.valid.d_ge
  have stride : draft.fors_stride.val=1+specialization.p.a.val :=
    (WorkerSetup.prepared_dimensions (stagedParams specialization.p) (by change 0<specialization.p.d.val;omega)
      aMax md tree leaf pol draft built).2
  have bits : specialization.p.k.val*specialization.p.a.val≤8*md.length := by
    change md.length=(specialization.p.k.val*specialization.p.a.val+7)/8 at mdlen
    omega
  obtain ⟨choices,call,_,len,values⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec
    md specialization.p.a (UScalar.cast .Usize specialization.p.k) (by omega) (by simpa using bits))
  change _root_.slhdsa.util.base_2b md specialization.p.a (UScalar.cast .Usize specialization.p.k)=ok draft.fors_indices at decoded
  rw [decoded] at call
  cases Result.ok_injective call
  simp only [U32.cast_Usize_val_eq] at len
  have valid (t) (inside : t<draft.fors_indices.length) : draft.fors_indices.val[t]!.val<2^specialization.p.a.val := by
    rw [getElem!_pos draft.fors_indices.val t inside]
    exact values _ (List.getElem_mem inside)
  have room (t) (inside : t<draft.fors_indices.length) : t*draft.fors_stride.val+specialization.p.a.val<forest.val := by
    have le := Nat.mul_le_mul_right draft.fors_stride.val (show t+1≤specialization.p.k.val by omega)
    rw [Nat.add_mul,one_mul,stride] at le
    rw [slots,stride]
    omega
  have derive := fun initial fromPlan => forest_ticket_ownership (N:=N) draft forest pol initial fromPlan
    aMax len (len.trans_le hp.valid.k_le) valid room
  obtain ⟨_,_,initial,_,_,fromPlan⟩ := WorkerSetup.prepared_ticket_chain N _ md tree leaf pol draft built
  exact ⟨(derive initial fromPlan).2.2,fun xs given => ⟨(derive xs given).1,(derive xs given).2.1⟩⟩

/-- Every source ticket from the complete successful production planner
satisfies all indexing, address and per-kernel arithmetic preconditions. -/
theorem prepared_row_shapes {N : Usize} (draft : WorkerSetup.Draft) (forest : Usize)
    (md : Slice U8) (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (hp : _root_.slhdsa.PN specialization.p N)
    (mdlen : md.length=(_root_.slhdsa.Shake.params specialization.p).mdBytes)
    (bounded : leaf.val<2^specialization.p.hp.val)
    (slots : forest.val=specialization.p.k.val*(1+specialization.p.a.val)) :
    ∀ item∈draft.jobs.val, RowShape draft forest item := by
  let p := stagedParams specialization.p
  have valid : _root_.slhdsa.PN (nativeParams p) N := by simpa [p,native_params_roundtrip] using hp
  obtain ⟨initial,xm,plan⟩ := WorkerSetup.prepared_xmss_prefix p valid md tree leaf bounded pol draft built
  have bounds := (prepared_split_children draft forest md tree leaf pol built hp mdlen slots).2 initial plan
  have tab := (WorkerSetup.prepared_inputs p hp.valid.hp_le md tree leaf pol draft built).1
  have dPos : 2≤p.d.val := hp.valid.d_ge
  have counts := (WorkerSetup.prepared_dimensions p (by omega) hp.valid.a_le md tree leaf pol draft built).1
  have xmss := WorkerSetup.prepared_xmss N p hp.valid.hp_le md tree leaf pol draft built
  have len : draft.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  intro item member
  obtain old | shaped := bounds.2 item member
  · have entry := WorkerSetup.XmssPrefix.shape valid bounded tab (by simpa only [len] using xmss.2.1) counts xm item old
    cases kind : item.kind <;> simp only [kind] at entry <;> try contradiction
    · simpa only [RowShape,kind] using entry
    · obtain ⟨live,slot,room⟩ := entry
      rw [WorkerSetup.selectedIndex_eq _ _ live] at room
      simpa only [RowShape,kind] using And.intro live (And.intro slot room)
  · exact shaped
