namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result
open _root_.slhdsa.ParallelXmssTicket (depth root)
open _root_.slhdsa.ParallelRawChunks (offset)

theorem selectedIndex_eq [Inhabited address.Adrs] (layers : alloc.vec.Vec (address.Adrs × U32))
    (j : Nat) (live : j<layers.val.length) : selectedIndex layers j = layers.val[j]!.2 := by
  simp [selectedIndex,getElem!_pos,live]

theorem selectedIndex_loc {d : Draft} {p : params.Params} {tree : U64} {leaf : U32}
    (tab : _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree.val leaf.val p.d.val (nativeLayers d.layers1))
    (j : Nat) (live : j<d.layers1.val.length) :
    (selectedIndex d.layers1 j).val=(_root_.ParallelSigning.loc p.hp.val tree.val leaf.val j).2 := by
  have len : d.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  have pos := congrArg Prod.snd (tab.2 j (by omega))
  simpa [selectedIndex,nativeLayers,getElem!_pos,live] using pos

/-- Geometry of the exact input to FORS, obtained from the successful source loops. -/
structure XmssPrefix (d : Draft) (w : Nat) (initial : alloc.vec.Vec shake.slh.parallel.WorkItem) : Prop where
  source : ∃ nodes, XmssJobs d.layers1 w (d.layers1.val.length*w) nodes ∧
    initial.val=nodes.val++(List.range d.leaf_pk_count.val).map leafJob

theorem prepared_xmss_prefix {N} (p : params.Params) (valid : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (tree : U64) (leaf : U32) (bound : leaf.val<2^p.hp.val) (pol : Policy) (d : Draft)
    (built : prepare N p md tree leaf=ok (some (pol,d))) :
    ∃ initial, XmssPrefix d p.hp.val initial ∧ ForestFrom N p pol d initial := by
  obtain ⟨cap,nodes,initial,rows,leaves,forest⟩ := prepared_ticket_chain N p md tree leaf pol d built
  have small : p.hp.val≤9 := valid.valid.hp_le
  have positive : 0<p.hp.val := valid.valid.hp_pos
  have count : p.d.val≤22 := valid.valid.d_le
  have tab := (prepared_inputs p small md tree leaf pol d built).1
  have len : d.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  have digits (j : Nat) (live : j<d.layers1.length) : (selectedIndex d.layers1 j).val<2^p.hp.val := by
    rw [selectedIndex_loc tab j live]
    exact _root_.slhdsa.ParallelRawChunks.leaf_bounded _ _ _ _ bound
  have ins := (xmss_plan_emitted d.layers1 p.hp _ small (xmssGoal_value p) cap nodes _ _ rows).2
  have lengthBound := Nat.mul_le_mul count small
  have shape := ins.jobs positive small (by rw [len];exact lengthBound) digits
  have positiveLayers : 2≤p.d.val := valid.valid.d_ge
  have counts := (prepared_dimensions p (by omega) valid.valid.a_le md tree leaf pol d built).1
  have size := _root_.slhdsa.ParallelRawChunks.capacity p.hp.val (d.layers1.val.length*p.hp.val) positive small
  change offset _ _≤_ at size
  have room : nodes.val.length+d.leaf_pk_count.val≤Usize.max := by
    rw [shape.length]; rw [len] at size ⊢
    have lower : 2^32-1≤Usize.max := by agrind
    omega
  obtain ⟨actual,ret,items⟩ := _root_.slhdsa.spec_imp_exists (leaf_queue _ nodes room)
  cases Result.ok_injective (ret.symm.trans leaves)
  exact ⟨_,⟨nodes,shape,by simpa only [List.range_eq_range'] using items⟩,forest⟩

/-- All XMSS and leaf work items survive in any queue retaining the initial batch. -/
theorem XmssPrefix.members {d w initial} (h : XmssPrefix d w initial)
    (retained : initial.val.Sublist d.jobs.val) :
    (∀ j<d.leaf_pk_count.val, leafJob j∈d.jobs.val) ∧
    (∀ i<d.layers1.val.length*w,∀ c<2^depth w (i%w),∃ job∈d.jobs.val, ChunkAt d.layers1 w i c job) := by
  obtain ⟨nodes,items,queue⟩ := h.source
  constructor
  · intro j hj;apply retained.subset;rw [queue];exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  · intro i hi c hc
    obtain ⟨job,mem,geo⟩ := items.covers i hi c hc
    exact ⟨job,retained.subset (queue ▸ List.mem_append_left _ mem),geo⟩

/-- The two kinds of tickets in this prefix are in bounds for the physical
allocation and their cryptographic primitives. -/
theorem XmssPrefix.shape {d : Draft} {p : params.Params} {N} {tree : U64} {leaf : U32}
    (valid : _root_.slhdsa.PN (nativeParams p) N)
    (bound : leaf.val<2^p.hp.val)
    (tab : _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree.val leaf.val p.d.val (nativeLayers d.layers1))
    (total : d.xmss_slot_count.val=offset p.hp.val (d.layers1.val.length*p.hp.val))
    (leaves : d.leaf_pk_count.val+1=p.d.val)
    {initial} (prefixOk : XmssPrefix d p.hp.val initial)
    (item : shake.slh.parallel.WorkItem) (member : item∈initial.val) :
    match item.kind with
    | .XmssSubtree l x z s => l.val<d.layers1.length ∧ s.val<d.xmss_slot_count.val ∧ (x.val+1)*2^z.val≤512
    | .XmssLeafPk l => l.val<d.layers1.length ∧ l.val<d.leaf_pk_count.val ∧ (selectedIndex d.layers1 l.val).val+1≤512
    | _ => False := by
  obtain ⟨nodes,js,eq⟩ := prefixOk.source
  have len : d.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  have positive : 0<p.hp.val := valid.valid.hp_pos
  have small : p.hp.val≤9 := valid.valid.hp_le
  have count : p.d.val≤22 := valid.valid.d_le
  have digit (j : Nat) (live : j<d.layers1.val.length) : (selectedIndex d.layers1 j).val<2^p.hp.val := by
    rw [selectedIndex_loc tab j live];exact _root_.slhdsa.ParallelRawChunks.leaf_bounded _ _ _ _ bound
  rw [eq,List.mem_append] at member
  rcases member with inNodes | inLeaves
  · obtain ⟨i,hi,c,hc,l,x,z,s,kind,li,node,level,slot⟩ := js.origins item inNodes
    have inLayer : i/p.hp.val<d.layers1.val.length := (Nat.div_lt_iff_lt_mul positive).2 hi
    have below := _root_.slhdsa.ParallelXmssTicket.chunk_bound _ _ _ _ small (Nat.mod_lt i positive) (digit _ inLayer) hc
    have fits := @_root_.slhdsa.ParallelRawChunks.room p.hp.val (d.layers1.val.length*p.hp.val) i hi
    change offset _ _+_≤offset _ _ at fits
    rw [kind]
    exact ⟨li ▸ inLayer,by rw [slot,total];omega,by simpa only [node,level] using below⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp inLeaves
    have live := List.mem_range.mp hj
    have cast : (⟨BitVec.ofNat 16 j⟩ : U16).val=j := by
      change j%2^16=j;apply Nat.mod_eq_of_lt;omega
    change (⟨BitVec.ofNat 16 j⟩ : U16).val<d.layers1.length ∧ _ ∧ _
    rw [cast]
    have okj : j<d.layers1.val.length := by omega
    have smallLeaf := digit j okj
    have power := Nat.pow_le_pow_right (by decide : 0<2) small
    exact ⟨okj,live,by omega⟩

/-- Flattening the actual pre-FORS ticket sequence gives every XMSS slot
followed by every leaf slot, in order, each exactly once. -/
theorem XmssPrefix.physical_keys {d w initial} (prefixOk : XmssPrefix d w initial)
    (total : d.xmss_slot_count.val=offset w (d.layers1.val.length*w))
    (small : d.leaf_pk_count.val≤65536) (forest : Nat) :
    initial.val.flatMap (fun item => (physicalFields d forest item).map Prod.fst)=
      List.range (d.xmss_slot_count.val+d.leaf_pk_count.val) := by
  obtain ⟨nodes,geometry,order⟩ := prefixOk.source
  let fields := _root_.slhdsa.WorkerSetup.Destination.slots d.xmss_slot_count.val d.leaf_pk_count.val forest d.fors_stride.val
  have project (item : shake.slh.parallel.WorkItem) : (physicalFields d forest item).map Prod.fst=fields (destination item) := by
    simp [physicalFields,fields,List.map_map,Function.comp_def]
  simp only [project,order,List.flatMap_append]
  change nodes.val.flatMap (fun item => fields (destination item)) ++ _=_
  rw [←List.flatMap_map,geometry.ordered,List.range_add]
  congr 1
  · simp [List.flatMap_map,fields,_root_.slhdsa.WorkerSetup.Destination.slots,←total]
  · rw [List.flatMap_map,List.map_eq_flatMap]
    apply List.flatMap_congr
    intro j hj
    have live := List.mem_range.mp hj
    have cast : (⟨BitVec.ofNat 16 j⟩ : U16).val=j := by change j%2^16=j;apply Nat.mod_eq_of_lt;omega
    simpa [fields,leafJob,destination,_root_.slhdsa.WorkerSetup.Destination.slots] using congrArg (fun l => [d.xmss_slot_count.val+l]) cast

end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.prepared_xmss_prefix
#print axioms NativeSigner.slhdsa.WorkerSetup.XmssPrefix.members
#print axioms NativeSigner.slhdsa.WorkerSetup.XmssPrefix.shape
#print axioms NativeSigner.slhdsa.WorkerSetup.XmssPrefix.physical_keys
