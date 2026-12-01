private theorem flattened_count (draft : Draft) (forest : Nat) (jobs : List shake.slh.parallel.WorkItem) :
    (jobs.flatMap (fun item => (physicalFields draft forest item).map Prod.fst)).length=writeCount jobs := by
  induction jobs with
  | nil => rfl
  | cons item tail ih =>
    rw [List.flatMap_cons,List.length_append,physical_size,ih]
    rfl

/-- Count actual worker publications and the reducer's metadata terminals.
Their sum equals the number of allocated phase-one fields. -/
theorem prepared_key_count {N : Usize} (draft : Draft) (forest : Usize)
    (md : Slice U8) (tree : U64) (leaf : U32) (pol : Policy)
    (built : prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,draft)))
    (hp : _root_.slhdsa.PN specialization.p N) (bounded : leaf.val < 2^specialization.p.hp.val)
    (slots : forest.val=specialization.p.k.val*(1+specialization.p.a.val)) :
    (draft.jobs.val.flatMap (fun item => (physicalFields draft forest.val item).map Prod.fst)).length+
      draft.fors_split_meta.val.length=draft.xmss_slot_count.val+draft.leaf_pk_count.val+forest.val+draft.fors_split_count.val := by
  let p := stagedParams specialization.p
  have valid : _root_.slhdsa.PN (nativeParams p) N := by simpa [p,native_params_roundtrip] using hp
  obtain ⟨initial,prefixOk,plan⟩ := prepared_xmss_prefix p valid md tree leaf bounded pol draft built
  have tab := (prepared_inputs p hp.valid.hp_le md tree leaf pol draft built).1
  have dPos : 2≤p.d.val := hp.valid.d_ge
  have dMax : p.d.val≤22 := hp.valid.d_le
  have aMax : p.a.val≤14 := hp.valid.a_le
  have leaves := (prepared_dimensions p (by omega) hp.valid.a_le md tree leaf pol draft built).1
  have xmss := prepared_xmss N p hp.valid.hp_le md tree leaf pol draft built
  have len : draft.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  have initialKeys := congrArg List.length (prefixOk.physical_keys (by simpa only [len] using xmss.2.1) (by omega) forest.val)
  simp only [List.length_range,flattened_count] at initialKeys
  have shallow (a b : U32) : (core.cmp.impls.OrdU32.min a b).val=min a.val b.val := by
    change (if b<a then b else a).val=_
    split <;> rename_i h <;> simp_all [UScalar.lt_equiv] <;> omega
  let empty := alloc.vec.Vec.new shake.slh.parallel.ForsSplitMeta
  let output : ForestState := (draft.jobs,draft.fors_split_meta,draft.fors_split_count)
  have zero (js : Tickets) : fieldCount (js,empty,0#usize)=(writeCount js.val : Int) := by simp [fieldCount,empty,alloc.vec.Vec.new]
  have castK : (UScalar.cast .Usize p.k).val=p.k.val := by scalar_tac
  have mass : fieldCount output=(writeCount initial.val : Int)+(p.k.val : Int)*(p.a.val+1) := by
    cases pol with
    | scalar =>
      obtain ⟨sub,call⟩ := plan
      simpa only [zero] using scalarTree_mass p.a draft.fors_indices draft.fors_stride sub _ p.k
        (shallow _ _ ▸ Nat.min_le_left _ _) (initial,empty,0#usize) output call
    | vertical =>
      obtain ⟨_,_,sub,call⟩ := plan
      simpa only [zero,castK] using vertical_mass (UScalar.cast .Usize p.k) p.a sub _ draft.fors_indices aMax
        (shallow _ _ ▸ Nat.min_le_left _ _) (initial,empty,0#usize) output call
    | eight =>
      obtain ⟨_,_,grouped,sub,low,call⟩ := plan
      let lo := core.cmp.impls.OrdU32.min p.a 3#u32
      have depth : lo.val≤p.a.val := shallow _ _ ▸ Nat.min_le_left _ _
      have groups := lowPass_mass (UScalar.cast .Usize p.k) lo (by omega) initial grouped low
      have upper := wideTree_mass p.a draft.fors_indices draft.fors_stride sub lo p.k depth (grouped,empty,0#usize) output call
      rw [zero,groups,castK,Int.ofNat_sub depth] at upper
      rw [upper];ring
  rw [flattened_count]
  change forest.val=p.k.val*(1+p.a.val) at slots
  simp only [fieldCount,output] at mass
  rw [initialKeys] at mass
  rw [slots,Nat.add_comm 1]
  push_cast at mass
  have eq : (writeCount draft.jobs.val : Int)+draft.fors_split_meta.val.length=
      draft.xmss_slot_count.val+draft.leaf_pk_count.val+(p.k.val : Int)*(p.a.val+1)+draft.fors_split_count.val := by
    push_cast;omega
  exact_mod_cast eq
