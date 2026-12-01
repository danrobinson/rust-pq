private theorem mapped_siblings {N : Usize} (ids : Array U32 WIDTH#usize) (j : U32) (small : j.val<32) :
    ∃ siblings, core.array.Array.map (shake.slh.parallel.dispatch.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32 N)
      ids j = ok siblings ∧ ∀ l<WIDTH, siblings.val[l]!.val=(ids.val[l]!.val/2^j.val)^^^1 := by
  let cb := shake.slh.parallel.dispatch.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32 N
  have each (x : U32) : ∃ y : U32, cb.call_mut j x = ok (y,j) ∧ y.val=(x.val/2^j.val)^^^1 := by
    obtain ⟨d,shift,index,_⟩ := _root_.slhdsa.spec_imp_exists (U32.ShiftRight_spec x j small)
    refine ⟨d ^^^ 1#u32,?_,?_⟩
    · simp [cb,shake.slh.parallel.dispatch.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut,
        shift,lift]
    · simp [UScalar.val_xor,index,Nat.shiftRight_eq_div_pow]
  let f := fun x => (each x).choose
  have mapped := _root_.ParallelWorkerIterators.arrayMap_values cb ids j f (fun x _ => (each x).choose_spec.1)
  refine ⟨_,mapped,?_⟩
  intro l live
  have live' : l < ids.val.length := by rw [ids.property]; exact live
  simpa [Array.from_val,List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem live']
    using (each (ids.val[l]'live')).choose_spec.2

set_option maxHeartbeats 450000 in
theorem group_low_fips_rows {N : Usize} (draft : WorkerSetup.Draft) (forest : Usize)
    (addr : address.Adrs) (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem)
    (first : U16) (active low : U8) (kind : item.kind = .ForsShakeLow first active low)
    (hp : _root_.slhdsa.PN specialization.p N) (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (count : draft.fors_indices.length≤35) (digits : ∀ t<draft.fors_indices.length,
      draft.fors_indices.val[t]!.val<2^specialization.p.a.val)
    (enabled : 0<active.val) (width : active.val≤WIDTH) (capacity : first.val+active.val≤draft.fors_indices.length)
    (height : low.val≤specialization.p.a.val) (guard : (WIDTH#usize) ≠ 8#usize ∨ low.val≤3)
    (fits : ∀ l<active.val, (first.val+l)*draft.fors_stride.val+low.val < forest.val) PROBE :
    ∃ secret : Array (Array U8 N) WIDTH#usize, ∃ rows : Nat → Array (Array U8 N) WIDTH#usize,
      (∀ l<active.val, _root_.slhdsa.bytes secret.val[l]!.val = _root_.slhdsa.ParallelLowFors.field
        specialization.p sk seed (nativeAddress addr) draft.fors_indices (first.val+l) 0) ∧
      (∀ j<low.val, ∀ l<active.val, _root_.slhdsa.bytes (rows j).val[l]!.val =
        _root_.slhdsa.ParallelLowFors.field specialization.p sk seed (nativeAddress addr) draft.fors_indices
          (first.val+l) (j+1)) ∧
      ∀ fuel > max active.val low.val, (physicalRowJob draft forest addr sk seed item).receipt fuel =
        ok (((List.range' 0 active.val).flatMap (fun l => [directRow ((first.val+l)*draft.fors_stride.val) secret.val[l]!])) ++
          (List.range' 0 low.val).flatMap (fun j => (List.range' 0 active.val).flatMap (fun l =>
            [directRow ((first.val+l)*draft.fors_stride.val+1+j) (rows j).val[l]!])),()) := by
  let f := UScalar.cast .Usize first
  let n := UScalar.cast .Usize active
  let h := core.convert.num.FromU32U8.from low
  have fv : f.val=first.val := U16.cast_Usize_val_eq _
  have nv : n.val=active.val := U8.cast_Usize_val_eq _
  have hv : h.val=low.val := core.convert.num.FromU32U8.from_val_eq _
  have ha : specialization.p.a.val ≤ 14 := hp.valid.a_le
  obtain ⟨ids,created,values⟩ := _root_.slhdsa.spec_imp_exists
    (@_root_.slhdsa.ParallelLowFors.absolute_indices MACHINE N f n specialization.p.a draft.fors_indices
      ha count (by omega) (by omega) digits)
  have constructed : core.array.from_fn WIDTH#usize (shake.slh.parallel.dispatch.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 N)
    (f,n,specialization.p.a,draft.fors_indices) = ok ids := created
  have positions (l : Nat) (hl : l < WIDTH) : ids.val[l]!.val =
      _root_.slhdsa.ParallelLowFors.absolute draft.fors_indices specialization.p.a (treeAt f.val n.val l) := by
    simpa only [Array.getElem!_Nat_eq] using values l hl
  have routed (l : Nat) (live : l<active.val) : treeAt f.val n.val l = first.val+l := by
    unfold treeAt; rw [min_eq_left (by omega),fv]
  have selected (l : Nat) : treeAt f.val n.val l < draft.fors_indices.length := by
    unfold treeAt; have := Nat.min_le_right l (n.val-1); omega
  obtain ⟨secret,secretes,secretValues⟩ := group_secret_values hp sk seed addr ids n (by omega) FEATURE
  have atHeight (j : U32) (below : j.val<h.val) : ∃ siblingIds out,
      core.array.Array.map (shake.slh.parallel.dispatch.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32 N)
        ids j=ok siblingIds ∧
      shake.slh.parallel.shake_fors_simd.nodes_active sk seed addr siblingIds n j=ok out ∧
      ∀ l<active.val, _root_.slhdsa.bytes out.val[l]!.val =
        _root_.slhdsa.ParallelLowFors.field specialization.p sk seed (nativeAddress addr) draft.fors_indices
          (first.val+l) (j.val+1) := by
    obtain ⟨sibs,mapped,indices⟩ := mapped_siblings (N:=N) ids j (by omega)
    have siblingPos (l : Nat) (live : l<WIDTH) : sibs.val[l]!.val =
        sibling draft.fors_indices specialization.p.a j (treeAt f.val n.val l) := by
      rw [indices l live,positions l live]; rfl
    have bounds (l : Nat) (live : l<WIDTH) : (sibs.val[l]!.val+1)*2^j.val<2^32 := by
      rw [siblingPos l live]
      exact lt_of_le_of_lt (sibling_room _ _ _ _ ha (by omega) count (selected l) (digits _ (selected l))) (by decide)
    obtain ⟨out,hashed,correct⟩ := group_node_values hp sk seed addr sibs n j dom (by omega) bounds
      (by rcases guard with plain|bound; exact Or.inl plain; exact Or.inr (by omega)) FEATURE
    exact ⟨sibs,out,mapped,hashed,fun l live => by
      simpa only [_root_.slhdsa.ParallelLowFors.field,sibling,siblingPos l (by omega),routed l live] using correct l (by omega)⟩
  let word (j : Nat) : U32 := ⟨BitVec.ofNat 32 j⟩
  have wordV (j : Nat) (live : j<low.val) : (word j).val=j := Nat.mod_eq_of_lt (by change j<4294967296;omega)
  let rows (j : Nat) := if live : j<low.val then (atHeight (word j) (by rw [wordV j live,hv]; exact live)).choose_spec.choose
    else secret
  have chosen (j : U32) (live : j.val<h.val) : ∃ sibs,
      core.array.Array.map (shake.slh.parallel.dispatch.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32 N) ids j = ok sibs ∧
      shake.slh.parallel.shake_fors_simd.nodes_active sk seed addr sibs n j = ok (rows j.val) ∧
      ∀ l<active.val, _root_.slhdsa.bytes (rows j.val).val[l]!.val =
        _root_.slhdsa.ParallelLowFors.field specialization.p sk seed (nativeAddress addr) draft.fors_indices
          (first.val+l) (j.val+1) := by
    have lo : j.val<low.val := by omega
    have same : word j.val=j := UScalar.eq_of_val_eq (wordV _ lo)
    unfold rows
    simp only [dite_eq_left lo,same]
    exact ⟨_,(atHeight j live).choose_spec.choose_spec⟩
  refine ⟨secret,rows,?_,?_,?_⟩
  · intro l live
    simpa only [_root_.slhdsa.ParallelLowFors.field,positions l (by omega),routed l live] using secretValues l (by omega)
  · intro j hj l hl
    obtain ⟨_,_,_,law⟩ := chosen (word j) (by rw [wordV j hj,hv]; exact hj)
    simpa only [wordV j hj] using law l hl
  · intro fuel enough
    have room (l : Nat) (live : l<n.val) := fits l (by omega)
    have sumFits (l : Nat) (live : l<n.val) : f.val+l ≤ Usize.max := by
      have small : f.val+l≤35 := by omega
      scalar_tac
    have initial := scatter_1_rows forest draft.fors_stride f secret n
      (by change n.val ≤ secret.val.length; rw [secret.property,nv]; exact width)
      sumFits (fun l live => by have := room l live; rw [fv]; omega) fuel (by omega)
    let column := fun (j : Nat) => (List.range' 0 n.val).flatMap (fun l =>
      [directRow ((f.val+l)*draft.fors_stride.val+1+j) (rows j).val[l]!])
    have later : (receipted.dispatch_loop2 ⟨0#u32,h⟩ draft.fors_stride addr sk seed
        (physicalTable N .forsDirect _ (fun _ => rfl) forest) f n ids).receipt fuel =
        ok ((List.range' 0 low.val).flatMap column,()) := by
      rw [←hv]
      apply range_receipt (emit:=column) (bound:=n.val+1) (limit:=h)
      · intro it stop past
        obtain ⟨⟨tag,next⟩,advance,rfl,inc,ends⟩ := _root_.slhdsa.spec_imp_exists
          (core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [stop]))
        obtain ⟨sibs,mapped,hashed,_⟩ := chosen it.start past
        refine ⟨next,inc,ends.trans stop,fun budget big => ?_⟩
        have written := scatter_2_loop0_rows forest draft.fors_stride f it.start (rows it.start.val) n
          (by change n.val≤(rows it.start.val).val.length; rw [(rows it.start.val).property,nv];exact width)
          sumFits (fun l live => by have := room l live; rw [fv]; omega) budget (by omega)
        simp only [receipted.dispatch_loop2.body,advance,receipt_lift_bind,bind_tc_eq,bind_ok,mapped,hashed]
        rw [receipt_bind,written]
        simp [bind_ok,receipt_lift_return,column]
      · intro it stop past _ _
        obtain ⟨⟨tag,next⟩,advance,rfl,_⟩ := _root_.slhdsa.spec_imp_exists
          (core.iter.range.IteratorRange.next_U32_none_spec it (by rwa [stop]))
        simp [receipted.dispatch_loop2.body,advance,receipt_lift_bind,receipt_lift_return]
      · rfl
      · change h.val-0<fuel; omega
      · omega
    unfold physicalRowJob
    simp only [receipted.dispatch,kind,lift,receipt_lift_bind,bind_tc_eq,bind_ok]
    rw [constructed,bind_ok,secretes,bind_ok,receipt_bind,initial]
    simp [receipt_lift_bind,lift,bind_ok]
    rw [later]
    simp [column,fv,nv]
