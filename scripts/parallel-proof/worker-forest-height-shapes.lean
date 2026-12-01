variable {initial : List shake.slh.parallel.WorkItem}

/-- The prefix admitted up to this split counter remains valid under every
subsequent allocation of split slots. -/
structure ShapePrefix (initial : List shake.slh.parallel.WorkItem) (draft : WorkerSetup.Draft) (forest : Usize) (s : WorkerSetup.ForestState) : Prop where
  witnesses : Coverage draft initial s
  shaped : ∀ last : Usize, s.2.2.val≤last.val → ∀ item∈s.1.val,
    item∈initial ∨ RowShape {draft with fors_split_count:=last} forest item

theorem HEIGHT_shapes (draft : WorkerSetup.Draft) (forest : Usize) (sub t idx j : U32)
    (ha : specialization.p.a.val≤14) (hj : j.val<specialization.p.a.val)
    (small : draft.fors_indices.length≤35) (live : t.val<draft.fors_indices.length)
    (digit : idx=draft.fors_indices.val[t.val]!) (bounded : idx.val<2^specialization.p.a.val)
    (direct : t.val*draft.fors_stride.val+1+j.val<forest.val)
    (s : WorkerSetup.ForestState) (inv : ShapePrefix initial draft forest s) :
    WorkerSetup.Sends (fun k => WorkerSetup.HEIGHT specialization.p.a draft.fors_stride sub t idx j s k)
      (ShapePrefix initial draft forest) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold WorkerSetup.HEIGHT at returned
  obtain ⟨diff,d,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨base,b,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨high,h,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  simp only [lift,bind_ok] at returned
  obtain ⟨root,added,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  have rootEq := WorkerSetup.root_value draft.fors_indices specialization.p.a j t idx ha hj small live digit _ _ _ _ d b h added
  have room : (root.val+1)*2^j.val≤1048576 := by
    rw [rootEq]
    exact _root_.slhdsa.ParallelForsTicket.sibling_room _ _ _ _ ha hj small live (digit ▸ bounded)
  DELTA
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    try simp only [lift,bind_ok] at returned
    obtain ⟨baseSlot,mul,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨first,inc,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    try simp only [lift,bind_ok] at returned
    obtain ⟨slot,sum,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    refine ⟨(js1,ms,start),?_,returned⟩
    refine ⟨coverage_extend inv.witnesses ⟨_,(WorkerSetup.push_normal _ _ _ push).symm⟩,?_⟩
    intro last le item member
    change item∈js1.val at member
    rw [WorkerSetup.push_normal _ _ _ push,List.mem_append] at member
    rcases member with old | new
    · exact inv.shaped last le item old
    · obtain rfl := List.mem_singleton.mp new
      right
      refine ⟨?_,by omega,room⟩
      simpa only [WorkerSetup.add_value sum,WorkerSetup.add_value inc,WorkerSetup.mul_value mul,
        U32.cast_Usize_val_eq,show (1#usize).val=1 from by decide] using direct
  · simp only [zero,ite_false] at returned
    obtain ⟨chunks,c,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨next,n,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨ms1,mpush,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,call,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have lower : sub.val<j.val := by
      by_contra bad; apply zero; apply UScalar.eq_of_val_eq; change split.val=0;omega
    have amount := WorkerSetup.count_value j sub split chunks (by omega) sv c
    have within : root.val*2^split.val+chunks.val≤2^32 := by
      have pow : 2^split.val≤2^j.val := Nat.pow_le_pow_right (by decide) (by omega)
      rw [amount,←sv,←Nat.succ_mul]
      exact (Nat.mul_le_mul_left _ pow).trans (room.trans (by decide))
    have appended := CHUNKS root split sub weight start chunks js js1 (by omega) within call
    refine ⟨(js1,ms1,next),⟨?_,?_⟩,returned⟩
    · exact coverage_split inv.witnesses appended (WorkerSetup.push_normal _ _ _ mpush) live hj lower
        rootEq (by rwa [sv]) sv (WorkerSetup.add_value n) within
    intro last le item member
    change next.val≤last.val at le
    change item∈js1.val at member
    rw [appended,List.mem_append] at member
    rcases member with old | new
    · exact inv.shaped last (by change start.val≤_; rw [WorkerSetup.add_value n] at le; omega) item old
    · obtain ⟨chunk,live,rfl⟩ := List.mem_map.mp new
      right
      exact fors_chunk_shape {draft with fors_split_count:=last} forest root j sub split weight start chunks chunk
        (by omega) lower.le sv (by rwa [sv]) (List.mem_range.mp live) room (by simpa only [←WorkerSetup.add_value n] using le)

theorem TREE_ticket_queue (draft : WorkerSetup.Draft) (forest : Usize) (sub lo k : U32)
    (ha : specialization.p.a.val≤14) (depth : lo.val≤specialization.p.a.val)
    (size : k.val≤draft.fors_indices.length) (small : draft.fors_indices.length≤35)
    (digits : ∀ i<draft.fors_indices.length,draft.fors_indices.val[i]!.val<2^specialization.p.a.val)
    (capacity : ∀ i<draft.fors_indices.length, i*draft.fors_stride.val+specialization.p.a.val<forest.val)
    (s out : WorkerSetup.ForestState) (inv : ShapePrefix initial draft forest s)
    (ran : shake.slh.parallel.LOOP ⟨0#u32,k⟩ specialization.p.a draft.fors_indices s.1 draft.fors_stride
      s.2.1 s.2.2 ARGS = ok out) : ShapePrefix initial draft forest out := by
  unfold shake.slh.parallel.LOOP at ran
  apply WorkerSetup.checked_range _
    (fun t state k => WorkerSetup.TREE specialization.p.a draft.fors_indices draft.fors_stride ARGS t state k)
    _ _ _ _ _ _ _ inv ran
  · rintro it ⟨js,ms,start⟩
    exact WorkerSetup.TREE_source _ _ _ _ _ _ _ _ _
  · intro t live s inv
    have inside := live.trans_le size
    have fits := capacity _ inside
    intro T finish out returned
    obtain ⟨js,ms,start⟩ := s
    unfold WorkerSetup.TREE at returned
    simp only [lift,bind_ok] at returned
    obtain ⟨idx,read,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have actual : idx=draft.fors_indices.val[t.val]! := by
      obtain ⟨v,ran,data⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.index_usize_spec draft.fors_indices
        (UScalar.cast .Usize t) (by simpa using inside))
      rw [alloc.vec.Vec.index_slice_index] at read
      calc idx=v := Result.ok_injective (read.symm.trans ran)
           _=_ := by rw [data,←getElem!_pos,U32.cast_Usize_val_eq]
    LOW_ACTION
    obtain ⟨⟨jsOut,msOut,last⟩,inner,ret⟩ := WorkerSetup.split_normal _ _ _ returned
    refine ⟨(jsOut,msOut,last),?_,ret⟩
    unfold shake.slh.parallel.LOOP_loop0 at inner
    apply WorkerSetup.checked_range _
      (fun i state k => WorkerSetup.HEIGHT specialization.p.a draft.fors_stride sub t idx i state k)
      _ lo specialization.p.a _ _ _ _ CURRENT_INV inner
    · rintro it ⟨js,ms,start⟩
      exact WorkerSetup.HEIGHT_source _ _ _ _ _ _ _ _ _
    · intro j hj old good
      exact HEIGHT_shapes draft forest sub t idx j ha hj small inside actual (actual ▸ digits _ inside)
        (by omega) old good
