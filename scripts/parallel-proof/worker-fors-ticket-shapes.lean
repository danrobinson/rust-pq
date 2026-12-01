open Aeneas.Std.ControlFlow
private abbrev Tickets := alloc.vec.Vec shake.slh.parallel.WorkItem

/-- A successful push for every yielded chunk appends exactly the source
tickets in order, including with a nonempty incoming queue. -/
private theorem append_range (limit : Usize) (base : Tickets)
    (emit : Nat → shake.slh.parallel.WorkItem)
    (body : core.ops.range.Range Usize × Tickets →
      Result (ControlFlow (core.ops.range.Range Usize × Tickets) Tickets))
    (one : ∀ (it : core.ops.range.Range Usize) (js : Tickets), it.end=limit →
      it.start.val<limit.val → ∀ flow, body (it,js)=ok flow →
      ∃ next out, flow=cont (next,out) ∧ next.end=limit ∧ next.start.val=it.start.val+1 ∧
        out.val=js.val++[emit it.start.val])
    (doneAt : ∀ (it : core.ops.range.Range Usize) (js : Tickets), it.end=limit →
       it.start.val=limit.val → body (it,js)=ok (done js))
    (out : Tickets) (ran : loop body (⟨0#usize,limit⟩,base)=ok out) :
    out.val=base.val++(List.range limit.val).map emit := by
  apply WorkerSetup.loop_normal body (fun q => limit.val-q.1.start.val)
    (fun q => q.1.end=limit ∧ q.1.start.val≤limit.val ∧
      q.2.val=base.val++(List.range q.1.start.val).map emit) _ _ _ _ _ ran
  · rintro ⟨it,js⟩ ⟨ends,le,old⟩ flow evaluated
    dsimp only at ends le old ⊢
    by_cases live : it.start.val<limit.val
    · obtain ⟨next,updated,rfl,e,inc,pushed⟩ := one it js ends live flow evaluated
      exact ⟨⟨e,by dsimp;omega,by simpa [inc,List.range_succ,old] using pushed⟩,by dsimp;omega⟩
    · have last : it.start.val=limit.val := by omega
      cases Result.ok_injective ((doneAt it js ends last).symm.trans evaluated)
      simpa [last] using old
  · simp

def forsChunk (root split height weight : U32) (start : Usize) (chunk : Nat) :
    shake.slh.parallel.WorkItem :=
  ⟨weight,.ForsNodeSplit ⟨BitVec.ofNat 32 (root.val*2^split.val+chunk)⟩ height
    ⟨BitVec.ofNat _ (start.val+chunk)⟩⟩

/-- The eight-lane and scalar source plans insert the same consecutive
absolute FORS nodes, with their own physical split-table destinations. -/
theorem fors_chunks (root split height weight : U32) (start count : Usize) (jobs out : Tickets)
    (power : split.val<32) (within : root.val*2^split.val+count.val≤2^32)
    (ran : shake.slh.parallel.sign_loop4_loop0_loop0 ⟨0#usize,count⟩ jobs height root split start weight=ok out) :
    out.val=jobs.val++(List.range count.val).map (forsChunk root split height weight start) := by
  apply append_range count jobs _ _ _ _ out ran
  · intro it js ends live flow ran
    obtain ⟨⟨_,next⟩,nxt,tag,inc,e⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [ends]))
    unfold shake.slh.parallel.sign_loop4_loop0_loop0.body at ran
    dsimp only at ran
    rw [nxt,bind_ok] at ran
    simp only [tag,lift,bind_ok] at ran
    obtain ⟨high,shift,hv,_⟩ := _root_.slhdsa.spec_imp_exists (U32.ShiftLeft_spec root split power)
    simp only [shift,bind_ok] at ran
    obtain ⟨idx,add,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨slot,put,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨tail,pushed,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    have bv : high.val=root.val*2^split.val := by
      rw [hv,Nat.shiftLeft_eq,Nat.mod_eq_of_lt];rw [U32.size_eq];omega
    have iv := WorkerSetup.add_value add
    have cast := _root_.slhdsa.cast_u32_usize_val it.start (by omega)
    have ie : idx=(⟨BitVec.ofNat 32 (root.val*2^split.val+it.start.val)⟩ : U32) := by
      apply UScalar.eq_of_val_eq
      change idx.val=_%2^32
      rw [Nat.mod_eq_of_lt (by omega),iv,bv,cast]
    have se : slot=(⟨BitVec.ofNat _ (start.val+it.start.val)⟩ : Usize) := by
      apply UScalar.eq_of_val_eq
      change slot.val=_%2^UScalarTy.Usize.numBits
      rw [←WorkerSetup.add_value put]
      exact (Nat.mod_eq_of_lt (show slot.val<2^UScalarTy.Usize.numBits from slot.bv.isLt)).symm
    refine ⟨next,tail,(Result.ok_injective ran).symm,e.trans ends,inc,?_⟩
    rw [WorkerSetup.push_normal _ _ _ pushed,ie,se]
    rfl
  · intro it js ends stop
    obtain ⟨⟨_,_⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends,stop]))
    simp [shake.slh.parallel.sign_loop4_loop0_loop0.body,nxt,tag]

theorem scalar_fors_chunks (root split height weight : U32) (start count : Usize) (jobs out : Tickets)
    (power : split.val<32) (within : root.val*2^split.val+count.val≤2^32)
    (ran : shake.slh.parallel.sign_loop8_loop0_loop0 ⟨0#usize,count⟩ jobs height root split start weight=ok out) :
    out.val=jobs.val++(List.range count.val).map (forsChunk root split height weight start) :=
  fors_chunks root split height weight start count jobs out power within ran

def batchChunk (first active : Usize) (level height : U32) (start count : Usize)
    (weight : U32) (chunk : Nat) : shake.slh.parallel.WorkItem :=
  ⟨weight,.ForsShakeSplit (UScalar.cast .U16 first) (UScalar.cast .U8 active)
    (UScalar.cast .U8 level) (UScalar.cast .U8 height) ⟨BitVec.ofNat 32 chunk⟩ start count⟩

theorem batch_fors_chunks (first active : Usize) (level height weight : U32) (start count : Usize)
    (jobs out : Tickets) (bounded : count.val≤2^32)
    (ran : shake.slh.parallel.sign_loop6_loop0_loop1 ⟨0#usize,count⟩ jobs height first active level count start weight=ok out) :
    out.val=jobs.val++(List.range count.val).map (batchChunk first active level height start count weight) := by
  apply append_range count jobs _ _ _ _ out ran
  · intro it js ends live flow ran
    obtain ⟨⟨_,next⟩,nxt,tag,inc,e⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [ends]))
    unfold shake.slh.parallel.sign_loop6_loop0_loop1.body at ran
    dsimp only at ran
    rw [nxt,bind_ok] at ran
    simp only [tag,lift,bind_ok] at ran
    obtain ⟨tail,pushed,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    refine ⟨next,tail,(Result.ok_injective ran).symm,e.trans ends,inc,?_⟩
    have eq : UScalar.cast .U32 it.start = (⟨BitVec.ofNat 32 it.start.val⟩ : U32) := by
      apply UScalar.eq_of_val_eq
      change (UScalar.cast .U32 it.start).val=it.start.val%2^32
      rw [_root_.slhdsa.cast_u32_usize_val it.start (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [WorkerSetup.push_normal _ _ _ pushed,eq]
    rfl
  · intro it js ends stop
    obtain ⟨⟨_,_⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends,stop]))
    simp [shake.slh.parallel.sign_loop6_loop0_loop1.body,nxt,tag]

theorem fors_chunk_shape (d : WorkerSetup.Draft) (forest : Usize) (root j z split weight : U32)
    (start count : Usize) (c : Nat) (level : j.val≤14) (lower : z.val≤j.val)
    (delta : split.val=j.val-z.val) (chunks : count.val=2^split.val) (live : c<count.val)
    (room : (root.val+1)*2^j.val≤1048576) (fits : start.val+count.val≤d.fors_split_count.val) :
    RowShape d forest (forsChunk root split z weight start c) := by
  have cap := _root_.slhdsa.ParallelForsTicket.sub_room root.val j.val z.val c room lower (by simpa [chunks,delta] using live)
  have pow : 0<2^z.val := Nat.two_pow_pos _
  have node : root.val*2^split.val+c<2^32 := by rw [delta]; nlinarith
  have slot : start.val+c<2^UScalarTy.Usize.numBits := by
    have : d.fors_split_count.val<2^UScalarTy.Usize.numBits := d.fors_split_count.bv.isLt
    omega
  change (start.val+c)%_ < _ ∧ z.val≤14 ∧ ((root.val*2^split.val+c)%2^32+1)*2^z.val≤1048576
  rw [Nat.mod_eq_of_lt node,Nat.mod_eq_of_lt slot,delta]
  exact ⟨by omega,by omega,cap⟩

theorem batch_chunk_shape (d : WorkerSetup.Draft) (forest first active : Usize) (j z weight : U32)
    (start count : Usize) (c : Nat) (small : d.fors_indices.length≤35)
    (lo : 0<active.val) (width : active.val≤WIDTH) (trees : first.val+active.val≤d.fors_indices.length)
    (level : j.val<specialization.p.a.val) (ha : specialization.p.a.val≤14) (lower : z.val≤j.val)
    (chunks : count.val=2^(j.val-z.val)) (live : c<count.val)
    (kernel : WIDTH#usize≠8#usize ∨ z.val<3)
    (fits : start.val+active.val*count.val≤d.fors_split_count.val) :
    RowShape d forest (batchChunk first active j z start count weight c) := by
  have fc : (UScalar.cast .U16 first).val=first.val := by scalar_tac
  have ac : (UScalar.cast .U8 active).val=active.val := by scalar_tac
  have jc : (UScalar.cast .U8 j).val=j.val := by scalar_tac
  have zc : (UScalar.cast .U8 z).val=z.val := by scalar_tac
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j.val-z.val≤14)
  have cc : c<2^32 := by rw [chunks] at live;omega
  simp only [batchChunk,RowShape,fc,ac,jc,zc]
  change _ ∧ _ ∧ _ ∧ c%2^32<_ ∧ _ ∧ _
  rw [Nat.mod_eq_of_lt cc]
  refine ⟨⟨lo,width,trees⟩,level,lower,by rwa [←chunks],kernel,?_⟩
  intro lane inside
  change start.val+lane*count.val+c%2^32<_
  rw [Nat.mod_eq_of_lt cc]
  have le := Nat.mul_le_mul_right count.val (by omega : lane+1≤active.val)
  rw [Nat.add_mul,one_mul] at le
  omega
