/-- The scalar and width-eight planners run the same per-chunk FORS loop.
Prove successful return from the index, vector and slot bounds. -/
theorem fors_chunks_return (root split height weight : U32) (start count : Usize)
    (base : alloc.vec.Vec shake.slh.parallel.WorkItem) (shiftFits : split.val<32)
    (indexFits : root.val*2^split.val+count.val ≤ 2^32)
    (slotFits : start.val+count.val ≤ Usize.max) (room : base.val.length+count.val ≤ Usize.max) :
    shake.slh.parallel.sign_loop4_loop0_loop0 ⟨0#usize,count⟩ base height root split start weight
      ⦃ out => out.val.length=base.val.length+count.val ⦄ := by
  unfold shake.slh.parallel.sign_loop4_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun s : core.ops.range.Range Usize × alloc.vec.Vec shake.slh.parallel.WorkItem => count.val-s.1.start.val)
    (inv := fun s => s.1.end=count ∧ s.1.start.val ≤ count.val ∧ s.2.val.length=base.val.length+s.1.start.val)
  · rintro ⟨it,jobs⟩ ⟨ends,upto,len⟩
    dsimp only at ends upto len ⊢
    unfold shake.slh.parallel.sign_loop4_loop0_loop0.body
    by_cases more : it.start.val<count.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [ends]) as ⟨_,_,tag,inc,last⟩
      simp only [tag,lift,bind_ok]
      step with U32.ShiftLeft_spec root split shiftFits as ⟨high,hv,_⟩
      have highVal : high.val=root.val*2^split.val := by
        rw [hv,Nat.shiftLeft_eq,Nat.mod_eq_of_lt];rw [U32.size_eq];omega
      have castVal := _root_.slhdsa.cast_u32_usize_val it.start (by omega)
      step as ⟨idx,_⟩
      all_goals try scalar_tac
      step as ⟨slot,_⟩
      all_goals try scalar_tac
      step with alloc.vec.Vec.push_spec jobs _ (by omega) as ⟨out,push⟩
      exact ⟨last.trans ends,by omega,by simp [push,len,inc,Nat.add_assoc],by omega⟩
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends];omega) as ⟨_,_,tag,_⟩
      simp only [tag,step_simps]
      exact (show it.start.val=count.val by omega) ▸ len
  · simp

/-- Direct and split node generation for one height of a single FORS tree.
The scalar policy enters this loop at its target height. -/
theorem fors_height_returns (wide : Bool) (a target t digit j : U32) (stride : Usize)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) (ms : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (start : Usize) (ha : a.val ≤ 14) (hj : j.val<a.val) (tree : t.val<35)
    (selected : digit.val<2^a.val) (sub : target.val ≤ a.val)
    (lower : wide=false → target.val ≤ j.val) (stepSize : stride.val=1+a.val)
    (jobsRoom : jobs.val.length+16384 ≤ Usize.max) (metaRoom : ms.val.length<Usize.max)
    (slotRoom : start.val+16384 ≤ Usize.max)
    {T : Type} (finish : WorkerSetup.ForestState → Result T) (post : T → Prop)
    (returns : ∀ (js : alloc.vec.Vec shake.slh.parallel.WorkItem) (metaRows : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (last : Usize),js.val.length ≤ jobs.val.length+16384 →
      metaRows.val.length ≤ ms.val.length+1 → last.val ≤ start.val+16384 → finish (js,metaRows,last) ⦃ post ⦄) :
    (if wide then WorkerSetup.wideHeight a stride target t digit j (jobs,ms,start) finish
     else WorkerSetup.scalarHeight a stride target t digit j (jobs,ms,start) finish)
      ⦃ post ⦄ := by
  obtain ⟨root,rootRun,rootVal⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.ParallelScalarFors.record_spec t a j digit tree ha hj selected)
  have rootRoom := _root_.slhdsa.ParallelScalarFors.sibling_room t.val a.val j.val digit.val tree ha hj selected
  rw [←rootVal] at rootRoom
  let sp := core.num.U32.saturating_sub j target
  have spVal : sp.val=j.val-target.val := by
    change (0 ⊔ (j.val-target.val))%2^32=_
    rw [Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by omega)]
  unfold _root_.slhdsa.ParallelScalarFors.recordRoot at rootRun
  obtain ⟨diff,subtracted,rest⟩ := WorkerSetup.split_normal _ _ _ rootRun
  obtain ⟨base,shifted,rest⟩ := WorkerSetup.split_normal _ _ _ rest
  obtain ⟨high,highRun,rest⟩ := WorkerSetup.split_normal _ _ _ rest
  simp only [lift,bind_tc_eq,bind_ok] at rest
  have rootAdded : base+(high ^^^ 1#u32)=ok root := rest
  have scalarSplit : wide=false → j-target=ok sp := by
    intro scalar
    obtain ⟨delta,run,dv⟩ := _root_.slhdsa.spec_imp_exists (UScalar.sub_spec (x:=j) (y:=target) (lower scalar))
    exact run.trans (congrArg ok (UScalar.eq_of_val_eq (dv.1.trans spVal.symm)))
  cases wide
  all_goals
    simp only [ite_false,ite_true,Bool.false_eq_true,WorkerSetup.scalarHeight,WorkerSetup.wideHeight,lift,bind_ok,uncurry,subtracted,shifted,highRun,rootAdded,scalarSplit]
  all_goals
    by_cases zero : sp=0#u32
    · simp only [show core.num.U32.saturating_sub j target=0#u32 from zero,zero,ite_true]
      step with U32.ShiftLeft_spec 1#u32 j (by omega) as ⟨weight,_,_⟩
      have tv : (UScalar.cast .Usize t).val=t.val := by simp
      have jv : (UScalar.cast .Usize j).val=j.val := by simp
      have product := Nat.mul_le_mul tree.le (show stride.val ≤ 15 by omega)
      have plat : 2^32-1 ≤ Usize.max := by agrind
      step with UScalar.mul_spec (x:=UScalar.cast .Usize t) (y:=stride) (by rw [UScalar.max_USize_eq,tv];omega) as ⟨base,mb⟩
      step with UScalar.add_spec (x:=base) (y:=1#usize) (by rw [UScalar.max_USize_eq];scalar_tac) as ⟨first,inc⟩
      step with UScalar.add_spec (x:=first) (y:=UScalar.cast .Usize j) (by rw [UScalar.max_USize_eq];scalar_tac) as ⟨slot,sum⟩
      step with alloc.vec.Vec.push_spec jobs _ (by omega) as ⟨out,push⟩
      apply returns <;> simp [push]
    · simp only [show core.num.U32.saturating_sub j target≠0#u32 from zero,zero,ite_false]
      have plat := System.Platform.le_numBits
      step with Usize.ShiftLeft_spec 1#usize sp (by omega) as ⟨count,cv,_⟩
      have powBound := Nat.pow_le_pow_right (by decide : 0<2) (show sp.val ≤ 14 by omega)
      have size : count.val=2^sp.val := by
        rw [cv,Usize.size,Usize.numBits];change (1 <<< sp.val) % 2^System.Platform.numBits=_
        rw [Nat.one_shiftLeft,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      have within := Nat.mul_le_mul_left (root.val+1) (Nat.pow_le_pow_right (by decide : 0<2) (show sp.val ≤ j.val by omega))
      rw [Nat.add_mul,Nat.one_mul] at within
      step with UScalar.add_spec (x:=start) (y:=count) (by rw [UScalar.max_USize_eq];omega) as ⟨next,nv⟩
      step with alloc.vec.Vec.push_spec ms _ metaRoom as ⟨newMeta,push⟩
      step with U32.ShiftLeft_spec 1#u32 target (by omega) as ⟨weight,_,_⟩
      try rw [show shake.slh.parallel.sign_loop8_loop0_loop0=shake.slh.parallel.sign_loop4_loop0_loop0 from rfl]
      step with fors_chunks_return root sp target weight start count jobs (by omega) (by omega)
        (by omega) (by omega) as ⟨out,length⟩
      apply returns
      · omega
      · simp [push]
      · omega

private abbrev ForestState := WorkerSetup.ForestState
private abbrev RangeState := core.ops.range.Range U32 × ForestState

/-- Lift per-index bounds on jobs, metadata and slots through an extracted
range loop, reserving enough representable space for each unvisited index. -/
private theorem forest_range_returns (first last : U32) (before : ForestState) (jobCost metaCost slotCost : Nat)
    (ordered : first.val ≤ last.val)
    (jobsRoom : before.1.val.length+(last.val-first.val)*jobCost ≤ Usize.max)
    (metaRoom : before.2.1.val.length+(last.val-first.val)*metaCost ≤ Usize.max)
    (slotRoom : before.2.2.val+(last.val-first.val)*slotCost ≤ Usize.max)
    (body : RangeState → Result (ControlFlow RangeState ForestState))
    (advance : ∀ (it : core.ops.range.Range U32) (s : ForestState), it.end=last → first.val ≤ it.start.val →
      it.start.val<last.val → s.1.val.length+jobCost ≤ Usize.max →
      s.2.1.val.length+metaCost ≤ Usize.max → s.2.2.val+slotCost ≤ Usize.max →
      ∃ next out, body (it,s)=ok (.cont (next,out)) ∧ next.end=last ∧ next.start.val=it.start.val+1 ∧
        out.1.val.length ≤ s.1.val.length+jobCost ∧ out.2.1.val.length ≤ s.2.1.val.length+metaCost ∧
        out.2.2.val ≤ s.2.2.val+slotCost)
    (stop : ∀ (it : core.ops.range.Range U32) (s : ForestState), it.end=last → it.start.val=last.val →
      body (it,s)=ok (.done s)) :
    loop body (⟨first,last⟩,before)
      ⦃ out => out.1.val.length ≤ before.1.val.length+(last.val-first.val)*jobCost ∧
         out.2.1.val.length ≤ before.2.1.val.length+(last.val-first.val)*metaCost ∧
         out.2.2.val ≤ before.2.2.val+(last.val-first.val)*slotCost ⦄ := by
  apply loop.spec_decr_nat (measure := fun q => last.val-q.1.start.val)
    (inv := fun q => q.1.end=last ∧ first.val ≤ q.1.start.val ∧ q.1.start.val ≤ last.val ∧
      q.2.1.val.length ≤ before.1.val.length+(q.1.start.val-first.val)*jobCost ∧
      q.2.2.1.val.length ≤ before.2.1.val.length+(q.1.start.val-first.val)*metaCost ∧
      q.2.2.2.val ≤ before.2.2.val+(q.1.start.val-first.val)*slotCost)
  · rintro ⟨it,s⟩ ⟨ends,lo,hi,jb,mb,sb⟩
    dsimp only at ends lo hi jb mb sb ⊢
    by_cases live : it.start.val<last.val
    · have stepCost (c : Nat) : (it.start.val-first.val)*c+c ≤ (last.val-first.val)*c := by
        rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega)
      have j := stepCost jobCost
      have m := stepCost metaCost
      have r := stepCost slotCost
      obtain ⟨next,out,ran,endEq,inc,j',m',s'⟩ := advance it s ends lo live (by omega) (by omega) (by omega)
      rw [ran]
      simp only [step_simps]
      have grow (c : Nat) : (next.start.val-first.val)*c=(it.start.val-first.val)*c+c := by
        rw [←Nat.succ_mul]; congr 1;omega
      exact ⟨endEq,by omega,by omega,by rw [grow];omega,by rw [grow];omega,by rw [grow];omega,by omega⟩
    · have eq : it.start.val=last.val := by omega
      rw [stop it s ends eq]
      simp only [step_simps]
      exact ⟨eq ▸ jb,eq ▸ mb,eq ▸ sb⟩
  · simpa using ordered

private abbrev RangeAction := U32 → ForestState →
  (ForestState → Result (ControlFlow RangeState ForestState)) → Result (ControlFlow RangeState ForestState)

private def rangeBody (action : RangeAction) (q : RangeState) : Result (ControlFlow RangeState ForestState) := do
  let (x,tail) ← core.iter.range.IteratorRange.next core.iter.range.StepU32 q.1
  match x with
  | none => ok (.done q.2)
  | some i => action i q.2 (fun out => ok (.cont (tail,out)))

private theorem action_range_returns (first last : U32) (s : ForestState) (jc mc sc : Nat)
    (bounds : first.val ≤ last.val)
    (jr : s.1.val.length+(last.val-first.val)*jc ≤ Usize.max)
    (mr : s.2.1.val.length+(last.val-first.val)*mc ≤ Usize.max)
    (sr : s.2.2.val+(last.val-first.val)*sc ≤ Usize.max)
    (action : RangeAction)
    (item : ∀ (i : U32) (st : ForestState) (tail : core.ops.range.Range U32),
      first.val ≤ i.val → i.val<last.val → st.1.val.length+jc ≤ Usize.max →
      st.2.1.val.length+mc ≤ Usize.max → st.2.2.val+sc ≤ Usize.max →
      ∃ out : ForestState,action i st (fun out => ok (.cont (tail,out)))=ok (.cont (tail,out)) ∧
        out.1.val.length ≤ st.1.val.length+jc ∧ out.2.1.val.length ≤ st.2.1.val.length+mc ∧ out.2.2.val ≤ st.2.2.val+sc) :
    loop (rangeBody action) (⟨first,last⟩,s)
      ⦃ out => out.1.val.length ≤ s.1.val.length+(last.val-first.val)*jc ∧
        out.2.1.val.length ≤ s.2.1.val.length+(last.val-first.val)*mc ∧
        out.2.2.val ≤ s.2.2.val+(last.val-first.val)*sc ⦄ := by
  apply forest_range_returns first last s jc mc sc bounds jr mr sr
  · intro it st ends lo live jb mb sb
    obtain ⟨⟨_,tail⟩,read,tag,inc,endEq⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [ends]))
    obtain ⟨out,ran,h⟩ := item it.start st tail lo live jb mb sb
    exact ⟨tail,out,by simp [rangeBody,read,tag,ran],endEq.trans ends,inc,h⟩
  · intro it st ends fin
    obtain ⟨⟨_,tail⟩,read,tag,_⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_U32_none_spec it (by rw [ends,fin]))
    simp [rangeBody,read,tag]

theorem fors_heights_return (wide : Bool) (first a target t digit : U32) (stride : Usize)
    (s : ForestState) (ha : a.val ≤ 14) (beginAt : first.val ≤ a.val) (tree : t.val<35)
    (selected : digit.val<2^a.val) (sub : target.val ≤ a.val)
    (lower : wide=false → target.val ≤ first.val) (stepSize : stride.val=1+a.val)
    (jr : s.1.val.length+(a.val-first.val)*16384 ≤ Usize.max)
    (mr : s.2.1.val.length+(a.val-first.val) ≤ Usize.max)
    (sr : s.2.2.val+(a.val-first.val)*16384 ≤ Usize.max) :
    ((if wide then shake.slh.parallel.sign_loop4_loop0 else shake.slh.parallel.sign_loop8_loop0)
      ⟨first,a⟩ a s.1 stride s.2.1 s.2.2 target t digit)
      ⦃ out => out.1.val.length ≤ s.1.val.length+(a.val-first.val)*16384 ∧
        out.2.1.val.length ≤ s.2.1.val.length+(a.val-first.val) ∧
        out.2.2.val ≤ s.2.2.val+(a.val-first.val)*16384 ⦄ := by
  let action : RangeAction := fun j st k =>
    if wide then WorkerSetup.wideHeight a stride target t digit j st k else WorkerSetup.scalarHeight a stride target t digit j st k
  have eq : ((if wide then shake.slh.parallel.sign_loop4_loop0 else shake.slh.parallel.sign_loop8_loop0)
      ⟨first,a⟩ a s.1 stride s.2.1 s.2.2 target t digit) = loop (rangeBody action) (⟨first,a⟩,s) := by
    rcases s with ⟨js,ms,slot⟩
    cases wide <;> simp only [ite_true,Bool.false_eq_true,ite_false,shake.slh.parallel.sign_loop4_loop0,
      shake.slh.parallel.sign_loop8_loop0] <;> congr 1 <;> funext q <;> rcases q with ⟨it,x,y,z⟩ <;> rfl
  rw [eq]
  apply WP.spec_mono (action_range_returns first a s 16384 1 16384 beginAt jr (by simpa using mr) sr action ?_)
  · intro x h
    simpa using h
  · intro i st tail lo live jb mb sb
    obtain ⟨js,ms,slot⟩ := st
    let Q : ControlFlow RangeState ForestState → Prop := fun flow => ∃ out : ForestState,flow=.cont (tail,out) ∧
      out.1.val.length ≤ js.val.length+16384 ∧ out.2.1.val.length ≤ ms.val.length+1 ∧ out.2.2.val ≤ slot.val+16384
    obtain ⟨flow,ran,out,rfl,props⟩ := _root_.slhdsa.spec_imp_exists (fors_height_returns wide a target t digit i stride
      js ms slot ha live tree selected sub (fun h => (lower h).trans lo) stepSize jb (by dsimp only at mb;omega) sb
      (fun out => ok (.cont (tail,out))) Q (by intro x y z j m s;simp only [step_simps];exact ⟨(x,y,z),rfl,j,m,s⟩))
    exact ⟨out,ran,props⟩

/-- Finish the scalar or width-eight height queues for every selected FORS
tree. The scalar branch includes the extra low-subtree ticket in its budget. -/
theorem fors_trees_return (wide : Bool) (k a first target : U32) (stride : Usize)
    (digits : alloc.vec.Vec U32) (s : ForestState) (ha : a.val ≤ 14) (hk : k.val ≤ 35)
    (count : k.val=digits.val.length) (selected : ∀ v∈digits.val,v.val<2^a.val)
    (beginAt : first.val ≤ a.val) (sub : target.val ≤ a.val)
    (lower : wide=false → target.val ≤ first.val) (stepSize : stride.val=1+a.val)
    (jr : s.1.val.length+k.val*229377 ≤ Usize.max) (mr : s.2.1.val.length+k.val*14 ≤ Usize.max)
    (sr : s.2.2.val+k.val*229376 ≤ Usize.max) :
    (if wide then shake.slh.parallel.sign_loop4 ⟨0#u32,k⟩ a digits s.1 stride s.2.1 s.2.2 first target
     else shake.slh.parallel.sign_loop8 ⟨0#u32,k⟩ a digits s.1 stride s.2.1 s.2.2 target first)
      ⦃ out => out.1.val.length ≤ s.1.val.length+k.val*229377 ∧ out.2.1.val.length ≤ s.2.1.val.length+k.val*14 ∧
        out.2.2.val ≤ s.2.2.val+k.val*229376 ⦄ := by
  let action : RangeAction := fun t st finish =>
    if wide then WorkerSetup.wideTree a digits stride first target t st finish
    else WorkerSetup.scalarTree a digits stride target first t st finish
  have whole := action_range_returns 0#u32 k s 229377 14 229376 (by simp)
    (by simpa using jr) (by simpa using mr) (by simpa using sr) action
  have eq : (if wide then shake.slh.parallel.sign_loop4 ⟨0#u32,k⟩ a digits s.1 stride s.2.1 s.2.2 first target
      else shake.slh.parallel.sign_loop8 ⟨0#u32,k⟩ a digits s.1 stride s.2.1 s.2.2 target first)=
      loop (rangeBody action) (⟨0#u32,k⟩,s) := by
    rcases s with ⟨js,ms,slot⟩
    cases wide <;> simp only [ite_true,Bool.false_eq_true,ite_false,shake.slh.parallel.sign_loop4,
      shake.slh.parallel.sign_loop8] <;> congr 1 <;> funext q <;> rcases q with ⟨it,x,y,z⟩ <;> rfl
  rw [eq]
  apply WP.spec_mono (whole ?_)
  · intro out h;simpa using h
  · rintro t ⟨js,ms,slot⟩ tail _ live jb mb sb
    dsimp only at jb mb sb
    obtain ⟨digit,read,atDigit⟩ := _root_.slhdsa.spec_imp_exists
      (alloc.vec.Vec.index_usize_spec digits (UScalar.cast .Usize t) (by simpa [alloc.vec.Vec.length,←count] using live))
    have digitBound : digit.val<2^a.val := by rw [atDigit];exact selected _ (List.getElem_mem ..)
    have inner (js' : alloc.vec.Vec shake.slh.parallel.WorkItem) (one : js'.val.length ≤ js.val.length+1) :=
      fors_heights_return wide first a target t digit stride (js',ms,slot) ha beginAt (by omega)
        digitBound sub lower stepSize (by dsimp only;omega) (by dsimp only;omega) (by dsimp only;omega)
    cases wide
    · obtain ⟨weight,shift,_⟩ := _root_.slhdsa.spec_imp_exists (U32.ShiftLeft_spec 1#u32 first (by omega))
      obtain ⟨js',pushed,append⟩ := _root_.slhdsa.spec_imp_exists
        (alloc.vec.Vec.push_spec js (⟨weight,.ForsTreeLow t first⟩ : shake.slh.parallel.WorkItem) (by omega))
      have size : js'.val.length=js.val.length+1 := by simp [append]
      obtain ⟨⟨out,rows,last⟩,run,burden⟩ := _root_.slhdsa.spec_imp_exists (inner js' size.le)
      refine ⟨(out,rows,last),?_,?_⟩
      · simp only [action,Bool.false_eq_true,ite_false,WorkerSetup.scalarTree,uncurry,lift,bind_ok,
          alloc.vec.Vec.index_slice_index,read,shift,pushed]
        simp only [Bool.false_eq_true,ite_false] at run
        simp only [run,bind_ok,uncurry]
      · obtain ⟨h₁,h₂,h₃⟩ := burden
        dsimp only at h₁ h₂ h₃ ⊢
        exact ⟨by omega,by omega,by omega⟩
    · obtain ⟨⟨out,rows,last⟩,run,burden⟩ := _root_.slhdsa.spec_imp_exists (inner js (by omega))
      refine ⟨(out,rows,last),?_,?_⟩
      · simp only [action,ite_true,WorkerSetup.wideTree,uncurry,lift,bind_ok,alloc.vec.Vec.index_slice_index,read]
        simp only [ite_true] at run
        simp only [run,bind_ok,uncurry]
      · obtain ⟨h₁,h₂,h₃⟩ := burden
        dsimp only at h₁ h₂ h₃ ⊢
        exact ⟨by omega,by omega,by omega⟩

theorem forest_without_batch {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    (disabled : shake.batch.available N=ok false) : ForestReturns N := by
  intro threads last stride slots jobs layers digits ms
  dsimp only
  intro count selected budget stepSize
  let p := stagedParams specialization.p
  let target := if p.a≥10#u32 then 9#u32 else p.a
  let first := core.cmp.impls.OrdU32.min p.a target
  have ha : p.a.val ≤ 14 := pn.valid.a_le
  have hk : p.k.val ≤ 35 := pn.valid.k_le
  have threshold : target.val ≤ p.a.val := by unfold target;split <;> scalar_tac
  have lo : first.val=target.val := by
    change (if target<p.a then target else p.a).val=target.val
    split <;> scalar_tac
  have selectedTarget : (if p.a≥10#u32 then ok 9#u32 else ok p.a)=ok target := by simp [target,apply_ite ok]
  have plat : 2^32-1 ≤ Usize.max := by agrind
  let s : ForestState := (jobs,alloc.vec.Vec.new _,0#usize)
  obtain ⟨⟨out,rows,size⟩,ran,_⟩ := _root_.slhdsa.spec_imp_exists
    (fors_trees_return false p.k p.a first target stride digits s ha hk count.symm selected (lo ▸ threshold) threshold
      (fun _ => lo.ge) stepSize (by dsimp only [s];omega) (by simp [s,alloc.vec.Vec.new];omega) (by simp [s];omega))
  simp only [Bool.false_eq_true,ite_false] at ran
  unfold WorkerSetup.prepareForest
  dsimp only [s,first,p] at ran
  dsimp only [p] at selectedTarget
  simp only [disabled,bind_ok,Bool.false_eq_true,ite_false,selectedTarget,lift]
  rw [ran]
  simp only [bind_ok,uncurry]
  exact ⟨_,rfl⟩

theorem fors_low_groups_return (k lo : Usize) (height : U32) (shallow : height.val ≤ 14)
    (width : 0<shake256.parallel.WIDTH.val) (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (room : jobs.val.length+k.val ≤ Usize.max) :
    shake.slh.parallel.sign_loop3 ⟨⟨lo,k⟩,shake256.parallel.WIDTH⟩ k jobs height
      ⦃ out => out.val.length ≤ jobs.val.length+(k.val-lo.val) ⦄ := by
  unfold shake.slh.parallel.sign_loop3
  let Iter := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
  apply loop.spec_decr_nat (measure := fun s : Iter × alloc.vec.Vec shake.slh.parallel.WorkItem => k.val-s.1.iter.start.val)
    (inv := fun s => s.1.iter.end=k ∧ s.1.step_by=shake256.parallel.WIDTH ∧
      s.2.val.length+(k.val-s.1.iter.start.val) ≤ jobs.val.length+(k.val-lo.val))
  · rintro ⟨it,js⟩ ⟨ends,stepEq,budget⟩
    dsimp only at ends stepEq budget ⊢
    unfold shake.slh.parallel.sign_loop3.body
    obtain ⟨⟨o,tail⟩,next,info,last,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it (by rwa [stepEq]))
    rw [next,bind_ok]
    by_cases live : it.iter.start.val < it.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag,bind_ok,lift]
      rw [ends] at live
      step with UScalar.sub_spec (x:=k) (y:=it.iter.start) live.le as ⟨rem,_⟩
      step with U32.ShiftLeft_spec _ height (by omega) as ⟨weight,_,_⟩
      step with alloc.vec.Vec.push_spec js _ (by omega) as ⟨out,push⟩
      rw [ends,stepEq] at inc
      have grows : it.iter.start.val < tail.iter.start.val := by rw [inc];omega
      have size : out.val.length=js.val.length+1 := by simp [push]
      exact ⟨last.trans ends,stride.trans stepEq,by omega,by omega⟩
    · simp only [ite_eq_right live] at info
      obtain ⟨tag,_⟩ := info
      simp only [tag,step_simps]
      omega
  · simp

theorem forest_eight {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    (enabled : shake.batch.available N=ok true) (width : shake256.parallel.WIDTH=8#usize) : ForestReturns N := by
  intro threads last stride slots jobs layers digits ms
  dsimp only
  intro count selected budget stepSize
  let p := stagedParams specialization.p
  let k := UScalar.cast .Usize p.k
  let target := if p.a≥10#u32 then 9#u32 else if p.a≥9#u32 then 8#u32 else p.a
  let first := core.cmp.impls.OrdU32.min p.a 3#u32
  have ha : p.a.val ≤ 14 := pn.valid.a_le
  have hk : p.k.val ≤ 35 := pn.valid.k_le
  have kBound : k.val ≤ 35 := by simpa [k] using hk
  have div : target.val ≤ p.a.val := by unfold target;split <;> (try split) <;> scalar_tac
  have lo : first.val ≤ p.a.val := by change (if 3#u32<p.a then 3#u32 else p.a).val ≤ _;split <;> scalar_tac
  have choice : (if p.a≥10#u32 then ok 9#u32 else if p.a≥9#u32 then ok 8#u32 else ok p.a)=ok target := by
    unfold target;split <;> (try split) <;> rfl
  have plat : 2^32-1 ≤ Usize.max := by agrind
  obtain ⟨low,built,num⟩ := _root_.slhdsa.spec_imp_exists (fors_low_groups_return k 0#usize first (by omega)
    (by rw [width];decide) jobs (by omega))
  have budget' : low.val.length ≤ jobs.val.length+k.val := by simpa using num
  let s : ForestState := (low,alloc.vec.Vec.new _,0#usize)
  obtain ⟨⟨out,rows,size⟩,ran,_⟩ := _root_.slhdsa.spec_imp_exists
    (fors_trees_return true p.k p.a first target stride digits s ha hk count.symm selected lo div (by simp)
      stepSize (by dsimp only [s];omega) (by simp [s,alloc.vec.Vec.new];omega) (by simp [s];omega))
  have nonzero : shake256.parallel.WIDTH.val≠0 := by rw [width];decide
  simp only [ite_true] at ran
  dsimp only [s,first,p] at ran
  dsimp only [first,k,p] at built
  dsimp only [p] at choice
  unfold WorkerSetup.prepareForest
  simp only [enabled,bind_ok,ite_true,if_pos width,core.iter.traits.iterator.Iterator.step_by.trait_default,
    core.iter.traits.iterator.Iterator.step_by.default,lift,choice]
  simp only [nonzero,ite_false,bind_ok,built,ran,uncurry]
  exact ⟨_,rfl⟩

/-- Both width-eight policies finish the actual FORS queue. CPU detection
selects the policy using the backend probe for the specialized parameter set. -/
theorem setup_eight {N : Usize} (pn : _root_.slhdsa.PN specialization.p N) (width : shake256.parallel.WIDTH=8#usize)
    {threads : Usize} (query : pool.available_threads=ok threads) (sorter : SortReturns N)
    (constructors : ConstructorsReturn N) : SetupReturns (N:=N) := by
  apply setup_of_planner pn sorter constructors (planner_of_forest pn query ?_)
  have probe := _root_.slhdsa.RawFors.mode_for_host _root_.slhdsa.WorkerCrypto.rootHost specialization.p pn
  change shake.batch.available N=ok _ at probe
  cases tag : decide ((_root_.slhdsa.RawFors.modeFor _root_.slhdsa.WorkerCrypto.rootHost).policy ≠ .scalar) with
  | false => exact forest_without_batch pn (tag ▸ probe)
  | true => exact forest_eight pn (tag ▸ probe) width
