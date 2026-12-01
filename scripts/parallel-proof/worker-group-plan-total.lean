/-- A bounded usize iterator that appends exactly one vector entry per index. -/
private theorem append_range_returns {T : Type} (count : Usize) (initial : alloc.vec.Vec T)
    (body : core.ops.range.Range Usize × alloc.vec.Vec T → Result
      (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (room : initial.val.length+count.val ≤ Usize.max)
    (emit : ∀ it (xs : alloc.vec.Vec T),it.end=count → it.start.val<count.val → xs.val.length<Usize.max →
      ∃ tail out,body (it,xs)=ok (.cont (tail,out)) ∧ tail.end=count ∧ tail.start.val=it.start.val+1 ∧
        out.val.length=xs.val.length+1)
    (stop : ∀ it (xs : alloc.vec.Vec T),it.end=count → it.start.val=count.val → body (it,xs)=ok (.done xs)) :
    loop body (⟨0#usize,count⟩,initial) ⦃ out => out.val.length=initial.val.length+count.val ⦄ := by
  apply loop.spec_decr_nat (measure := fun q => count.val-q.1.start.val)
    (inv := fun q => q.1.end=count ∧ q.1.start.val ≤ count.val ∧ q.2.val.length=initial.val.length+q.1.start.val)
  · rintro ⟨it,xs⟩ ⟨ends,upto,size⟩
    dsimp only at ends upto size ⊢
    by_cases more : it.start.val<count.val
    · obtain ⟨tail,out,run,endEq,inc,newSize⟩ := emit it xs ends more (by omega)
      rw [run];simp only [step_simps]
      exact ⟨endEq,by omega,by omega,by omega⟩
    · have eq : it.start.val=count.val := by omega
      rw [stop it xs ends eq];simp only [step_simps];omega
  · simp

theorem group_chunks_return (first active chunks base : Usize) (j sub weight : U32)
    (js : alloc.vec.Vec shake.slh.parallel.WorkItem) (room : js.val.length+chunks.val ≤ Usize.max) :
    shake.slh.parallel.sign_loop6_loop0_loop1 ⟨0#usize,chunks⟩ js sub first active j chunks base weight
      ⦃ out => out.val.length=js.val.length+chunks.val ⦄ := by
  unfold shake.slh.parallel.sign_loop6_loop0_loop1
  apply append_range_returns chunks js _ room
  · intro it xs ends more fits
    obtain ⟨⟨_,tail⟩,next,tag,inc,last⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [ends]))
    simp only [shake.slh.parallel.sign_loop6_loop0_loop1.body,next,tag,lift,bind_ok,uncurry]
    obtain ⟨out,ran,added⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.push_spec xs
      (⟨weight,.ForsShakeSplit (UScalar.cast .U16 first) (UScalar.cast .U8 active) (UScalar.cast .U8 j)
        (UScalar.cast .U8 sub) (UScalar.cast .U32 it.start) base chunks⟩ : shake.slh.parallel.WorkItem) fits)
    exact ⟨tail,out,by simp only [ran,bind_ok],last.trans ends,inc,by simp [added]⟩
  · intro it xs ends eq
    obtain ⟨⟨_,_⟩,next,tag,_⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends,eq]))
    simp [shake.slh.parallel.sign_loop6_loop0_loop1.body,next,tag]

theorem group_meta_return (first active chunks base : Usize) (a j target : U32) (digits : alloc.vec.Vec U32)
    (ms : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (room : ms.val.length+active.val ≤ Usize.max)
    (ha : a.val ≤ 14) (hj : j.val<a.val) (count : digits.val.length ≤ 35)
    (trees : first.val+active.val ≤ digits.val.length) (selected : ∀ x∈digits.val,x.val<2^a.val)
    (slots : base.val+active.val*chunks.val ≤ Usize.max) :
    shake.slh.parallel.sign_loop6_loop0_loop0 ⟨0#usize,active⟩ a digits ms target first j chunks base
      ⦃ out => out.val.length=ms.val.length+active.val ⦄ := by
  unfold shake.slh.parallel.sign_loop6_loop0_loop0
  apply append_range_returns active ms _ room
  · intro it xs ends more fits
    obtain ⟨⟨_,tail⟩,next,tag,inc,last⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [ends]))
    have plat : 2^32-1 ≤ Usize.max := by agrind
    obtain ⟨i,add,iv⟩ := _root_.slhdsa.spec_imp_exists (UScalar.add_spec (x:=first) (y:=it.start) (by rw [UScalar.max_USize_eq];omega))
    let t := UScalar.cast .U32 i
    have treeVal : t.val=i.val := _root_.slhdsa.cast_u32_usize_val i (by omega)
    obtain ⟨digit,read,dv⟩ := _root_.slhdsa.spec_imp_exists
      (alloc.vec.Vec.index_usize_spec digits (UScalar.cast .Usize t) (by simp only [U32.cast_Usize_val_eq];change t.val<digits.val.length;omega))
    have bounded : digit.val<2^a.val := by rw [dv];exact selected _ (List.getElem_mem ..)
    obtain ⟨root,rootRun,_⟩ := _root_.slhdsa.spec_imp_exists
      (_root_.slhdsa.ParallelScalarFors.record_spec t a j digit (by omega) ha hj bounded)
    unfold _root_.slhdsa.ParallelScalarFors.recordRoot at rootRun
    obtain ⟨d,sub,rest⟩ := WorkerSetup.split_normal _ _ _ rootRun
    obtain ⟨left,shift,rest⟩ := WorkerSetup.split_normal _ _ _ rest
    obtain ⟨high,hi,rest⟩ := WorkerSetup.split_normal _ _ _ rest
    simp only [lift,bind_tc_eq,bind_ok] at rest
    have space := Nat.mul_le_mul_right chunks.val more.le
    obtain ⟨offset,prod,ov⟩ := _root_.slhdsa.spec_imp_exists (UScalar.mul_spec (x:=it.start) (y:=chunks)
      (by rw [UScalar.max_USize_eq];omega))
    obtain ⟨slot,placed,_⟩ := _root_.slhdsa.spec_imp_exists (UScalar.add_spec (x:=base) (y:=offset)
      (by rw [UScalar.max_USize_eq];omega))
    obtain ⟨out,pushed,added⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.push_spec xs
      (⟨t,j,root,target,slot,chunks⟩ : shake.slh.parallel.ForsSplitMeta) fits)
    dsimp only [t] at read shift pushed
    refine ⟨tail,out,?_,last.trans ends,inc,by simp [added]⟩
    simp only [shake.slh.parallel.sign_loop6_loop0_loop0.body,next,tag,lift,bind_ok,uncurry,add,sub,shift,
      alloc.vec.Vec.index_slice_index,read,hi,rest,prod,placed,pushed]
  · intro it xs ends eq
    obtain ⟨⟨_,_⟩,next,tag,_⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends,eq]))
    simp [shake.slh.parallel.sign_loop6_loop0_loop0.body,next,tag]

private theorem group_height_returns (first active : Usize) (a j target : U32) (digits : alloc.vec.Vec U32)
    (js : alloc.vec.Vec shake.slh.parallel.WorkItem) (ms : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (start : Usize) (ha : a.val ≤ 14) (hj : j.val<a.val) (lower : target.val ≤ j.val)
    (count : digits.val.length ≤ 35) (trees : first.val+active.val ≤ digits.val.length)
    (selected : ∀ v∈digits.val,v.val<2^a.val)
    (jr : js.val.length+16384 ≤ Usize.max) (mr : ms.val.length+35 ≤ Usize.max) (sr : start.val+573440 ≤ Usize.max)
    {T : Type} (finish : ForestState → Result T) (post : T → Prop)
    (returns : ∀ (out : ForestState),out.1.val.length ≤ js.val.length+16384 → out.2.1.val.length ≤ ms.val.length+35 →
      out.2.2.val ≤ start.val+573440 → finish out ⦃ post ⦄) :
    WorkerSetup.groupHeight a digits target first active j (js,ms,start) finish ⦃ post ⦄ := by
  unfold WorkerSetup.groupHeight
  step with UScalar.sub_spec (x:=j) (y:=target) lower as ⟨split,diff⟩
  have plat := System.Platform.le_numBits
  step with Usize.ShiftLeft_spec 1#usize split (by omega) as ⟨chunks,shift,_⟩
  have cb : chunks.val ≤ 16384 := by
    rw [shift,Usize.size,Usize.numBits];change (1 <<< split.val)%_ ≤ _
    rw [Nat.one_shiftLeft];exact (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by decide : 0<2) (show split.val ≤ 14 by omega))
  have ab : active.val ≤ 35 := by omega
  have limit := Nat.mul_le_mul ab cb
  by_cases zero : split=0#u32
  · simp only [zero,ite_true]
    step with U32.ShiftLeft_spec 1#u32 j (by omega) as ⟨weight,_,_⟩
    simp only [lift,bind_ok]
    step with alloc.vec.Vec.push_spec js _ (by omega) as ⟨out,push⟩
    apply returns <;> simp [push]
  · simp only [zero,ite_false]
    step with UScalar.mul_spec (x:=active) (y:=chunks) (by rw [UScalar.max_USize_eq];omega) as ⟨total,product⟩
    step with UScalar.add_spec (x:=start) (y:=total) (by rw [UScalar.max_USize_eq];omega) as ⟨last,sum⟩
    step with group_meta_return first active chunks start a j target digits ms (by omega) ha hj count trees selected
      (by omega) as ⟨rows,addedRows⟩
    step with U32.ShiftLeft_spec 1#u32 target (by omega) as ⟨weight,_,_⟩
    step with group_chunks_return first active chunks start j target weight js (by omega) as ⟨out,addedJobs⟩
    apply returns <;> dsimp only <;> omega

private theorem group_heights_return (first active : Usize) (a lo target : U32) (digits : alloc.vec.Vec U32)
    (s : ForestState) (ha : a.val ≤ 14) (beginAt : lo.val ≤ a.val) (lower : target.val ≤ lo.val)
    (count : digits.val.length ≤ 35) (trees : first.val+active.val ≤ digits.val.length)
    (selected : ∀ v∈digits.val,v.val<2^a.val)
    (jr : s.1.val.length+(a.val-lo.val)*16384 ≤ Usize.max)
    (mr : s.2.1.val.length+(a.val-lo.val)*35 ≤ Usize.max)
    (sr : s.2.2.val+(a.val-lo.val)*573440 ≤ Usize.max) :
    shake.slh.parallel.sign_loop6_loop0 ⟨lo,a⟩ a digits s.1 s.2.1 s.2.2 target first active
      ⦃ out => out.1.val.length ≤ s.1.val.length+(a.val-lo.val)*16384 ∧
        out.2.1.val.length ≤ s.2.1.val.length+(a.val-lo.val)*35 ∧ out.2.2.val ≤ s.2.2.val+(a.val-lo.val)*573440 ⦄ := by
  let action : RangeAction := fun i st k => WorkerSetup.groupHeight a digits target first active i st k
  have eq : shake.slh.parallel.sign_loop6_loop0 ⟨lo,a⟩ a digits s.1 s.2.1 s.2.2 target first active=
      loop (rangeBody action) (⟨lo,a⟩,s) := by
    rcases s with ⟨x,y,z⟩
    unfold shake.slh.parallel.sign_loop6_loop0
    congr 1 <;> funext q <;> rcases q with ⟨it,x,y,z⟩ <;> rfl
  rw [eq]
  apply action_range_returns lo a s 16384 35 573440 beginAt jr mr sr action
  rintro j ⟨js,ms,start⟩ tail le live jb mb sb
  let Q : ControlFlow RangeState ForestState → Prop := fun flow => ∃ out : ForestState,flow=.cont (tail,out) ∧
    out.1.val.length ≤ js.val.length+16384 ∧ out.2.1.val.length ≤ ms.val.length+35 ∧ out.2.2.val ≤ start.val+573440
  obtain ⟨flow,ran,out,rfl,h⟩ := _root_.slhdsa.spec_imp_exists (group_height_returns first active a j target digits
    js ms start ha live (lower.trans le) count trees selected jb mb sb
    (fun out => ok (.cont (tail,out))) Q (by intro x j m s;simp only [step_simps];exact ⟨x,rfl,j,m,s⟩))
  exact ⟨out,ran,h⟩

private theorem group_trees_return (k : Usize) (a lo target : U32) (digits : alloc.vec.Vec U32) (initial : ForestState)
    (width : 0<shake256.parallel.WIDTH.val) (ha : a.val ≤ 14) (startHeight : lo.val ≤ a.val) (lower : target.val ≤ lo.val)
    (hk : k.val ≤ 35) (count : digits.val.length=k.val) (selected : ∀ v∈digits.val,v.val<2^a.val)
    (jr : initial.1.val.length+k.val*229377 ≤ Usize.max) (mr : initial.2.1.val.length+k.val*490 ≤ Usize.max)
    (sr : initial.2.2.val+k.val*8028160 ≤ Usize.max) :
    shake.slh.parallel.sign_loop6 ⟨⟨0#usize,k⟩,shake256.parallel.WIDTH⟩ k a digits initial.1 initial.2.1 initial.2.2 target lo
      ⦃ out => out.1.val.length ≤ initial.1.val.length+k.val*229377 ∧
        out.2.1.val.length ≤ initial.2.1.val.length+k.val*490 ∧ out.2.2.val ≤ initial.2.2.val+k.val*8028160 ⦄ := by
  unfold shake.slh.parallel.sign_loop6
  let Iter := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
  apply loop.spec_decr_nat (measure := fun q : Iter × ForestState => k.val-q.1.iter.start.val)
    (inv := fun q => q.1.iter.end=k ∧ q.1.step_by=shake256.parallel.WIDTH ∧ q.1.iter.start.val ≤ k.val ∧
      q.2.1.val.length ≤ initial.1.val.length+q.1.iter.start.val*229377 ∧
      q.2.2.1.val.length ≤ initial.2.1.val.length+q.1.iter.start.val*490 ∧ q.2.2.2.val ≤ initial.2.2.val+q.1.iter.start.val*8028160)
  · rintro ⟨it,js,ms,slot⟩ ⟨ends,stepEq,limit,jb,mb,sb⟩
    dsimp only at ends stepEq limit jb mb sb ⊢
    unfold shake.slh.parallel.sign_loop6.body
    obtain ⟨⟨_,tail⟩,read,info,last,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it (by rwa [stepEq]))
    rw [read,bind_ok]
    by_cases live : it.iter.start.val < it.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag,lift,bind_ok]
      rw [ends] at live
      step with UScalar.sub_spec (x:=k) (y:=it.iter.start) live.le as ⟨rem,diff⟩
      let active := core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH
      have activeBound : active.val ≤ rem.val := by
        change (if shake256.parallel.WIDTH<rem then _ else rem).val ≤ _;split <;> scalar_tac
      step with U32.ShiftLeft_spec 1#u32 lo (by omega) as ⟨weight,_,_⟩
      step with alloc.vec.Vec.push_spec js _ (by omega) as ⟨jobs,push⟩
      have jsz : jobs.val.length=js.val.length+1 := by simp [push]
      step with group_heights_return it.iter.start active a lo target digits (jobs,ms,slot) ha startHeight lower
        (by omega) (by omega) selected (by dsimp only;omega) (by dsimp only;omega) (by dsimp only;omega)
        as ⟨out,rows,size,bj,bm,bs⟩
      rw [ends,stepEq] at inc
      have grows : it.iter.start.val < tail.iter.start.val := by rw [inc];omega
      have bounded : tail.iter.start.val ≤ k.val := by rw [inc];exact Nat.min_le_right ..
      exact ⟨last.trans ends,stride.trans stepEq,bounded,by omega,by omega,by omega,by omega⟩
    · simp only [ite_eq_right live] at info
      obtain ⟨tag,_⟩ := info
      simp only [tag,step_simps]
      have eq : it.iter.start.val=k.val := by rw [ends] at live;omega
      exact ⟨eq ▸ jb,eq ▸ mb,eq ▸ sb⟩
  · simp

theorem forest_vertical {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    (enabled : shake.batch.available N=ok true) (other : shake256.parallel.WIDTH≠8#usize)
    (width : 0<shake256.parallel.WIDTH.val) : ForestReturns N := by
  intro threads last stride slots jobs layers digits ms
  dsimp only
  intro count selected budget stepSize
  let p := stagedParams specialization.p
  let k := UScalar.cast .Usize p.k
  let target := if p.a≥10#u32 then 9#u32 else if p.a≥9#u32 then 8#u32 else p.a
  let lo := core.cmp.impls.OrdU32.min p.a target
  have ha : p.a.val ≤ 14 := pn.valid.a_le
  have hk : k.val ≤ 35 := by simpa [k,p,stagedParams] using pn.valid.k_le
  have bound : target.val ≤ p.a.val := by unfold target;split <;> (try split) <;> scalar_tac
  have eq : lo.val=target.val := by change (if target<p.a then target else p.a).val=target.val;split <;> scalar_tac
  have choice : (if p.a≥10#u32 then ok 9#u32 else if p.a≥9#u32 then ok 8#u32 else ok p.a)=ok target := by
    unfold target;split <;> (try split) <;> rfl
  have plat : 2^32-1 ≤ Usize.max := by agrind
  let s : ForestState := (jobs,alloc.vec.Vec.new _,0#usize)
  obtain ⟨⟨out,rows,size⟩,ran,_⟩ := _root_.slhdsa.spec_imp_exists
    (group_trees_return k p.a lo target digits s width ha (eq ▸ bound) eq.ge hk (by simpa [k,p] using count)
      selected (by dsimp only [s];omega) (by simp [s,alloc.vec.Vec.new];omega) (by simp [s];omega))
  dsimp only [s,lo,k,p] at ran
  dsimp only [p] at choice
  have nonzero : shake256.parallel.WIDTH.val≠0 := Nat.ne_of_gt width
  unfold WorkerSetup.prepareForest
  simp only [enabled,bind_ok,ite_true,other,ite_false,lift,choice,
    core.iter.traits.iterator.Iterator.step_by.trait_default,core.iter.traits.iterator.Iterator.step_by.default,
    nonzero,ran,uncurry]
  exact ⟨_,rfl⟩

/-- All CPU policies construct their actual queues. Only the standard-library
CPU-count query, sorter and synchronization constructors need return contracts. -/
theorem setup_returns {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    {threads : Usize} (query : pool.available_threads=ok threads) (sorter : SortReturns N)
    (constructors : ConstructorsReturn N) : SetupReturns (N:=N) := by
  by_cases eight : shake256.parallel.WIDTH=8#usize
  · exact setup_eight pn eight query sorter constructors
  apply setup_of_planner pn sorter constructors (planner_of_forest pn query ?_)
  have width : 0<shake256.parallel.WIDTH.val := by decide +kernel
  have probe := _root_.slhdsa.RawFors.mode_for_host _root_.slhdsa.WorkerCrypto.rootHost specialization.p pn
  change shake.batch.available N=ok _ at probe
  cases tag : decide ((_root_.slhdsa.RawFors.modeFor _root_.slhdsa.WorkerCrypto.rootHost).policy ≠ .scalar) with
  | false => exact forest_without_batch pn (tag ▸ probe)
  | true => exact forest_vertical pn (tag ▸ probe) eight width
