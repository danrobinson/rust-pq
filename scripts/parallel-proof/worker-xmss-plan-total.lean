/-- Bound each remaining tree height by 512 emitted chunks. The invariant
reserves the space needed by the heights that have yet to be visited. -/
theorem xmss_heights_return (j : Usize) (leaf height target : U32)
    (initial : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (initialMeta : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (start : Usize)
    (small : height.val ≤ 9) (digit : leaf.val<512)
    (jobsRoom : initial.val.length+height.val*512 ≤ Usize.max)
    (slotsRoom : start.val+height.val*512 ≤ Usize.max)
    (metaRoom : initialMeta.val.length+height.val ≤ Usize.max) :
    shake.slh.parallel.sign_loop1_loop0 ⟨0#u32,height⟩ initial target initialMeta start j leaf
      ⦃ out => out.1.val.length ≤ initial.val.length+height.val*512 ∧
        out.2.1.val.length ≤ initialMeta.val.length+height.val ∧ out.2.2.val ≤ start.val+height.val*512 ⦄ := by
  unfold shake.slh.parallel.sign_loop1_loop0
  let State := core.ops.range.Range U32 × alloc.vec.Vec shake.slh.parallel.WorkItem ×
    alloc.vec.Vec shake.slh.parallel.XmssAuthMeta × Usize
  apply loop.spec_decr_nat (measure := fun q : State => height.val-q.1.start.val)
    (inv := fun q => q.1.end=height ∧ q.1.start.val ≤ height.val ∧
      q.2.1.val.length ≤ initial.val.length+q.1.start.val*512 ∧
      q.2.2.1.val.length ≤ initialMeta.val.length+q.1.start.val ∧ q.2.2.2.val ≤ start.val+q.1.start.val*512)
  · rintro ⟨it,jobs,ms,slot⟩ ⟨ends,upto,jsBound,msBound,slotBound⟩
    simp only at ends upto jsBound msBound slotBound ⊢
    unfold shake.slh.parallel.sign_loop1_loop0.body
    by_cases more : it.start.val<height.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [ends]) as ⟨_,tail,item,inc,last⟩
      simp only [item,lift,bind_ok]
      step with U32.ShiftRight_spec leaf it.start (by omega) as ⟨hi,shifted,_⟩
      let split := core.num.U32.saturating_sub it.start target
      have sl : split.val ≤ it.start.val := by
        change (0 ⊔ (it.start.val-target.val))%2^32 ≤ _
        exact (Nat.mod_le _ _).trans (by omega)
      step with UScalar.sub_spec (x:=it.start) (y:=split) sl as ⟨sub,diff⟩
      have plat := System.Platform.le_numBits
      step with Usize.ShiftLeft_spec 1#usize split (by omega) as ⟨count,shift,_⟩
      have powBound : 2^split.val ≤ 512 := Nat.pow_le_pow_right (by decide : 0<2) (show split.val ≤ 9 by omega)
      have c : count.val ≤ 512 := by
        rw [shift]; change (1 <<< split.val) % _ ≤ 512
        rw [Nat.one_shiftLeft];exact (Nat.mod_le _ _).trans powBound
      step with UScalar.add_spec (x:=slot) (y:=count) (by rw [UScalar.max_USize_eq];omega) as ⟨next,added⟩
      step with alloc.vec.Vec.push_spec ms _ (by omega) as ⟨newMeta,push⟩
      step with U32.ShiftLeft_spec 256#u32 sub (by omega) as ⟨weight,_,_⟩
      have hiSmall : hi.val<512 := by rw [shifted,Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt digit
      have rootSmall : (hi ^^^ 1#u32).val<512 := by
        rw [UScalar.val_xor];exact Nat.xor_lt_two_pow (n:=9) hiSmall (by decide)
      have bound := Nat.mul_le_mul rootSmall.le powBound
      step with WorkerSetup.chunk_queue j (hi ^^^ 1#u32) split sub weight slot count jobs
        (by omega) (by omega) (by omega) (by omega) as ⟨out,appended⟩
      have outLen : out.val.length=jobs.val.length+count.val := by simp [appended]
      have metaLen : newMeta.val.length=ms.val.length+1 := by simp [push]
      exact ⟨last.trans ends,by omega,by omega,by omega,by omega,by omega⟩
    · step with core.iter.range.IteratorRange.next_U32_none_spec it (by rw [ends];omega) as ⟨_,_,item,_⟩
      simp only [item,step_simps]
      have eq : it.start.val=height.val := by omega
      exact ⟨eq ▸ jsBound,eq ▸ msBound,eq ▸ slotBound⟩
  · simp

/-- The slice iterator visits every layer and returns a bounded XMSS queue,
metadata vector and slot count for any legal layer indices. -/
theorem xmss_plan_returns (layers : alloc.vec.Vec (address.Adrs × U32)) (height target : U32)
    (cap : Usize) (small : height.val ≤ 9) (count : layers.val.length ≤ 22)
    (digits : ∀ i (inside : i<layers.val.length),layers.val[i].2.val<512) :
    shake.slh.parallel.sign_loop1 ⟨⟨layers.deref,0⟩,0#usize⟩ height
      (alloc.vec.Vec.new _) target (alloc.vec.Vec.with_capacity _ cap) 0#usize
      ⦃ out => out.1.val.length ≤ layers.val.length*4608 ∧
        out.2.1.val.length ≤ layers.val.length*9 ∧ out.2.2.val ≤ layers.val.length*4608 ⦄ := by
  unfold shake.slh.parallel.sign_loop1
  let E := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (address.Adrs × U32))
  let State := E × alloc.vec.Vec shake.slh.parallel.WorkItem × alloc.vec.Vec shake.slh.parallel.XmssAuthMeta × Usize
  apply loop.spec_decr_nat (measure := fun q : State => layers.val.length-q.1.iter.i)
    (inv := fun q => q.1.iter.slice=layers.deref ∧ q.1.count.val=q.1.iter.i ∧
      q.1.iter.i ≤ layers.val.length ∧ q.2.1.val.length ≤ q.1.iter.i*4608 ∧
      q.2.2.1.val.length ≤ q.1.iter.i*9 ∧ q.2.2.2.val ≤ q.1.iter.i*4608)
  · rintro ⟨⟨⟨xs,i⟩,j⟩,jobs,ms,start⟩ ⟨sliceEq,jEq,iBound,jsBound,msBound,slotBound⟩
    dsimp only at sliceEq jEq iBound jsBound msBound slotBound ⊢
    subst xs
    unfold shake.slh.parallel.sign_loop1.body core.iter.adapters.enumerate.IteratorEnumerate.next
    dsimp only [core.iter.traits.iterator.IteratorSliceIter,core.slice.iter.IteratorSliceIter.next]
    by_cases inside : i<layers.val.length
    · have live : i<layers.deref.len := by simpa [alloc.vec.Vec.deref,Slice.len_val,Slice.length] using inside
      simp only [dite_eq_left live,bind_ok]
      have platform : 2^32-1 ≤ Usize.max := by agrind
      step with UScalar.add_spec (x:=j) (y:=1#usize) (by rw [UScalar.max_USize_eq];scalar_tac) as ⟨idx,inc⟩
      obtain ⟨adr,idxLeaf,row⟩ : ∃ adr idxLeaf,layers.val[i]=(adr,idxLeaf) := ⟨_,_,(Prod.eta _).symm⟩
      have got : layers.deref[i]'live=(adr,idxLeaf) := by
        simp only [getElem,alloc.vec.Vec.deref,Slice.from,Slice.val]
        simpa only [Data.ListN.ListN.from_to_inverse,List.get_eq_getElem] using row
      have digit := digits i inside
      rw [row] at digit
      simp only [got]
      step with xmss_heights_return j idxLeaf height target jobs ms start small digit
        (by omega) (by omega) (by omega) as ⟨newJobs,newMeta,newSize,bj,bm,bs⟩
      exact ⟨by scalar_tac,by omega,by omega,by omega,by omega,by omega⟩
    · have ended : ¬i<layers.deref.len := by simpa [alloc.vec.Vec.deref,Slice.len_val,Slice.length] using inside
      simp only [dite_eq_right ended,bind_ok,step_simps]
      have eq : i=layers.val.length := by omega
      exact ⟨eq ▸ jsBound,eq ▸ msBound,eq ▸ slotBound⟩
  · simp [alloc.vec.Vec.new,alloc.vec.Vec.with_capacity]

theorem xmss_prefix_returns {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    (tree : U64) (leaf : U32) (bound : leaf.val<2^specialization.p.hp.val) (target : U32) :
    let p := stagedParams specialization.p
    let d := UScalar.cast .Usize p.d
    let hp := UScalar.cast .Usize p.hp
    let last := core.num.Usize.saturating_sub d 1#usize
    ∃ layers cap jobs ms slots initial,
      shake.slh.parallel.sign_loop0 ⟨0#u32,p.d⟩ p.hp tree leaf (alloc.vec.Vec.with_capacity _ d)=ok layers ∧
      d*hp=ok cap ∧
      shake.slh.parallel.sign_loop1 ⟨⟨layers.deref,0⟩,0#usize⟩ p.hp (alloc.vec.Vec.new _) target
        (alloc.vec.Vec.with_capacity _ cap) 0#usize=ok (jobs,ms,slots) ∧
      shake.slh.parallel.sign_loop2 ⟨0#usize,last⟩ jobs=ok initial ∧ initial.val.length ≤ 22*4608+22 := by
  dsimp only
  let p := stagedParams specialization.p
  let d := UScalar.cast .Usize p.d
  let hp := UScalar.cast .Usize p.hp
  let last := core.num.Usize.saturating_sub d 1#usize
  have h : p.hp.val ≤ 9 := pn.valid.hp_le
  have n : p.d.val ≤ 22 := pn.valid.d_le
  have nd : d.val ≤ 22 := by simpa [d] using n
  have nh : hp.val ≤ 9 := by simpa [hp] using h
  have prod := Nat.mul_le_mul nd nh
  have platform : 2^32-1 ≤ Usize.max := by agrind
  obtain ⟨cap,mul,_⟩ := _root_.slhdsa.spec_imp_exists (UScalar.mul_spec (x:=d) (y:=hp)
    (by rw [UScalar.max_USize_eq];omega))
  obtain ⟨layers,generate,tab⟩ := WorkerSetup.layer_table p h tree leaf d
  have len : layers.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  have digits (i : Nat) (inside : i<layers.val.length) : layers.val[i].2.val<512 := by
    have pick := congrArg Prod.snd (tab.2 i (by omega))
    have eq : layers.val[i].2.val=(_root_.ParallelSigning.loc p.hp.val tree.val leaf.val i).2 := by
      simpa [nativeLayers,getElem!_pos,inside] using pick
    rw [eq]
    exact (_root_.slhdsa.ParallelRawChunks.leaf_bounded _ _ _ _ bound).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) h)
  obtain ⟨⟨jobs,ms,slots⟩,nodes,jsBound,_⟩ := _root_.slhdsa.spec_imp_exists
    (xmss_plan_returns layers p.hp target cap h (by omega) digits)
  have lastBound : last.val ≤ 22 := by
    change (0 ⊔ (d.val-1))%2^System.Platform.numBits ≤ 22
    exact (Nat.mod_le _ _).trans (by omega)
  obtain ⟨initial,leaves,appended⟩ := _root_.slhdsa.spec_imp_exists
    (WorkerSetup.leaf_queue last jobs (by dsimp only at jsBound;omega))
  refine ⟨layers,cap,jobs,ms,slots,initial,generate,mul,nodes,leaves,?_⟩
  simp only [appended,List.length_append,List.length_map,List.length_range']
  dsimp only at jsBound
  omega

/-- Remaining planner termination contract at entry to FORS, after digest
decoding and both XMSS queues have been constructed. -/
def ForestReturns (N : Usize) := ∀ (threads last stride slots : Usize) (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (layers : alloc.vec.Vec (address.Adrs × U32)) (digits : alloc.vec.Vec U32) (ms : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta),
    let p := stagedParams specialization.p
    digits.val.length=p.k.val → (∀ x∈digits.val,x.val<2^p.a.val) →
    jobs.val.length ≤ 22*4608+22 → stride.val=1+p.a.val →
    ∃ entry, WorkerSetup.prepareForest N p threads (UScalar.cast .Usize p.d) (UScalar.cast .Usize p.hp)
      (UScalar.cast .Usize p.k) last stride slots jobs layers digits ms=ok entry

theorem planner_of_forest {N : Usize} (pn : _root_.slhdsa.PN specialization.p N)
    {threads : Usize} (query : pool.available_threads=ok threads) (forest : ForestReturns N) :
    PlannerReturns N := by
  intro md t l dim _ leafBound
  let p := stagedParams specialization.p
  by_cases few : threads<2#usize
  · exact ⟨none,by simp only [WorkerSetup.prepare,WorkerSetup.throughSetup,query,few,ite_true,bind_ok]⟩
  have hpos : p.hp≠0#u32 := by have h : 0<p.hp.val := pn.valid.hp_pos; scalar_tac
  let target : U32 := if p.hp≥6#u32 then 3#u32 else 2#u32
  have chooseTarget : (if p.hp≥6#u32 then ok 3#u32 else ok 2#u32)=ok target := by simp [target,apply_ite ok]
  obtain ⟨layers,cap,jobs,ms,slots,initial,generate,mul,nodes,leaves,budget⟩ :=
    xmss_prefix_returns pn t l leafBound target
  have aMax : p.a.val ≤ 14 := pn.valid.a_le
  have aPos : 1 ≤ p.a.val := pn.valid.a_pos
  have bits : p.k.val*p.a.val ≤ 8*md.length := by change md.length=(p.k.val*p.a.val+7)/8 at dim;omega
  obtain ⟨digits,read,_,size,values⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.base_2b_spec md p.a (UScalar.cast .Usize p.k) (by omega) (by simpa using bits))
  let a := UScalar.cast .Usize p.a
  have aRoom : a.val+1 ≤ UScalar.max .Usize := by rw [UScalar.max_USize_eq]; simp [a];scalar_tac
  obtain ⟨stride,add,sv⟩ := _root_.slhdsa.spec_imp_exists (UScalar.add_spec (x:=a) (y:=1#usize) (by simpa using aRoom))
  let last := core.num.Usize.saturating_sub (UScalar.cast .Usize p.d) 1#usize
  obtain ⟨entry,ran⟩ := forest threads last stride slots initial layers digits ms
    (by simpa using size) values budget (by simpa [a,Nat.add_comm] using sv)
  refine ⟨entry,?_⟩
  change util.base_2b md p.a (UScalar.cast .Usize p.k)=ok digits at read
  dsimp only [a,p] at hpos chooseTarget read add
  unfold WorkerSetup.prepare WorkerSetup.throughSetup
  simp only [query,bind_ok,few,ite_false,hpos,lift,generate,read,chooseTarget,mul,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,nodes,leaves,add]
  simp only [uncurry,leaves,bind_ok]
  simpa only [WorkerSetup.prepareForest,lift,bind_ok] using ran
