private theorem groupHeight_tally (a j sub : U32) (choices : alloc.vec.Vec U32) (first active : Usize)
    (ha : a.val≤14) (hj : j.val<a.val) (lanes : active.val≤8) (s : ForestState) :
    Sends (fun k => groupHeight a choices sub first active j s k) (fun t => fieldCount t=fieldCount s+active.val) := by
  intro T finish out ran
  obtain ⟨js,ms,start⟩ := s
  unfold groupHeight at ran
  simp only [lift,bind_ok] at ran
  obtain ⟨split,delta,ran⟩ := WorkerSetup.split_normal _ _ _ ran
  obtain ⟨chunks,c,ran⟩ := WorkerSetup.split_normal _ _ _ ran
  have ⟨lower,sv⟩ := WorkerSetup.sub_value delta
  have cv := WorkerSetup.count_value j sub split chunks (by omega) sv c
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at ran
    obtain ⟨_,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨js1,put,ret⟩ := WorkerSetup.split_normal _ _ _ ran
    have wrote := count_single put
    have ac : (UScalar.cast .U8 active).val=active.val := by scalar_tac
    refine ⟨_,?_,ret⟩
    simp only [fieldCount,wrote,ticketSize,ac]
    omega
  · simp only [zero,ite_false] at ran
    obtain ⟨n,mul,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨next,add,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨ms1,rows,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨weight,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨js1,call,ret⟩ := WorkerSetup.split_normal _ _ _ ran
    have smallPow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j.val-sub.val≤14)
    have queue := batch_fors_chunks first active j sub weight start chunks js js1 (by rw [cv];omega) call
    refine ⟨_,?_,ret⟩
    simp only [fieldCount,count_batch queue lanes,WorkerSetup.group_lanes_length rows,
      WorkerSetup.add_value add,WorkerSetup.mul_value mul]
    push_cast
    ring

private abbrev GroupCountIterator := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)

private theorem count_steps {S : Type} (body : GroupCountIterator × S → Result (ControlFlow (GroupCountIterator × S) S))
    (action : {T : Type} → Usize → S → (S → Result T) → Result T)
    (source : ∀ it s, body (it,s) = (do
      let (o,next) ← core.iter.adapters.step_by.IteratorStepBy.next (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) it
      match o with | none => ok (done s) | some i => action i s (fun t => ok (cont (next,t)))))
    (size : Usize) (measure : S → Int) (rate : Nat)
    (cost : ∀ first : Usize,first.val<size.val → ∀ s, Sends (fun k => action first s k)
      (fun t => measure t=measure s+(min (size.val-first.val) LANES : Nat)*rate))
    (s out : S) (ran : loop body (⟨⟨0#usize,size⟩,shake256.parallel.WIDTH⟩,s)=ok out) :
    measure out=measure s+(size.val : Int)*rate := by
  apply WorkerSetup.loop_normal body (fun q => q.1.iter.end.val-q.1.iter.start.val)
    (fun q => q.1.iter.end=size ∧ q.1.step_by.val=LANES ∧ q.1.iter.start.val≤size.val ∧
      measure q.2=measure s+(q.1.iter.start.val : Int)*rate) _ _ _ _ _ ran
  · rintro ⟨it,st⟩ ⟨last,width,below,inv⟩ flow step
    dsimp only at last width below inv step ⊢
    rw [source] at step
    obtain ⟨⟨opt,next⟩,read,info,ends,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it (by omega))
    rw [read,bind_ok] at step
    by_cases live : it.iter.start.val < it.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag] at step
      obtain ⟨st1,delta,ret⟩ := cost it.iter.start (last ▸ live) st _ _ step
      cases Result.ok_injective ret
      dsimp only
      have atNext : next.iter.start.val=it.iter.start.val+min (size.val-it.iter.start.val) LANES := by
        rw [inc,last,width];omega
      rw [last] at live
      refine ⟨⟨ends.trans last,stride ▸ width,by omega,?_⟩,by rw [ends,last];omega⟩
      rw [delta,inv,atNext]
      push_cast
      ring
    · simp only [ite_eq_right live] at info
      simp only [info.1] at step
      cases Result.ok_injective step
      rw [last] at live
      rwa [show it.iter.start.val=size.val by omega] at inv
  · simp [show shake256.parallel.WIDTH.val=LANES from by decide +kernel]

private def lowPass {T : Type} (k : Usize) (lo : U32) (first : Usize) (jobs : Tickets) (f : Tickets → Result T) : Result T := do
  let rem ← k-first
  let active := core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH
  let weight ← (UScalar.cast .U32 active) <<< lo
  let js ← alloc.vec.Vec.push jobs ⟨weight,.ForsShakeLow (UScalar.cast .U16 first) (UScalar.cast .U8 active) (UScalar.cast .U8 lo)⟩
  f js

private theorem active_lanes {k first rem : Usize} (sub : k-first=ok rem) :
    (core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH).val=min (k.val-first.val) LANES := by
  obtain ⟨_,r⟩ := WorkerSetup.sub_value sub
  have dim : shake256.parallel.WIDTH.val=LANES := by decide +kernel
  change (if shake256.parallel.WIDTH<rem then _ else rem).val=_
  split <;> rename_i h <;> simp_all [UScalar.lt_equiv] <;> omega

private theorem lowPass_mass (size : Usize) (lo : U32) (small : lo.val≤14) (js out : Tickets)
    (ran : shake.slh.parallel.sign_loop3 ⟨⟨0#usize,size⟩,shake256.parallel.WIDTH⟩ size js lo=ok out) :
    (writeCount out.val : Int)=writeCount js.val+(size.val : Int)*(lo.val+1) := by
  unfold shake.slh.parallel.sign_loop3 at ran
  have whole := count_steps (fun (it,xs) => shake.slh.parallel.sign_loop3.body size lo it xs)
    (fun first st k => lowPass size lo first st k) (by intros;unfold shake.slh.parallel.sign_loop3.body lowPass;simp only [lift,bind_ok] <;> rfl) size (fun t => (writeCount t.val : Int)) (lo.val+1)
  suffices cost : _ by simpa using whole cost js out ran
  intro first live old T f value action
  unfold lowPass at action
  obtain ⟨rem,sub,action⟩ := WorkerSetup.split_normal _ _ _ action
  obtain ⟨weight,_,action⟩ := WorkerSetup.split_normal _ _ _ action
  obtain ⟨next,push,ret⟩ := WorkerSetup.split_normal _ _ _ action
  have ac := active_lanes sub
  have hc : (UScalar.cast .U8 lo).val=lo.val := by scalar_tac
  have wc : (UScalar.cast .U8 (core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH)).val=min (size.val-first.val) LANES := by
    have bounded : (core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH).val≤8 := by omega
    have := (show (UScalar.cast .U8 (core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH)).val=(core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH).val from by scalar_tac)
    omega
  refine ⟨_,?_,ret⟩
  simp [count_single push,ticketSize,hc,wc,mul_comm]

private theorem forestGroup_mass (size first : Usize) (a sub lo : U32) (choices : alloc.vec.Vec U32)
    (small : a.val≤14) (depth : lo.val≤a.val) (s : ForestState) :
    Sends (fun k => forestGroup size a choices sub lo first s k)
      (fun t => fieldCount t=fieldCount s+(min (size.val-first.val) LANES : Nat)*(a.val+1)) := by
  intro T finish result action
  obtain ⟨js,ms,start⟩ := s
  unfold forestGroup at action
  simp only [lift,bind_ok] at action
  obtain ⟨rem,subt,action⟩ := WorkerSetup.split_normal _ _ _ action
  obtain ⟨weight,_,action⟩ := WorkerSetup.split_normal _ _ _ action
  obtain ⟨js1,put,action⟩ := WorkerSetup.split_normal _ _ _ action
  obtain ⟨⟨jobs,ms1,last⟩,inner,ret⟩ := WorkerSetup.split_normal _ _ _ action
  let active := core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH
  have width : active.val=min (size.val-first.val) LANES := active_lanes subt
  have bounded : active.val≤8 := by omega
  have wc : (UScalar.cast .U8 active).val=active.val := by scalar_tac
  have hc : (UScalar.cast .U8 lo).val=lo.val := by scalar_tac
  have grew := count_single put
  change writeCount js1.val=writeCount js.val+((UScalar.cast .U8 lo).val+1)*(UScalar.cast .U8 active).val at grew
  rw [wc,hc] at grew
  unfold shake.slh.parallel.sign_loop6_loop0 at inner
  have delta := count_range (fun (it,old,rows,n) => shake.slh.parallel.sign_loop6_loop0.body a choices sub first active it old rows n)
    (fun j st f => groupHeight a choices sub first active j st f)
    (by rintro it ⟨old,rows,n⟩;exact groupHeight_source _ _ _ _ _ _ _ _ _) lo a depth fieldCount active.val
    (fun j hj st => groupHeight_tally a j sub choices first active small hj bounded st) (js1,ms,start) _ inner
  refine ⟨_,?_,ret⟩
  dsimp only
  rw [←width,delta]
  simp only [fieldCount,grew]
  push_cast
  ring

private theorem vertical_mass (size : Usize) (a sub lo : U32) (choices : alloc.vec.Vec U32)
    (small : a.val≤14) (depth : lo.val≤a.val) (s out : ForestState)
    (ran : shake.slh.parallel.sign_loop6 ⟨⟨0#usize,size⟩,shake256.parallel.WIDTH⟩ size a choices
      s.1 s.2.1 s.2.2 sub lo=ok out) : fieldCount out=fieldCount s+(size.val : Int)*(a.val+1) := by
  unfold shake.slh.parallel.sign_loop6 at ran
  have whole := count_steps (fun (it,js,ms,n) => shake.slh.parallel.sign_loop6.body size a choices sub lo it js ms n)
    (fun first st k => forestGroup size a choices sub lo first st k) (by rintro it ⟨js,ms,n⟩;rfl) size fieldCount (a.val+1)
  simpa using whole (fun first _ st => by intro T f v action; simpa using forestGroup_mass size first a sub lo choices small depth st f v action) s out ran
