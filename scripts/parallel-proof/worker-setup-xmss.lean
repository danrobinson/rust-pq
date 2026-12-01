namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result ControlFlow
open _root_.slhdsa.ParallelRawChunks (offset)
open _root_.slhdsa.ParallelXmssTicket (depth root)
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem split_normal {A B} (x : Result A) (f : A → Result B) (y : B)
    (h : (x >>= f) = ok y) : ∃ z, x = ok z ∧ f z = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | div => simp_all
  | vis eff k => cases eff with | fail e => simp_all

theorem loop_normal {S T : Type} (body : S → Result (ControlFlow S T))
    (m : S → Nat) (inv : S → Prop) (post : T → Prop)
    (step : ∀ s, inv s → ∀ flow, body s = ok flow →
      match flow with | .done out => post out | .cont next => inv next ∧ m next < m s)
    (s : S) (hs : inv s) (out : T) (returns : loop body s = ok out) : post out := by
  unfold loop at returns
  obtain ⟨flow,action,cont⟩ := split_normal _ _ _ returns
  have next := step s hs flow action
  cases flow with
  | done t => exact Result.ok_injective cont ▸ next
  | cont t => exact loop_normal body m inv post step t next.1 out cont
termination_by m s

theorem push_normal {T : Type} (xs : alloc.vec.Vec T) (t : T) (ys : alloc.vec.Vec T)
    (ran : alloc.vec.Vec.push xs t = ok ys) : ys.val = xs.val ++ [t] := by
  unfold alloc.vec.Vec.push at ran
  dsimp only at ran
  split at ran
  · cases Result.ok_injective ran
    simp
  · simp at ran

local instance : Inhabited shake.slh.parallel.XmssAuthMeta :=
  ⟨⟨0#usize,0#u32,0#u32,0#u32⟩⟩

def XmssLayout (layers : alloc.vec.Vec (address.Adrs × U32)) (w q : Nat)
    (ms : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (next : Usize) : Prop :=
  ms.val.length=q ∧ next.val=offset w q ∧
  ∀ i<q, ∃ li, layers.val[i/w]? = some li ∧
    let recd := ms.val[i]!
    recd.slot_start.val = offset w i ∧ recd.split.val = depth w (i%w) ∧
    recd.root_idx.val = root li.2.val (i%w) ∧ recd.height.val = i%w

private theorem offset_succ (w q : Nat) : offset w (q+1)=offset w q+2^depth w (q%w) := by
  simp [_root_.slhdsa.ParallelRawChunks.offset,_root_.slhdsa.ParallelRawChunks.slots,
    List.range_succ,_root_.slhdsa.ParallelRawChunks.group]

private theorem append_meta {layers w q} {old new : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta}
    (cur next : Usize) (m : shake.slh.parallel.XmssAuthMeta) (li : address.Adrs × U32)
    (prefixOk : XmssLayout layers w q old cur)
    (push : new.val = old.val ++ [m]) (size : next.val = cur.val+2^depth w (q%w))
    (lookup : layers.val[q/w]? = some li) (start : m.slot_start=cur)
    (splitV : m.split.val=depth w (q%w)) (indexV : m.root_idx.val=root li.2.val (q%w))
    (heightV : m.height.val=q%w) : XmssLayout layers w (q+1) new next := by
  obtain ⟨len,whereAt,older⟩ := prefixOk
  refine ⟨by simp [push,len],by rw [size,whereAt,offset_succ],?_⟩
  intro i hi
  by_cases early : i<q
  · rw [push,List.getElem!_append_left _ _ _ (by omega)]
    exact older i early
  · have eq : i=q := by omega
    subst i
    refine ⟨li,lookup,?_⟩
    have cell : new.val[q]! = m := by rw [push,←len];simp
    simpa only [cell,start,whereAt,true_and] using And.intro splitV (And.intro indexV heightV)

theorem add_value {ty} {a b r : UScalar ty} (ran : a+b=ok r) : r.val=a.val+b.val := by
  have valid := UScalar.add_equiv a b
  rw [ran] at valid
  exact valid.2.1

/-- Ordered origin of every group of XMSS work items. Each node in this
history holds the actual chunk-loop call made by the production planner. -/
inductive XmssEmitted (layers : alloc.vec.Vec (address.Adrs × U32)) (w : Nat) :
    Nat → alloc.vec.Vec shake.slh.parallel.WorkItem → Prop
  | nil : XmssEmitted layers w 0 (alloc.vec.Vec.new _)
  | row {q js} (earlier : XmssEmitted layers w q js) (j : Usize) (row : address.Adrs × U32)
      (h r sp z weight : U32) (start count : Usize)
      (out : alloc.vec.Vec shake.slh.parallel.WorkItem) (lookup : layers.val[j.val]? = some row)
      (layer : q/w=j.val) (level : q%w=h.val) (rootIdx : r.val=root row.2.val h.val)
      (split : sp.val=depth w h.val) (sub : z.val=h.val-sp.val)
      (whereAt : start.val=offset w q) (amount : count.val=2^(depth w h.val))
      (run : shake.slh.parallel.sign_loop1_loop0_loop0 ⟨0#usize,count⟩ js j r sp z start weight=ok out) :
      XmssEmitted layers w (q+1) out

private theorem height_loop (layers : alloc.vec.Vec (address.Adrs × U32)) (w goal : U32)
    (small : w.val ≤ 9) (target : goal.val = _root_.slhdsa.ParallelXmssTicket.target w.val)
    (j : Usize) (row : address.Adrs × U32) (lookup : layers.val[j.val]? = some row)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (old : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (cur : Usize)
    (initial : XmssLayout layers w.val (j.val*w.val) old cur)
    (sent : XmssEmitted layers w.val (j.val*w.val) jobs)
    (out : alloc.vec.Vec shake.slh.parallel.WorkItem × alloc.vec.Vec shake.slh.parallel.XmssAuthMeta × Usize)
    (returns : shake.slh.parallel.sign_loop1_loop0 ⟨0#u32,w⟩ jobs goal old cur j row.2 = ok out) :
    XmssLayout layers w.val ((j.val+1)*w.val) out.2.1 out.2.2 ∧ XmssEmitted layers w.val ((j.val+1)*w.val) out.1 := by
  unfold shake.slh.parallel.sign_loop1_loop0 at returns
  let State := core.ops.range.Range U32 × alloc.vec.Vec shake.slh.parallel.WorkItem ×
    alloc.vec.Vec shake.slh.parallel.XmssAuthMeta × Usize
  apply loop_normal _ (fun s : State => w.val-s.1.start.val)
    (fun s => s.1.end=w ∧ s.1.start.val ≤ w.val ∧
      XmssLayout layers w.val (j.val*w.val+s.1.start.val) s.2.2.1 s.2.2.2 ∧
      XmssEmitted layers w.val (j.val*w.val+s.1.start.val) s.2.1) _ _ _ _ _ returns
  · rintro ⟨it,js,ms,start⟩ ⟨same,upto,prev,issued⟩ flow ran
    simp only at same upto prev issued ran ⊢
    unfold shake.slh.parallel.sign_loop1_loop0.body at ran
    by_cases more : it.start.val<w.val
    · obtain ⟨⟨_,it1⟩,nxt,tag,inc,ends⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [same]))
      rw [nxt,bind_ok] at ran
      simp only [tag,lift,bind_ok] at ran
      let sv := core.num.U32.saturating_sub it.start goal
      have splitEq : sv.val = depth w.val it.start.val := by
        change (0 ⊔ (it.start.val-goal.val)) % 2^32 = _
        rw [Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by omega),target];rfl
      have splitSmall : sv.val ≤ 9 := by rw [splitEq];unfold depth;omega
      obtain ⟨hi,shifted,hv,_⟩ := _root_.slhdsa.spec_imp_exists
        (U32.ShiftRight_spec row.2 it.start (by omega))
      have platform := System.Platform.le_numBits
      obtain ⟨chunks,chunkRun,cv,_⟩ := _root_.slhdsa.spec_imp_exists
        (Usize.ShiftLeft_spec 1#usize sv (by omega))
      have cv' : chunks.val=2^depth w.val it.start.val := by
        rw [cv,Usize.size,Usize.numBits]
        change (1 <<< sv.val) % (2^System.Platform.numBits) = _
        rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt,splitEq]
        have bound := Nat.pow_le_pow_right (by decide : 0<2) splitSmall
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      obtain ⟨actualHi,realHi,ran⟩ := split_normal _ _ _ ran
      have matchHi : actualHi=hi := Result.ok_injective (realHi.symm.trans shifted)
      subst actualHi
      obtain ⟨sub,subtracted,ran⟩ := split_normal _ _ _ ran
      obtain ⟨actualCount,realCount,ran⟩ := split_normal _ _ _ ran
      have matchCount : actualCount=chunks := Result.ok_injective (realCount.symm.trans chunkRun)
      subst actualCount
      obtain ⟨next,added,ran⟩ := split_normal _ _ _ ran
      obtain ⟨ms1,push,ran⟩ := split_normal _ _ _ ran
      obtain ⟨weight,_,ran⟩ := split_normal _ _ _ ran
      obtain ⟨js1,childRun,ran⟩ := split_normal _ _ _ ran
      cases Result.ok_injective ran
      have qDiv : (j.val*w.val+it.start.val)/w.val=j.val := by
        simp [Nat.add_comm (j.val*w.val) _,Nat.add_mul_div_right _ _ (by omega : 0<w.val),
          Nat.div_eq_of_lt more]
      have qMod : (j.val*w.val+it.start.val)%w.val=it.start.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt more]
      have rootEq : (hi ^^^ 1#u32).val=root row.2.val it.start.val := by
        simp [root,UScalar.val_xor,hv,Nat.shiftRight_eq_div_pow]
      dsimp only
      refine ⟨⟨ends.trans same,by omega,?_⟩,by omega⟩
      simp only [inc,←Nat.add_assoc]
      constructor
      · exact append_meta start next _ row prev (push_normal _ _ _ push)
          (by rw [add_value added,cv',qMod]) (by rw [qDiv];exact lookup) rfl
          (by rw [qMod];exact splitEq) (by rw [qMod];exact rootEq) (by rw [qMod])
      · have sdiff := UScalar.sub_equiv it.start sv
        rw [subtracted] at sdiff
        have whereAt := prev.2.1
        exact .row issued j row it.start _ sv sub weight start chunks js1 lookup qDiv qMod rootEq splitEq
          (by have := sdiff.2.1;omega) whereAt cv' childRun
    · obtain ⟨⟨_,_⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_none_spec it (by rw [same];omega))
      rw [nxt,bind_ok] at ran
      simp only [tag] at ran
      cases Result.ok_injective ran
      simpa [Nat.succ_mul,show it.start.val=w.val by omega] using And.intro prev issued
  · exact ⟨rfl,by simp,by simpa using initial,by simpa using sent⟩

set_option maxHeartbeats 150000

/-- Complete layer-major metadata, including the root index, for all successful
runs of the production XMSS queue builder. The hash-selected leaf of every
layer may vary independently. -/
theorem xmss_plan_emitted (layers : alloc.vec.Vec (address.Adrs × U32)) (w target : U32) (small : w.val ≤ 9)
    (choice : target.val = _root_.slhdsa.ParallelXmssTicket.target w.val) (cap : Usize)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (ms : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (slots : Usize)
    (ran : shake.slh.parallel.sign_loop1 ⟨⟨layers.deref,0⟩,0#usize⟩ w
      (alloc.vec.Vec.new _) target (alloc.vec.Vec.with_capacity _ cap) 0#usize = ok (jobs,ms,slots)) :
    XmssLayout layers w.val (layers.val.length*w.val) ms slots ∧ XmssEmitted layers w.val (layers.val.length*w.val) jobs := by
  unfold shake.slh.parallel.sign_loop1 at ran
  let E := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (address.Adrs × U32))
  let S := E × alloc.vec.Vec shake.slh.parallel.WorkItem × alloc.vec.Vec shake.slh.parallel.XmssAuthMeta × Usize
  apply loop_normal _ (fun s : S => layers.val.length-s.1.iter.i)
    (fun s => s.1.iter.slice = layers.deref ∧ s.1.count.val = s.1.iter.i ∧
      s.1.iter.i ≤ layers.val.length ∧ XmssLayout layers w.val (s.1.iter.i*w.val) s.2.2.1 s.2.2.2 ∧
      XmssEmitted layers w.val (s.1.iter.i*w.val) s.2.1)
    (fun s => XmssLayout layers w.val (layers.val.length*w.val) s.2.1 s.2.2 ∧ XmssEmitted layers w.val (layers.val.length*w.val) s.1) _ _ _ _ ran
  · rintro ⟨⟨⟨xs,i⟩,count⟩,js,old,start⟩ ⟨sliceEq,countEq,bounded,prev,issued⟩ flow stepRun
    dsimp only at sliceEq countEq bounded prev issued ⊢
    subst xs
    unfold shake.slh.parallel.sign_loop1.body at stepRun
    obtain ⟨⟨opt,it1⟩,nxt,rest⟩ := split_normal _ _ _ stepRun
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at nxt
    dsimp only [core.iter.traits.iterator.IteratorSliceIter,core.slice.iter.IteratorSliceIter.next] at nxt
    by_cases inRange : i<layers.val.length
    · have fits : i<layers.deref.len := by simpa [Slice.len_val,alloc.vec.Vec.deref,Slice.length] using inRange
      simp only [dite_eq_left fits,bind_ok] at nxt
      obtain ⟨n,added,nxt⟩ := split_normal _ _ _ nxt
      cases Result.ok_injective nxt
      obtain ⟨⟨newJobs,newMs,newSize⟩,inner,ret⟩ := split_normal _ _ _ rest
      cases Result.ok_injective ret
      have pick : layers.val[count.val]? = some layers.val[i] := by rw [countEq];simp [inRange]
      simp only [alloc.vec.Vec.deref,Slice.from_val,List.get_eq_getElem] at inner
      have layout := height_loop layers w target small choice count layers.val[i] pick js old start
        (by simpa only [countEq] using prev) (by simpa only [countEq] using issued) _ inner
      have inc : n.val=i+1 := by rw [add_value added,countEq];rfl
      dsimp only
      exact ⟨⟨rfl,inc,by omega,by simpa only [countEq] using layout⟩,by omega⟩
    · have endOf : ¬i<layers.deref.len := by simpa [Slice.len_val,alloc.vec.Vec.deref,Slice.length] using inRange
      simp only [dite_eq_right endOf,bind_ok] at nxt
      cases Result.ok_injective nxt
      cases Result.ok_injective rest
      dsimp only
      exact (show i=layers.val.length by omega) ▸ And.intro prev issued
  · refine ⟨rfl,rfl,by simp,⟨?_,?_,?_⟩,by simpa only [Nat.zero_mul] using (XmssEmitted.nil (layers:=layers) (w:=w.val))⟩
    · simp [alloc.vec.Vec.with_capacity]
    · simp [offset,_root_.slhdsa.ParallelRawChunks.slots]
    · simp

theorem xmss_plan (layers : alloc.vec.Vec (address.Adrs × U32)) (w target : U32) (small : w.val ≤ 9)
    (choice : target.val = _root_.slhdsa.ParallelXmssTicket.target w.val) (cap : Usize)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (ms : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) (slots : Usize)
    (ran : shake.slh.parallel.sign_loop1 ⟨⟨layers.deref,0⟩,0#usize⟩ w
      (alloc.vec.Vec.new _) target (alloc.vec.Vec.with_capacity _ cap) 0#usize = ok (jobs,ms,slots)) :
    XmssLayout layers w.val (layers.val.length*w.val) ms slots := by
  exact (xmss_plan_emitted layers w target small choice cap jobs ms slots ran).1

theorem prepared_xmss (N : Usize) (p : params.Params) (small : p.hp.val≤9) (md : Slice U8)
    (tree : U64) (leaf : U32) (pol : Policy) (draft : Draft)
    (built : prepare N p md tree leaf = ok (some (pol,draft))) :
    XmssLayout draft.layers1 p.hp.val (p.d.val*p.hp.val) draft.xmss_meta1 draft.xmss_slot_count := by
  obtain ⟨cap,jobs,ran⟩ := prepared_xmss_call N p md tree leaf pol draft built
  have layers := (prepared_inputs p small md tree leaf pol draft built).1
  have length : draft.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using layers.1
  simpa only [length] using xmss_plan draft.layers1 p.hp (xmssGoal p) small (xmssGoal_value p) cap jobs _ _ ran

end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.xmss_plan
#print axioms NativeSigner.slhdsa.WorkerSetup.prepared_xmss
