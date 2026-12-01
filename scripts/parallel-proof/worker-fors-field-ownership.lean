namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ControlFlow ParallelWorkerHeap ParallelWorkerRuntime
noncomputable section
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A reducer FORS field has either a ticket at its real physical key or a
split metadata row for the same tree and authentication height. -/
def HasField (d : WorkerSetup.Draft) (s : WorkerSetup.ForestState) (t c : Nat) : Prop :=
  (∃ job∈s.1.val, (Key.forsDirect (t*d.fors_stride.val+c),positionField specialization.p d.fors_indices t c)∈positions d job) ∨
  ∃ m∈s.2.1.val,m.tree.val=t ∧ c=m.height.val+1

structure ForestExtends (s new : WorkerSetup.ForestState) : Prop where
  jobs : s.1.val <+: new.1.val
  records : s.2.1.val <+: new.2.1.val

private theorem ForestExtends.refl (s : WorkerSetup.ForestState) : ForestExtends s s := ⟨by simp,by simp⟩
private theorem ForestExtends.trans {a b c : WorkerSetup.ForestState} (h : ForestExtends a b) (k : ForestExtends b c) :
    ForestExtends a c := ⟨h.jobs.trans k.jobs,h.records.trans k.records⟩
private theorem ForestExtends.keep {d : WorkerSetup.Draft} {a b t c} (h : ForestExtends a b)
    (field : HasField d a t c) : HasField d b t c := by
  rcases field with ⟨job,member,owned⟩|⟨m,member,owned⟩
  · exact Or.inl ⟨job,h.jobs.subset member,owned⟩
  · exact Or.inr ⟨m,h.records.subset member,owned⟩
theorem wideHeight_field (draft : WorkerSetup.Draft) (sub t idx j : U32)
    (ha : specialization.p.a.val≤14) (hj : j.val<specialization.p.a.val)
    (small : draft.fors_indices.length≤35) (live : t.val<draft.fors_indices.length)
    (digit : idx=draft.fors_indices.val[t.val]!) (bounded : idx.val<2^specialization.p.a.val)
    (s : WorkerSetup.ForestState) :
    WorkerSetup.Sends (fun k => WorkerSetup.wideHeight specialization.p.a draft.fors_stride sub t idx j s k)
      (fun out => ForestExtends s out ∧ HasField draft out t.val (j.val+1)) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold WorkerSetup.wideHeight at returned
  obtain ⟨diff,d,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨base,b,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨high,h,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  simp only [lift,bind_ok] at returned
  obtain ⟨root,added,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  have rootEq := WorkerSetup.root_value draft.fors_indices specialization.p.a j t idx ha hj small live digit _ _ _ _ d b h added
  have room : (root.val+1)*2^j.val≤1048576 := by
    rw [rootEq]
    exact _root_.slhdsa.ParallelForsTicket.sibling_room _ _ _ _ ha hj small live (digit ▸ bounded)
  let split := core.num.U32.saturating_sub j sub
  have sv : split.val=j.val-sub.val := by
    change (0 ⊔ (j.val-sub.val)) % 2^32 = _
    rw [Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by omega)]
  try simp only [lift,bind_ok] at returned
  try simp only [←show split = core.num.U32.saturating_sub j sub from rfl] at returned
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    try simp only [lift,bind_ok] at returned
    obtain ⟨baseSlot,mul,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨first,inc,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    try simp only [lift,bind_ok] at returned
    obtain ⟨slot,sum,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    refine ⟨(js1,ms,start),⟨?_,?_⟩,returned⟩
    · exact ⟨by change js.val <+: js1.val; rw [WorkerSetup.push_normal _ _ _ push]; exact List.prefix_append ..,by simp⟩
    · left
      refine ⟨⟨weight,.ForsNodeDirect root j slot⟩,by simp [WorkerSetup.push_normal _ _ _ push],?_⟩
      simp only [positions,List.mem_singleton,positionField,Prod.mk.injEq,Key.forsDirect.injEq,NodePosition.fors.injEq]
      refine ⟨?_,rootEq.symm,True.intro⟩
      simp only [WorkerSetup.add_value sum,WorkerSetup.add_value inc,WorkerSetup.mul_value mul,U32.cast_Usize_val_eq]
      simp; omega
  · simp only [zero,ite_false] at returned
    obtain ⟨chunks,c,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨next,n,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨ms1,record,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,call,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have lower : sub.val<j.val := by
      by_contra bad; apply zero; apply UScalar.eq_of_val_eq; change split.val=0;omega
    have amount := WorkerSetup.count_value j sub split chunks (by omega) sv c
    have within : root.val*2^split.val+chunks.val≤2^32 := by
      have pow : 2^split.val≤2^j.val := Nat.pow_le_pow_right (by decide) (by omega)
      rw [amount,←sv,←Nat.succ_mul]
      exact (Nat.mul_le_mul_left _ pow).trans (room.trans (by decide))
    have appended := fors_chunks root split sub weight start chunks js js1 (by omega) within call
    refine ⟨(js1,ms1,next),⟨?_,?_⟩,returned⟩
    · constructor
      · change js.val <+: js1.val; rw [appended]; exact List.prefix_append ..
      · change ms.val <+: ms1.val; rw [WorkerSetup.push_normal _ _ _ record]; exact List.prefix_append ..
    · right
      exact ⟨⟨t,j,root,sub,start,chunks⟩,by simp [WorkerSetup.push_normal _ _ _ record],rfl,rfl⟩
theorem scalarHeight_field (draft : WorkerSetup.Draft) (sub t idx j : U32)
    (ha : specialization.p.a.val≤14) (hj : j.val<specialization.p.a.val)
    (small : draft.fors_indices.length≤35) (live : t.val<draft.fors_indices.length)
    (digit : idx=draft.fors_indices.val[t.val]!) (bounded : idx.val<2^specialization.p.a.val)
    (s : WorkerSetup.ForestState) :
    WorkerSetup.Sends (fun k => WorkerSetup.scalarHeight specialization.p.a draft.fors_stride sub t idx j s k)
      (fun out => ForestExtends s out ∧ HasField draft out t.val (j.val+1)) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold WorkerSetup.scalarHeight at returned
  obtain ⟨diff,d,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨base,b,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨high,h,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  simp only [lift,bind_ok] at returned
  obtain ⟨root,added,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  have rootEq := WorkerSetup.root_value draft.fors_indices specialization.p.a j t idx ha hj small live digit _ _ _ _ d b h added
  have room : (root.val+1)*2^j.val≤1048576 := by
    rw [rootEq]
    exact _root_.slhdsa.ParallelForsTicket.sibling_room _ _ _ _ ha hj small live (digit ▸ bounded)
  obtain ⟨split,delta,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  have sv := (WorkerSetup.sub_value delta).2
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    try simp only [lift,bind_ok] at returned
    obtain ⟨baseSlot,mul,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨first,inc,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    try simp only [lift,bind_ok] at returned
    obtain ⟨slot,sum,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    refine ⟨(js1,ms,start),⟨?_,?_⟩,returned⟩
    · exact ⟨by change js.val <+: js1.val; rw [WorkerSetup.push_normal _ _ _ push]; exact List.prefix_append ..,by simp⟩
    · left
      refine ⟨⟨weight,.ForsNodeDirect root j slot⟩,by simp [WorkerSetup.push_normal _ _ _ push],?_⟩
      simp only [positions,List.mem_singleton,positionField,Prod.mk.injEq,Key.forsDirect.injEq,NodePosition.fors.injEq]
      refine ⟨?_,rootEq.symm,True.intro⟩
      simp only [WorkerSetup.add_value sum,WorkerSetup.add_value inc,WorkerSetup.mul_value mul,U32.cast_Usize_val_eq]
      simp; omega
  · simp only [zero,ite_false] at returned
    obtain ⟨chunks,c,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨next,n,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨ms1,record,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,call,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have lower : sub.val<j.val := by
      by_contra bad; apply zero; apply UScalar.eq_of_val_eq; change split.val=0;omega
    have amount := WorkerSetup.count_value j sub split chunks (by omega) sv c
    have within : root.val*2^split.val+chunks.val≤2^32 := by
      have pow : 2^split.val≤2^j.val := Nat.pow_le_pow_right (by decide) (by omega)
      rw [amount,←sv,←Nat.succ_mul]
      exact (Nat.mul_le_mul_left _ pow).trans (room.trans (by decide))
    have appended := scalar_fors_chunks root split sub weight start chunks js js1 (by omega) within call
    refine ⟨(js1,ms1,next),⟨?_,?_⟩,returned⟩
    · constructor
      · change js.val <+: js1.val; rw [appended]; exact List.prefix_append ..
      · change ms.val <+: ms1.val; rw [WorkerSetup.push_normal _ _ _ record]; exact List.prefix_append ..
    · right
      exact ⟨⟨t,j,root,sub,start,chunks⟩,by simp [WorkerSetup.push_normal _ _ _ record],rfl,rfl⟩

/-- Normal return of an extracted range retains its predecessor and every
item certified during an iteration, indexed by the actual source counter. -/
private theorem range_fields_valid {S : Type}
    (body : core.ops.range.Range U32 × S → Result (ControlFlow (core.ops.range.Range U32 × S) S))
    (action : {T : Type} → U32 → S → (S → Result T) → Result T)
    (source : ∀ it s, body (it,s) = (do
      let (o,next) ← core.iter.range.IteratorRange.next core.iter.range.StepU32 it
      match o with | none => ok (done s) | some i => action i s (fun out => ok (cont (next,out)))))
    (lo hi : U32) (P : S → S → Prop) (F : Nat → S → Prop) (Good : S → Prop)
    (refl : ∀ s,P s s) (trans : ∀ {s q r},P s q → P q r → P s r)
    (keep : ∀ {s q i},P s q → F i s → F i q)
    (step : ∀ j : U32, j.val<hi.val → lo.val≤j.val → ∀ s, Good s →
      WorkerSetup.Sends (fun k => action j s k) (fun out => P s out ∧ Good out ∧ F j.val out))
    (s out : S) (initial : Good s) (ran : loop body (⟨lo,hi⟩,s)=ok out) : P s out ∧ Good out ∧ ∀ j,lo.val≤j → j<hi.val → F j out := by
  apply WorkerSetup.loop_normal body (fun q => hi.val-q.1.start.val)
    (fun q => q.1.end=hi ∧ lo.val≤q.1.start.val ∧ P s q.2 ∧ Good q.2 ∧ ∀ j,lo.val≤j → j<q.1.start.val → F j q.2) _ _ _ _ _ ran
  · rintro ⟨it,st⟩ ⟨ends,lower,previous,good,earlier⟩ flow result
    dsimp only at ends lower previous earlier ⊢
    rw [source] at result
    by_cases more : it.start.val<hi.val
    · obtain ⟨⟨_,next⟩,nxt,tag,inc,e⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [ends]))
      rw [nxt,bind_ok] at result
      simp only [tag] at result
      obtain ⟨s1,⟨ext,good1,new⟩,ret⟩ := step it.start more lower st good _ _ result
      cases Result.ok_injective ret
      refine ⟨⟨e.trans ends,by change lo.val≤next.start.val;omega,trans previous ext,good1,?_⟩,by dsimp only;omega⟩
      intro j above reached; change j<next.start.val at reached
      by_cases last : j=it.start.val
      · exact last ▸ new
      · exact keep ext (earlier _ above (by omega))
    · obtain ⟨⟨_,next⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_none_spec it (by rw [ends];omega))
      rw [nxt,bind_ok] at result; simp only [tag] at result
      cases Result.ok_injective result
      exact ⟨previous,good,fun j hj less => earlier j hj (by omega)⟩
  · exact ⟨rfl,Nat.le_refl _,refl _,initial,fun _ h k => (Nat.not_lt_of_ge h k).elim⟩

/-- Normal return of an extracted range retains its predecessor and every
item certified during an iteration, indexed by the actual source counter. -/
private theorem range_fields {S : Type}
    (body : core.ops.range.Range U32 × S → Result (ControlFlow (core.ops.range.Range U32 × S) S))
    (action : {T : Type} → U32 → S → (S → Result T) → Result T)
    (source : ∀ it s, body (it,s) = (do
      let (o,next) ← core.iter.range.IteratorRange.next core.iter.range.StepU32 it
      match o with | none => ok (done s) | some i => action i s (fun out => ok (cont (next,out)))))
    (lo hi : U32) (P : S → S → Prop) (F : Nat → S → Prop)
    (refl : ∀ s,P s s) (trans : ∀ {s q r},P s q → P q r → P s r)
    (keep : ∀ {s q i},P s q → F i s → F i q)
    (step : ∀ j : U32, j.val<hi.val → lo.val≤j.val → ∀ s,
      WorkerSetup.Sends (fun k => action j s k) (fun out => P s out ∧ F j.val out))
    (s out : S) (ran : loop body (⟨lo,hi⟩,s)=ok out) : P s out ∧ ∀ j,lo.val≤j → j<hi.val → F j out := by
  have stepWithProof (j : U32) (top : j.val<hi.val) (bot : lo.val≤j.val) (st : S) (_ : True) :
      WorkerSetup.Sends (fun k => action j st k) (fun out => P st out ∧ True ∧ F j.val out) := by
    intro T cont value returned
    obtain ⟨v,⟨frame,field⟩,tail⟩ := step j top bot st cont value returned
    exact ⟨v,⟨frame,True.intro,field⟩,tail⟩
  have complete := range_fields_valid body (@action) source lo hi P F (fun _ => True)
    refl trans keep stepWithProof s out True.intro ran
  exact ⟨complete.1,complete.2.2⟩

theorem scalarTree_fields (draft : WorkerSetup.Draft) (sub lo k : U32)
    (ha : specialization.p.a.val≤14)
    (size : k.val≤draft.fors_indices.length) (small : draft.fors_indices.length≤35)
    (digits : ∀ i<draft.fors_indices.length,draft.fors_indices.val[i]!.val<2^specialization.p.a.val)
    (s out : WorkerSetup.ForestState)
    (ran : shake.slh.parallel.sign_loop8 ⟨0#u32,k⟩ specialization.p.a draft.fors_indices s.1 draft.fors_stride
      s.2.1 s.2.2 sub lo = ok out) : ForestExtends s out ∧ ∀ t<k.val,∀ c≤specialization.p.a.val,HasField draft out t c := by
  unfold shake.slh.parallel.sign_loop8 at ran
  have run := range_fields _ (fun t st f => WorkerSetup.scalarTree specialization.p.a draft.fors_indices draft.fors_stride sub lo t st f)
    (fun it ⟨js,ms,start⟩ => WorkerSetup.scalarTree_source _ _ _ _ _ _ _ _ _)
    0#u32 k ForestExtends (fun t st => ∀ c≤specialization.p.a.val,HasField draft st t c) ForestExtends.refl
    ForestExtends.trans (fun ext rows c hc => ext.keep (rows c hc)) ?_ s out ran
  · exact ⟨run.1,fun t ht => run.2 t (Nat.zero_le _) ht⟩
  · intro t active nonneg old T finish out returned
    obtain ⟨js,ms,start⟩ := old
    unfold WorkerSetup.scalarTree at returned
    simp only [lift,bind_ok] at returned
    obtain ⟨idx,read,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have inside := active.trans_le size
    have actual : idx=draft.fors_indices.val[t.val]! := by
      obtain ⟨v,ran,data⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.index_usize_spec draft.fors_indices
        (UScalar.cast .Usize t) (by simpa using inside))
      rw [alloc.vec.Vec.index_slice_index] at read
      calc idx=v := Result.ok_injective (read.symm.trans ran)
           _=_ := by rw [data,←getElem!_pos,U32.cast_Usize_val_eq]
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    let item : shake.slh.parallel.WorkItem := ⟨weight,.ForsTreeLow t lo⟩
    have member : item∈js1.val := by simp [item,WorkerSetup.push_normal _ _ _ push]
    have pref : ForestExtends (js,ms,start) (js1,ms,start) :=
      ⟨by change js.val <+: js1.val; rw [WorkerSetup.push_normal _ _ _ push]; exact List.prefix_append ..,by simp⟩
    have filled (c) (bound : c≤lo.val) : HasField draft (js1,ms,start) t.val c := by
      left; refine ⟨item,member,?_⟩
      cases c with
      | zero => simp [positions,item]
      | succ z => simp only [positions,item,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_singleton]; exact Or.inr ⟨z,by omega,rfl⟩
    obtain ⟨⟨jsOut,msOut,last⟩,inner,ret⟩ := WorkerSetup.split_normal _ _ _ returned
    unfold shake.slh.parallel.sign_loop8_loop0 at inner
    have checked := range_fields _ (fun j st f => WorkerSetup.scalarHeight specialization.p.a draft.fors_stride sub t idx j st f)
      (fun it ⟨js,ms,start⟩ => WorkerSetup.scalarHeight_source _ _ _ _ _ _ _ _ _) lo specialization.p.a ForestExtends
      (fun j st => HasField draft st t.val (j+1)) ForestExtends.refl ForestExtends.trans
      (fun ext field => ext.keep field) (fun j hj _ st => scalarHeight_field draft sub t idx j ha hj small inside actual
        (actual ▸ digits _ inside) st) (js1,ms,start) (jsOut,msOut,last) inner
    refine ⟨_,⟨pref.trans checked.1,?_⟩,ret⟩
    intro c hc
    by_cases low : c≤lo.val
    · exact checked.1.keep (filled c low)
    · cases c with
      | zero => omega
      | succ n => exact checked.2 n (by omega) (by omega)

theorem wideTree_fields (draft : WorkerSetup.Draft) (sub lo k : U32)
    (ha : specialization.p.a.val≤14)
    (size : k.val≤draft.fors_indices.length) (small : draft.fors_indices.length≤35)
    (digits : ∀ i<draft.fors_indices.length,draft.fors_indices.val[i]!.val<2^specialization.p.a.val)
    (s out : WorkerSetup.ForestState)
    (ran : shake.slh.parallel.sign_loop4 ⟨0#u32,k⟩ specialization.p.a draft.fors_indices s.1 draft.fors_stride
      s.2.1 s.2.2 lo sub = ok out) : ForestExtends s out ∧ ∀ t<k.val,∀ c≤specialization.p.a.val,lo.val<c → HasField draft out t c := by
  unfold shake.slh.parallel.sign_loop4 at ran
  have run := range_fields _ (fun t st f => WorkerSetup.wideTree specialization.p.a draft.fors_indices draft.fors_stride lo sub t st f)
    (fun it ⟨js,ms,start⟩ => WorkerSetup.wideTree_source _ _ _ _ _ _ _ _ _)
    0#u32 k ForestExtends (fun t st => ∀ c≤specialization.p.a.val,lo.val<c → HasField draft st t c) ForestExtends.refl
    ForestExtends.trans (fun ext rows c hc hl => ext.keep (rows c hc hl)) ?_ s out ran
  · exact ⟨run.1,fun t ht => run.2 t (Nat.zero_le _) ht⟩
  · intro t active nonneg old T finish out returned
    obtain ⟨js,ms,start⟩ := old
    unfold WorkerSetup.wideTree at returned
    simp only [lift,bind_ok] at returned
    obtain ⟨idx,read,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have inside := active.trans_le size
    have actual : idx=draft.fors_indices.val[t.val]! := by
      obtain ⟨v,ran,data⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.index_usize_spec draft.fors_indices
        (UScalar.cast .Usize t) (by simpa using inside))
      rw [alloc.vec.Vec.index_slice_index] at read
      calc idx=v := Result.ok_injective (read.symm.trans ran)
           _=_ := by rw [data,←getElem!_pos,U32.cast_Usize_val_eq]

    obtain ⟨⟨jsOut,msOut,last⟩,inner,ret⟩ := WorkerSetup.split_normal _ _ _ returned
    unfold shake.slh.parallel.sign_loop4_loop0 at inner
    have checked := range_fields _ (fun j st f => WorkerSetup.wideHeight specialization.p.a draft.fors_stride sub t idx j st f)
      (fun it ⟨js,ms,start⟩ => WorkerSetup.wideHeight_source _ _ _ _ _ _ _ _ _) lo specialization.p.a ForestExtends
      (fun j st => HasField draft st t.val (j+1)) ForestExtends.refl ForestExtends.trans
      (fun ext field => ext.keep field) (fun j hj _ st => wideHeight_field draft sub t idx j ha hj small inside actual
        (actual ▸ digits _ inside) st) (js,ms,start) (jsOut,msOut,last) inner
    refine ⟨_,⟨checked.1,?_⟩,ret⟩
    intro c hc above
    cases c with
    | zero => omega
    | succ n => exact checked.2 n (by omega) (by omega)

theorem groupHeight_field (draft : WorkerSetup.Draft) (sub j : U32) (first active : Usize)
    (ha : specialization.p.a.val≤14) (hj : j.val<specialization.p.a.val) (small : draft.fors_indices.length≤35)
    (trees : first.val+active.val≤draft.fors_indices.length)
    (s : WorkerSetup.ForestState) (good : WorkerSetup.WellFormed draft.fors_indices specialization.p.a s) :
    WorkerSetup.Sends (fun k => WorkerSetup.groupHeight specialization.p.a draft.fors_indices sub first active j s k)
      (fun out => ForestExtends s out ∧ WorkerSetup.WellFormed draft.fors_indices specialization.p.a out ∧
        ∀ l<active.val, HasField draft out (first.val+l) (j.val+1)) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold WorkerSetup.groupHeight at returned
  simp only [lift,bind_ok] at returned
  obtain ⟨split,delta,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  obtain ⟨chunks,c,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  have ⟨lower,sv⟩ := WorkerSetup.sub_value delta
  have cv := WorkerSetup.count_value j sub split chunks (by omega) sv c
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    refine ⟨(js1,ms,start),⟨?_,good,?_⟩,returned⟩
    · exact ⟨⟨[_],(WorkerSetup.push_normal _ _ _ push).symm⟩,by simp⟩
    · intro l hl
      let f := UScalar.cast .U16 first
      let n := UScalar.cast .U8 active
      let z := UScalar.cast .U8 j
      have ef : f.val=first.val := by dsimp [f];scalar_tac
      have en : n.val=active.val := by dsimp [n];scalar_tac
      have ez : z.val=j.val := by dsimp [z];scalar_tac
      left; refine ⟨⟨weight,.ForsShakeDirect f n z⟩,by simp [WorkerSetup.push_normal _ _ _ push,f,n,z],?_⟩
      simp only [positions,List.mem_flatMap,List.mem_range,List.mem_singleton,positionField,ef,en,ez]
      exact ⟨l,hl,by simp [Nat.add_assoc,Nat.add_comm]⟩
  · simp only [zero,ite_false] at returned
    obtain ⟨n,mul,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨next,add,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨ms1,metaCall,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,call,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have smallPow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j.val-sub.val≤14)
    have queue := batch_fors_chunks first active j sub weight start chunks js js1 (by rw [cv];omega) call
    have strict : sub.val<j.val := by
      by_contra bad;apply zero;apply UScalar.eq_of_val_eq;change split.val=0;omega
    obtain ⟨wf,record⟩ := WorkerSetup.group_lanes_exact _ _ _ _ first active chunks start ms ms1 ha hj small trees
      strict cv good metaCall
    refine ⟨(js1,ms1,next),⟨⟨⟨_,queue.symm⟩,record.2.1⟩,?_,?_⟩,returned⟩
    · change WorkerSetup.ForestLayout _ _ _ next.val
      rwa [WorkerSetup.add_value add,WorkerSetup.mul_value mul]
    · intro l hl; right
      obtain ⟨m,atRow,t,h,_⟩ := record.2.2 l hl
      exact ⟨m,List.mem_of_getElem? atRow,t,h ▸ rfl⟩

theorem verticalGroup_fields (draft : WorkerSetup.Draft) (k first : Usize) (sub lo : U32)
    (inside : first.val<k.val) (size : k.val≤draft.fors_indices.length)
    (small : draft.fors_indices.length≤35) (ha : specialization.p.a.val≤14) (depth : lo.val≤specialization.p.a.val)
    (s : WorkerSetup.ForestState) (inv : WorkerSetup.WellFormed draft.fors_indices specialization.p.a s) :
    WorkerSetup.Sends (fun f => WorkerSetup.forestGroup k specialization.p.a draft.fors_indices sub lo first s f)
      (fun out => ForestExtends s out ∧ WorkerSetup.WellFormed draft.fors_indices specialization.p.a out ∧
        ∀ l<min (k.val-first.val) shake256.parallel.WIDTH.val,∀ c≤specialization.p.a.val,HasField draft out (first.val+l) c) := by
  intro T finish out ran
  obtain ⟨js,ms,start⟩ := s
  unfold WorkerSetup.forestGroup at ran
  obtain ⟨left,delta,ran⟩ := WorkerSetup.split_normal _ _ _ ran
  simp only [lift,bind_ok] at ran
  let active := core.cmp.impls.OrdUsize.min left shake256.parallel.WIDTH
  have av : active.val=min (k.val-first.val) shake256.parallel.WIDTH.val := by
    rw [←(WorkerSetup.sub_value delta).2]
    change (if shake256.parallel.WIDTH<left then _ else left).val=_
    split <;> rename_i h <;> simp_all [UScalar.lt_equiv] <;> omega
  have trees : first.val+active.val≤draft.fors_indices.length := by rw [av];omega
  obtain ⟨wt,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran
  obtain ⟨js1,push,ran⟩ := WorkerSetup.split_normal _ _ _ ran
  obtain ⟨⟨jsOut,msOut,last⟩,inner,ret⟩ := WorkerSetup.split_normal _ _ _ ran
  let f := UScalar.cast .U16 first
  let n := UScalar.cast .U8 active
  let z := UScalar.cast .U8 lo
  have ef : f.val=first.val := by dsimp [f];scalar_tac
  have en : n.val=active.val := by dsimp [n];scalar_tac
  have ez : z.val=lo.val := by dsimp [z];scalar_tac
  let job : shake.slh.parallel.WorkItem := ⟨wt,.ForsShakeLow f n z⟩
  have member : job∈js1.val := by simp [job,f,n,z,active,WorkerSetup.push_normal _ _ _ push]
  have lowField l (hl : l<active.val) c (hc : c≤lo.val) : HasField draft (js1,ms,start) (first.val+l) c := by
    left; refine ⟨job,member,?_⟩
    simp only [positions,job,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_singleton,ef,en,ez]
    cases c with
    | zero => exact Or.inl ⟨l,hl,rfl⟩
    | succ j => exact Or.inr ⟨j,by omega,l,hl,rfl⟩
  unfold shake.slh.parallel.sign_loop6_loop0 at inner
  let Good := WorkerSetup.WellFormed draft.fors_indices specialization.p.a
  have partialRun := range_fields_valid _ (fun j st f => WorkerSetup.groupHeight specialization.p.a draft.fors_indices sub first active j st f)
    (fun it ⟨js,ms,start⟩ => WorkerSetup.groupHeight_source _ _ _ _ _ _ _ _ _)
    lo specialization.p.a ForestExtends (fun j st => ∀ l<active.val,HasField draft st (first.val+l) (j+1)) Good
    ForestExtends.refl ForestExtends.trans (fun ext fields l hl => ext.keep (fields l hl))
    (fun j hj _ st good => groupHeight_field draft sub j first active ha hj small trees st good)
    (js1,ms,start) (jsOut,msOut,last) inv inner
  obtain ⟨ext,good,fields⟩ := partialRun
  have before : ForestExtends (js,ms,start) (js1,ms,start) := ⟨⟨[_],(WorkerSetup.push_normal _ _ _ push).symm⟩,by simp⟩
  refine ⟨_,⟨before.trans ext,good,?_⟩,ret⟩
  intro l hl c hc
  rw [←av] at hl
  by_cases low : c≤lo.val
  · exact ext.keep (lowField l hl c low)
  · cases c with | zero => omega | succ j => exact fields j (by omega) (by omega) _ hl

theorem verticalTree_fields (draft : WorkerSetup.Draft) (k : Usize) (sub lo : U32)
    (size : k.val≤draft.fors_indices.length) (small : draft.fors_indices.length≤35)
    (ha : specialization.p.a.val≤14) (depth : lo.val≤specialization.p.a.val)
    (s out : WorkerSetup.ForestState) (good : WorkerSetup.WellFormed draft.fors_indices specialization.p.a s)
    (ran : shake.slh.parallel.sign_loop6 ⟨⟨0#usize,k⟩,shake256.parallel.WIDTH⟩ k specialization.p.a
      draft.fors_indices s.1 s.2.1 s.2.2 sub lo=ok out) :
    ∀ t<k.val,∀ c≤specialization.p.a.val,HasField draft out t c := by
  unfold shake.slh.parallel.sign_loop6 at ran
  let I := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
  apply WorkerSetup.loop_normal _ (fun q : I × WorkerSetup.ForestState => q.1.iter.end.val-q.1.iter.start.val)
    (fun q => q.1.iter.end=k ∧ q.1.step_by=shake256.parallel.WIDTH ∧
      WorkerSetup.WellFormed draft.fors_indices specialization.p.a q.2 ∧
      ∀ t<min q.1.iter.start.val k.val,∀ c≤specialization.p.a.val,HasField draft q.2 t c) _ _ _ _ _ ran
  · rintro ⟨it,js,ms,start⟩ ⟨last,width,wf,old⟩ flow step
    dsimp only at last width wf old step ⊢
    rw [WorkerSetup.forestGroup_source] at step
    have pos : 0 < it.step_by.val := by rw [width]; decide +kernel
    obtain ⟨⟨opt,next⟩,read,info,ends,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it pos)
    rw [read,bind_ok] at step
    by_cases live : it.iter.start.val < it.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag] at step
      obtain ⟨s1,⟨ext,valid,fields⟩,ret⟩ := verticalGroup_fields draft k it.iter.start sub lo
        (last ▸ live) size small ha depth (js,ms,start) wf (fun r => ok (cont (next,r))) flow step
      cases Result.ok_injective ret
      refine ⟨⟨ends.trans last,stride.trans width,valid,?_⟩,by dsimp only;rw [inc,ends]; have earlier : it.iter.start.val < min (it.iter.start.val+it.step_by.val) it.iter.end.val := lt_min (Nat.lt_add_of_pos_right pos) live; exact Nat.sub_lt_sub_left live earlier⟩
      intro t ht c hc
      change t<min next.iter.start.val k.val at ht
      rw [inc,width] at ht
      by_cases prev : t < it.iter.start.val
      · exact ext.keep (old t (by omega) c hc)
      · have row := fields (t-it.iter.start.val) (by omega) c hc
        rwa [Nat.add_sub_cancel' (by omega)] at row
    · simp only [ite_eq_right live] at info
      simp only [info.1] at step
      cases Result.ok_injective step
      rw [last] at live; rw [Nat.min_eq_right (by omega : k.val ≤ it.iter.start.val)] at old
      exact old
  · exact ⟨rfl,rfl,good,by intro t ht; simp at ht⟩

/-- Every FORS signature field is supplied by a dispatched job or a split
merger for the same tree and height, in each successful source policy. -/
theorem prepared_fors_fields {N} (d : WorkerSetup.Draft) (md : Slice U8) (tree : U64) (leaf : U32)
    (pol : WorkerSetup.Policy) (pn : _root_.slhdsa.PN specialization.p N)
    (length : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,d))) :
    ∀ t<specialization.p.k.val,∀ c≤specialization.p.a.val,
      Planned d (.forsDirect (t*(1+specialization.p.a.val)+c)) (positionField specialization.p d.fors_indices t c) ∨
      ∃ m∈d.fors_split_meta.val, m.tree.val=t ∧ c=m.height.val+1 := by
  let p := specialization.p
  let last : WorkerSetup.ForestState := (d.jobs,d.fors_split_meta,d.fors_split_count)
  have cap : p.a.val≤14 := pn.valid.a_le
  have pos : 1≤p.a.val := pn.valid.a_pos
  have bits : p.k.val*p.a.val≤8*md.length := by change md.length=(p.k.val*p.a.val+7)/8 at length;omega
  obtain ⟨choices,read,_,sz,vals⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec md p.a (UScalar.cast .Usize p.k)
    (by omega) (by simpa using bits))
  have decoder := (WorkerSetup.prepared_inputs (stagedParams p) pn.valid.hp_le md tree leaf pol d built).2.1
  change _root_.slhdsa.util.base_2b md p.a (UScalar.cast .Usize p.k)=ok d.fors_indices at decoder
  rw [decoder] at read; cases Result.ok_injective read
  have size : d.fors_indices.length=p.k.val := by simpa only [U32.cast_Usize_val_eq] using sz
  have small := size.trans_le pn.valid.k_le
  have digits (i : Nat) (hi : i<d.fors_indices.length) : d.fors_indices.val[i]!.val<2^p.a.val := by
    rw [getElem!_pos d.fors_indices.val i hi]; exact vals _ (List.getElem_mem hi)
  have dims := WorkerSetup.prepared_dimensions (stagedParams p) (by have b : 2≤p.d.val := pn.valid.d_ge;change 0<p.d.val;omega)
    cap md tree leaf pol d built
  obtain ⟨_,_,initial,_,_,forest⟩ := WorkerSetup.prepared_ticket_chain N (stagedParams p) md tree leaf pol d built
  have fields : ∀ t<p.k.val,∀ c≤p.a.val,HasField d last t c := by
    cases pol with
    | scalar =>
      obtain ⟨sub,call⟩ := forest
      exact (scalarTree_fields d sub _ p.k cap size.ge small digits (initial,alloc.vec.Vec.new _,0#usize) last call).2
    | eight =>
      obtain ⟨grouped,sub,exec,low⟩ := prepared_eight_low d md tree leaf pn built
      obtain ⟨keep,high⟩ := wideTree_fields d sub _ p.k cap size.ge small digits (grouped,alloc.vec.Vec.new _,0#usize) last exec
      intro t ht c hc
      by_cases before : c≤(core.cmp.impls.OrdU32.min p.a 3#u32).val
      · exact keep.keep (Or.inl (low t ht c before))
      · exact high t ht c hc (show (core.cmp.impls.OrdU32.min p.a 3#u32).val<c from Nat.lt_of_not_ge before)
    | vertical =>
      obtain ⟨_,_,sub,call⟩ := forest
      let lo := core.cmp.impls.OrdU32.min p.a sub
      have depth : lo.val≤p.a.val := by change (if sub<p.a then sub else p.a).val≤_;split <;> scalar_tac
      have inv : WorkerSetup.WellFormed d.fors_indices p.a (initial,alloc.vec.Vec.new _,0#usize) := .nil
      simpa only [U32.cast_Usize_val_eq] using verticalTree_fields d (UScalar.cast .Usize p.k) sub lo
        (by simpa only [U32.cast_Usize_val_eq] using size.ge) small cap depth _ last inv call
  intro t ht c hc
  have field := fields t ht c hc
  unfold HasField at field
  rw [dims.2] at field
  exact field

end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_fors_fields
