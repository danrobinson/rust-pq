namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result ControlFlow
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

/-- Each reducer input interval starts where the preceding one ends. All
fields used to recover the FIPS sibling are those of the decoded message. -/
inductive ForestLayout (choices : alloc.vec.Vec U32) (a : U32) :
    List shake.slh.parallel.ForsSplitMeta → Nat → Prop
  | nil : ForestLayout choices a [] 0
  | push {xs start} (old : ForestLayout choices a xs start) (m : shake.slh.parallel.ForsSplitMeta)
      (live : m.tree.val < choices.length) (level : m.height.val < a.val)
      (lower : m.sub_h.val < m.height.val)
      (root : m.root_idx.val = _root_.slhdsa.ForsDriver.sibling choices.slice a m.tree.val m.height.val)
      (base : m.slot_start.val=start) (count : m.chunks.val = 2^(m.height.val-m.sub_h.val)) :
      ForestLayout choices a (xs++[m]) (start+m.chunks.val)

abbrev WellFormed (choices : alloc.vec.Vec U32) (a : U32) (s : ForestState) :=
  ForestLayout choices a s.2.1.val s.2.2.val

def Sends {S : Type} (action : {T : Type} → (S → Result T) → Result T) (P : S → Prop) : Prop :=
  ∀ {T} (finish : S → Result T) (out : T), action finish = ok out → ∃ s, P s ∧ finish s=ok out

theorem sends_pure {S} (s : S) (P : S → Prop) (h : P s) : Sends (fun k => k s) P :=
  fun k out ran => ⟨s,h,ran⟩

theorem sends_bind {S A : Type} (x : Result A) (f : A → {T : Type} → (S → Result T) → Result T)
    (P : S → Prop) (next : ∀ a, x=ok a → Sends (f a) P) : Sends (fun k => x >>= fun a => f a k) P := by
  intro T k out returned
  obtain ⟨a,call,rest⟩ := split_normal _ _ _ returned
  exact next a call k out rest

theorem sub_value {ty} {a b r : UScalar ty} (ran : a-b=ok r) : b.val ≤ a.val ∧ r.val=a.val-b.val := by
  have valid := UScalar.sub_equiv a b
  rw [ran] at valid
  have eq := valid.2.1
  exact ⟨valid.1,by omega⟩

theorem mul_value {ty} {a b r : UScalar ty} (ran : a*b=ok r) : r.val=a.val*b.val := by
  change UScalar.mul a b = ok r at ran
  have valid := UScalar.mul_equiv a b
  rw [ran] at valid
  exact valid.2.1

theorem root_value (choices : alloc.vec.Vec U32) (a j t digit : U32)
    (ha : a.val≤14) (hj : j.val<a.val) (small : choices.length≤35) (live : t.val<choices.length)
    (read : digit=choices.val[t.val]!) (diff start high root : U32)
    (d : a-j=ok diff) (base : t <<< diff=ok start) (shr : digit >>> j=ok high)
    (added : start+(high ^^^ 1#u32)=ok root) :
    root.val=_root_.slhdsa.ForsDriver.sibling choices.slice a t.val j.val := by
  have dv := (sub_value d).2
  obtain ⟨x,ran,bv⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.ForsMetadata.offset t a j diff dv (by omega) ha)
  have same := Result.ok_injective (base.symm.trans ran)
  subst x
  obtain ⟨y,run,hv,_⟩ := _root_.slhdsa.spec_imp_exists (U32.ShiftRight_spec digit j (by omega))
  have hy := Result.ok_injective (shr.symm.trans run)
  subst y
  rw [add_value added,bv,UScalar.val_xor,hv,read,Nat.shiftRight_eq_div_pow]
  exact (_root_.slhdsa.ForsDriver.sibling_local choices.slice a t.val j.val hj).symm

theorem count_value (j sub split : U32) (chunks : Usize) (ha : j.val<14)
    (dv : split.val=j.val-sub.val) (ran : 1#usize <<< split=ok chunks) :
    chunks.val=2^(j.val-sub.val) := by
  obtain ⟨x,run,val⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.ForsMetadata.chunk_count j sub split dv ha)
  exact (Result.ok_injective (run.symm.trans ran)) ▸ val

/-- Invariant for every normal run of a producer's generated u32 range.
The continuation is the one that pushes the real successor state. -/
theorem checked_range {S : Type} (body : core.ops.range.Range U32 × S →
    Result (ControlFlow (core.ops.range.Range U32 × S) S))
    (action : {T : Type} → U32 → S → (S → Result T) → Result T)
    (source : ∀ it s, body (it,s) = (do
      let (o,next) ← core.iter.range.IteratorRange.next core.iter.range.StepU32 it
      match o with | none => ok (done s) | some i => action i s (fun out => ok (cont (next,out)))))
    (lo hi : U32) (P : S → Prop)
    (advance : ∀ j : U32, j.val<hi.val → ∀ s, P s → Sends (fun k => action j s k) P)
    (s out : S) (initial : P s) (ran : loop body (⟨lo,hi⟩,s) = ok out) : P out := by
  apply loop_normal body (fun q => hi.val-q.1.start.val) (fun q => q.1.end=hi ∧ P q.2) _ _ _ _ _ ran
  · rintro ⟨it,st⟩ ⟨ends,inv⟩ flow returned
    dsimp only at ends inv ⊢
    rw [source] at returned
    by_cases more : it.start.val<hi.val
    · obtain ⟨⟨_,next⟩,nxt,tag,inc,e⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [ends]))
      rw [nxt,bind_ok] at returned
      simp only [tag] at returned
      obtain ⟨s1,valid,ret⟩ := advance it.start more st inv _ _ returned
      cases Result.ok_injective ret
      exact ⟨⟨e.trans ends,valid⟩,by dsimp only;omega⟩
    · obtain ⟨⟨_,next⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_U32_none_spec it (by rw [ends];omega))
      rw [nxt,bind_ok] at returned
      simp only [tag] at returned
      cases Result.ok_injective returned
      exact inv
  · exact ⟨rfl,initial⟩

theorem wideHeight_sound (choices : alloc.vec.Vec U32) (a stride sub t idx) (j : U32)
    (ha : a.val≤14) (hj : j.val<a.val) (count : choices.length≤35) (live : t.val<choices.length)
    (digit : idx=choices.val[t.val]!) (s : ForestState) (inv : WellFormed choices a s) :
    Sends (fun k => wideHeight a stride sub t idx j s k) (WellFormed choices a) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold wideHeight at returned
  obtain ⟨diff,d,returned⟩ := split_normal _ _ _ returned
  obtain ⟨base,b,returned⟩ := split_normal _ _ _ returned
  obtain ⟨high,h,returned⟩ := split_normal _ _ _ returned
  simp only [lift,bind_ok] at returned
  obtain ⟨root,added,returned⟩ := split_normal _ _ _ returned
  have rootEq := root_value choices a j t idx ha hj count live digit _ _ _ _ d b h added
  let split := core.num.U32.saturating_sub j sub
  have sv : split.val=j.val-sub.val := by
    change (0 ⊔ (j.val-sub.val)) % 2^32 = _
    rw [Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by omega)]
  try simp only [lift,bind_ok] at returned
  try simp only [←show split = core.num.U32.saturating_sub j sub from rfl] at returned
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨baseSlot,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨first,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨slot,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
    exact ⟨(js1,ms,start),inv,returned⟩
  · simp only [zero,ite_false] at returned
    obtain ⟨chunks,c,returned⟩ := split_normal _ _ _ returned
    obtain ⟨next,n,returned⟩ := split_normal _ _ _ returned
    obtain ⟨ms1,pushed,returned⟩ := split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
    refine ⟨_,?_,returned⟩
    have lower : sub.val<j.val := by
      by_contra bad;apply zero;apply UScalar.eq_of_val_eq
      change split.val=0;omega
    have amount := count_value j sub split chunks (by omega) sv c
    change ForestLayout choices a ms1.val next.val
    rw [add_value n,push_normal _ _ _ pushed]
    exact .push inv _ live hj lower rootEq rfl amount

theorem scalarHeight_sound (choices : alloc.vec.Vec U32) (a stride sub t idx) (j : U32)
    (ha : a.val≤14) (hj : j.val<a.val) (count : choices.length≤35) (live : t.val<choices.length)
    (digit : idx=choices.val[t.val]!) (s : ForestState) (inv : WellFormed choices a s) :
    Sends (fun k => scalarHeight a stride sub t idx j s k) (WellFormed choices a) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold scalarHeight at returned
  obtain ⟨diff,d,returned⟩ := split_normal _ _ _ returned
  obtain ⟨base,b,returned⟩ := split_normal _ _ _ returned
  obtain ⟨high,h,returned⟩ := split_normal _ _ _ returned
  simp only [lift,bind_ok] at returned
  obtain ⟨root,added,returned⟩ := split_normal _ _ _ returned
  have rootEq := root_value choices a j t idx ha hj count live digit _ _ _ _ d b h added
  obtain ⟨split,delta,returned⟩ := split_normal _ _ _ returned
  have sv := (sub_value delta).2
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨baseSlot,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨first,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨slot,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
    exact ⟨(js1,ms,start),inv,returned⟩
  · simp only [zero,ite_false] at returned
    obtain ⟨chunks,c,returned⟩ := split_normal _ _ _ returned
    obtain ⟨next,n,returned⟩ := split_normal _ _ _ returned
    obtain ⟨ms1,pushed,returned⟩ := split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
    refine ⟨_,?_,returned⟩
    have lower : sub.val<j.val := by
      by_contra bad;apply zero;apply UScalar.eq_of_val_eq
      change split.val=0;omega
    have amount := count_value j sub split chunks (by omega) sv c
    change ForestLayout choices a ms1.val next.val
    rw [add_value n,push_normal _ _ _ pushed]
    exact .push inv _ live hj lower rootEq rfl amount

theorem wideHeight_run (choices : alloc.vec.Vec U32) (a stride sub t idx lo) (ha : a.val≤14)
    (small : choices.length≤35) (live : t.val<choices.length) (digit : idx=choices.val[t.val]!)
    (s out : ForestState) (inv : WellFormed choices a s)
    (ran : shake.slh.parallel.sign_loop4_loop0 ⟨lo,a⟩ a s.1 stride s.2.1 s.2.2 sub t idx = ok out) :
    WellFormed choices a out := by
  unfold shake.slh.parallel.sign_loop4_loop0 at ran
  apply checked_range _ (fun i state k => wideHeight a stride sub t idx i state k) _ lo a _ _ _ _ inv ran
  · rintro it ⟨js,ms,start⟩
    exact wideHeight_source _ _ _ _ _ _ _ _ _
  · intro j hj old good
    exact wideHeight_sound choices a stride sub t idx j ha hj small live digit old good

theorem wideTree_sound (choices : alloc.vec.Vec U32) (a stride sub lo t) (ha : a.val≤14)
    (small : choices.length≤35) (live : t.val<choices.length) (s : ForestState) (inv : WellFormed choices a s) :
    Sends (fun k => wideTree a choices stride lo sub t s k) (WellFormed choices a) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold wideTree at returned
  simp only [lift,bind_ok] at returned
  obtain ⟨idx,read,returned⟩ := split_normal _ _ _ returned

  obtain ⟨⟨jobs,ms1,last⟩,inner,returned⟩ := split_normal _ _ _ returned
  have actual : idx=choices.val[t.val]! := by
    obtain ⟨v,ran,data⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.index_usize_spec choices
      (UScalar.cast .Usize t) (by simpa using live))
    rw [alloc.vec.Vec.index_slice_index] at read
    calc idx = v := Result.ok_injective (read.symm.trans ran)
         _ = _ := by rw [data,←getElem!_pos,U32.cast_Usize_val_eq]
  exact ⟨(jobs,ms1,last),wideHeight_run choices a stride sub t idx lo ha small live actual
    (js,ms,start) (jobs,ms1,last) inv inner,returned⟩

theorem wideTree_run (choices : alloc.vec.Vec U32) (a stride sub lo k) (ha : a.val≤14)
    (size : k.val≤choices.length) (small : choices.length≤35) (s out : ForestState) (inv : WellFormed choices a s)
    (ran : shake.slh.parallel.sign_loop4 ⟨0#u32,k⟩ a choices s.1 stride s.2.1 s.2.2
      lo sub = ok out) : WellFormed choices a out := by
  unfold shake.slh.parallel.sign_loop4 at ran
  apply checked_range _ (fun t state f => wideTree a choices stride lo sub t state f) _ _ _ _ _ _ _ inv ran
  · rintro it ⟨js,ms,start⟩
    exact wideTree_source _ _ _ _ _ _ _ _ _
  · intro t active old good
    exact wideTree_sound choices a stride sub lo t ha small (active.trans_le size) old good

theorem scalarHeight_run (choices : alloc.vec.Vec U32) (a stride sub t idx lo) (ha : a.val≤14)
    (small : choices.length≤35) (live : t.val<choices.length) (digit : idx=choices.val[t.val]!)
    (s out : ForestState) (inv : WellFormed choices a s)
    (ran : shake.slh.parallel.sign_loop8_loop0 ⟨lo,a⟩ a s.1 stride s.2.1 s.2.2 sub t idx = ok out) :
    WellFormed choices a out := by
  unfold shake.slh.parallel.sign_loop8_loop0 at ran
  apply checked_range _ (fun i state k => scalarHeight a stride sub t idx i state k) _ lo a _ _ _ _ inv ran
  · rintro it ⟨js,ms,start⟩
    exact scalarHeight_source _ _ _ _ _ _ _ _ _
  · intro j hj old good
    exact scalarHeight_sound choices a stride sub t idx j ha hj small live digit old good

theorem scalarTree_sound (choices : alloc.vec.Vec U32) (a stride sub lo t) (ha : a.val≤14)
    (small : choices.length≤35) (live : t.val<choices.length) (s : ForestState) (inv : WellFormed choices a s) :
    Sends (fun k => scalarTree a choices stride sub lo t s k) (WellFormed choices a) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold scalarTree at returned
  simp only [lift,bind_ok] at returned
  obtain ⟨idx,read,returned⟩ := split_normal _ _ _ returned
  obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
  obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
  obtain ⟨⟨jobs,ms1,last⟩,inner,returned⟩ := split_normal _ _ _ returned
  have actual : idx=choices.val[t.val]! := by
    obtain ⟨v,ran,data⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.index_usize_spec choices
      (UScalar.cast .Usize t) (by simpa using live))
    rw [alloc.vec.Vec.index_slice_index] at read
    calc idx = v := Result.ok_injective (read.symm.trans ran)
         _ = _ := by rw [data,←getElem!_pos,U32.cast_Usize_val_eq]
  exact ⟨(jobs,ms1,last),scalarHeight_run choices a stride sub t idx lo ha small live actual
    (js1,ms,start) (jobs,ms1,last) inv inner,returned⟩

theorem scalarTree_run (choices : alloc.vec.Vec U32) (a stride sub lo k) (ha : a.val≤14)
    (size : k.val≤choices.length) (small : choices.length≤35) (s out : ForestState) (inv : WellFormed choices a s)
    (ran : shake.slh.parallel.sign_loop8 ⟨0#u32,k⟩ a choices s.1 stride s.2.1 s.2.2
      sub lo = ok out) : WellFormed choices a out := by
  unfold shake.slh.parallel.sign_loop8 at ran
  apply checked_range _ (fun t state f => scalarTree a choices stride sub lo t state f) _ _ _ _ _ _ _ inv ran
  · rintro it ⟨js,ms,start⟩
    exact scalarTree_source _ _ _ _ _ _ _ _ _
  · intro t active old good
    exact scalarTree_sound choices a stride sub lo t ha small (active.trans_le size) old good

def GroupRows (choices : alloc.vec.Vec U32) (a j sub : U32) (first chunks base : Usize)
    (old rows : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (n : Nat) : Prop :=
  rows.val.length=old.val.length+n ∧ old.val <+: rows.val ∧
  ∀ lane<n, ∃ m, rows.val[old.val.length+lane]?=some m ∧
    m.tree.val=first.val+lane ∧ m.height=j ∧ m.sub_h=sub ∧
    m.root_idx.val=_root_.slhdsa.ForsDriver.sibling choices.slice a (first.val+lane) j.val ∧
    m.slot_start.val=base.val+lane*chunks.val ∧ m.chunks=chunks

private theorem append_group_row (choices : alloc.vec.Vec U32) (a j sub : U32) (first chunks base : Usize)
    (old rows out : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta) (i : Nat)
    (m : shake.slh.parallel.ForsSplitMeta) (recorded : GroupRows choices a j sub first chunks base old rows i)
    (push : out.val=rows.val++[m]) (t : m.tree.val=first.val+i) (h : m.height=j) (s : m.sub_h=sub)
    (r : m.root_idx.val=_root_.slhdsa.ForsDriver.sibling choices.slice a (first.val+i) j.val)
    (off : m.slot_start.val=base.val+i*chunks.val) (cs : m.chunks=chunks) :
    GroupRows choices a j sub first chunks base old out (i+1) := by
  obtain ⟨len,prior,records⟩ := recorded
  refine ⟨by simp [push,len,Nat.add_assoc],by rw [push]; exact prior.trans (List.prefix_append _ _),?_⟩
  intro l live
  by_cases eq : l=i
  · subst l
    exact ⟨m,by simp [push,←len],t,h,s,r,off,cs⟩
  · obtain ⟨v,look,fields⟩ := records l (by omega)
    exact ⟨v,by rw [push,List.getElem?_append_left (by omega)];exact look, fields⟩

/-- Each actually yielded lane appends one metadata record, regardless of
its cryptographic payload or the contents of the incoming table. -/
theorem group_lanes_length {choices : alloc.vec.Vec U32} {a j sub : U32} {first active chunks base : Usize}
    {old out : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta}
    (ran : shake.slh.parallel.sign_loop6_loop0_loop0 ⟨0#usize,active⟩ a choices old sub first j chunks base=ok out) :
    out.val.length=old.val.length+active.val := by
  unfold shake.slh.parallel.sign_loop6_loop0_loop0 at ran
  let S := core.ops.range.Range Usize × alloc.vec.Vec shake.slh.parallel.ForsSplitMeta
  apply loop_normal _ (fun q : S => active.val-q.1.start.val)
    (fun q => q.1.end=active ∧ q.1.start.val≤active.val ∧ q.2.val.length=old.val.length+q.1.start.val)
    (fun xs => xs.val.length=old.val.length+active.val) _ _ _ _ ran
  · rintro ⟨it,ms⟩ ⟨same,upto,len⟩ flow step
    dsimp only at same upto len step ⊢
    unfold shake.slh.parallel.sign_loop6_loop0_loop0.body at step
    by_cases more : it.start.val<active.val
    · obtain ⟨⟨_,next⟩,nxt,tag,inc,ends⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [same]))
      rw [nxt,bind_ok] at step
      simp only [tag,lift,bind_ok] at step
      iterate 8 (obtain ⟨_,_,step⟩ := split_normal _ _ _ step)
      obtain ⟨ys,push,ret⟩ := split_normal _ _ _ step
      cases Result.ok_injective ret
      have added : ys.val.length=ms.val.length+1 := by rw [push_normal _ _ _ push,List.length_append];rfl
      exact ⟨⟨ends.trans same,by dsimp only;omega,by dsimp only;omega⟩,by dsimp only;omega⟩
    · obtain ⟨⟨_,next⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [same];omega))
      rw [nxt,bind_ok] at step
      simp only [tag] at step
      cases Result.ok_injective step
      omega
  · exact ⟨rfl,by simp,by simp⟩

theorem group_lanes_exact (choices : alloc.vec.Vec U32) (a j sub : U32) (first active chunks base : Usize)
    (old out : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (ha : a.val≤14) (hj : j.val<a.val) (small : choices.length≤35) (range : first.val+active.val≤choices.length)
    (lower : sub.val<j.val) (cv : chunks.val=2^(j.val-sub.val))
    (initial : ForestLayout choices a old.val base.val)
    (ran : shake.slh.parallel.sign_loop6_loop0_loop0 ⟨0#usize,active⟩ a choices old sub first j chunks base=ok out) :
    ForestLayout choices a out.val (base.val+active.val*chunks.val) ∧ GroupRows choices a j sub first chunks base old out active.val := by
  unfold shake.slh.parallel.sign_loop6_loop0_loop0 at ran
  let S := core.ops.range.Range Usize × alloc.vec.Vec shake.slh.parallel.ForsSplitMeta
  apply loop_normal _ (fun q : S => active.val-q.1.start.val)
    (fun q => q.1.end=active ∧ q.1.start.val≤active.val ∧
      ForestLayout choices a q.2.val (base.val+q.1.start.val*chunks.val) ∧
      GroupRows choices a j sub first chunks base old q.2 q.1.start.val) _ _ _ _ _ ran
  · rintro ⟨it,ms⟩ ⟨same,upto,prev,recorded⟩ flow step
    dsimp only at same upto prev recorded step ⊢
    unfold shake.slh.parallel.sign_loop6_loop0_loop0.body at step
    by_cases more : it.start.val<active.val
    · obtain ⟨⟨_,next⟩,nxt,tag,inc,ends⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it (by rwa [same]))
      rw [nxt,bind_ok] at step
      simp only [tag,lift,bind_ok] at step
      obtain ⟨ti,ad,step⟩ := split_normal _ _ _ step
      let t := UScalar.cast .U32 ti
      have tv : t.val=first.val+it.start.val :=
        (_root_.slhdsa.cast_u32_usize_val ti (by have := add_value ad; omega)).trans (add_value ad)
      have live : t.val<choices.length := by omega
      obtain ⟨diff,d,step⟩ := split_normal _ _ _ step
      obtain ⟨bst,b,step⟩ := split_normal _ _ _ step
      obtain ⟨idx,read,step⟩ := split_normal _ _ _ step
      have value : idx=choices.val[t.val]! := by
        obtain ⟨v,exec,data⟩ := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.index_usize_spec choices
          (UScalar.cast .Usize t) (by simpa using live))
        rw [alloc.vec.Vec.index_slice_index] at read
        calc idx = v := Result.ok_injective (read.symm.trans exec)
             _ = _ := by rw [data,←getElem!_pos,U32.cast_Usize_val_eq]
      obtain ⟨hi,h,step⟩ := split_normal _ _ _ step
      obtain ⟨root,add,step⟩ := split_normal _ _ _ step
      obtain ⟨off,mul,step⟩ := split_normal _ _ _ step
      obtain ⟨slot,whereAt,step⟩ := split_normal _ _ _ step
      obtain ⟨ms1,pushed,step⟩ := split_normal _ _ _ step
      cases Result.ok_injective step
      have rootEq := root_value choices a j t idx ha hj small live value _ _ _ _ d b h add
      dsimp only
      refine ⟨⟨ends.trans same,by omega,?_⟩,by omega⟩
      constructor
      · rw [push_normal _ _ _ pushed,inc,Nat.succ_mul,←Nat.add_assoc]
        exact .push prev _ live hj lower rootEq (by rw [add_value whereAt,mul_value mul]) cv
      · rw [inc]
        exact append_group_row choices a j sub first chunks base old ms ms1 it.start.val _ recorded
          (push_normal _ _ _ pushed) tv rfl rfl (by simpa only [tv] using rootEq)
          (by rw [add_value whereAt,mul_value mul]) rfl
    · obtain ⟨⟨_,_⟩,nxt,tag,_⟩ := _root_.slhdsa.spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [same];omega))
      rw [nxt,bind_ok] at step; simp only [tag] at step
      cases Result.ok_injective step
      exact (show it.start.val=active.val by omega) ▸ And.intro prev recorded
  · exact ⟨rfl,by simp,by simpa using initial,by simp [GroupRows]⟩

theorem group_lanes (choices : alloc.vec.Vec U32) (a j sub : U32) (first active chunks base : Usize)
    (old out : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (ha : a.val≤14) (hj : j.val<a.val) (small : choices.length≤35) (range : first.val+active.val≤choices.length)
    (lower : sub.val<j.val) (cv : chunks.val=2^(j.val-sub.val))
    (initial : ForestLayout choices a old.val base.val)
    (ran : shake.slh.parallel.sign_loop6_loop0_loop0 ⟨0#usize,active⟩ a choices old sub first j chunks base=ok out) :
    ForestLayout choices a out.val (base.val+active.val*chunks.val) := by
  exact (group_lanes_exact choices a j sub first active chunks base old out ha hj small range lower cv initial ran).1

theorem groupHeight_sound (choices : alloc.vec.Vec U32) (a sub j : U32) (first active : Usize)
    (ha : a.val≤14) (hj : j.val<a.val) (small : choices.length≤35)
    (range : first.val+active.val≤choices.length) (s : ForestState) (inv : WellFormed choices a s) :
    Sends (fun k => groupHeight a choices sub first active j s k) (WellFormed choices a) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold groupHeight at returned
  simp only [lift,bind_ok] at returned
  obtain ⟨split,delta,returned⟩ := split_normal _ _ _ returned
  obtain ⟨chunks,chunkRun,returned⟩ := split_normal _ _ _ returned
  have sv := (sub_value delta).2
  have cv := count_value j sub split chunks (by omega) sv chunkRun
  by_cases zero : split=0#u32
  · simp only [zero,ite_true] at returned
    obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
    exact ⟨(js1,ms,start),inv,returned⟩
  · simp only [zero,ite_false] at returned
    obtain ⟨count,mul,returned⟩ := split_normal _ _ _ returned
    obtain ⟨next,add,returned⟩ := split_normal _ _ _ returned
    obtain ⟨ms1,lanes,returned⟩ := split_normal _ _ _ returned
    obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
    obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
    have lower : sub.val<j.val := by
      by_contra bad;apply zero;apply UScalar.eq_of_val_eq
      change split.val=0;omega
    refine ⟨(js1,ms1,next),?_,returned⟩
    change ForestLayout choices a ms1.val next.val
    rw [add_value add,mul_value mul]
    exact group_lanes choices a j sub first active chunks start ms ms1 ha hj small range lower cv inv lanes

theorem groupHeight_run (choices : alloc.vec.Vec U32) (a sub lo : U32) (first active : Usize)
    (ha : a.val≤14) (small : choices.length≤35) (range : first.val+active.val≤choices.length)
    (s out : ForestState) (inv : WellFormed choices a s)
    (ran : shake.slh.parallel.sign_loop6_loop0 ⟨lo,a⟩ a choices s.1 s.2.1 s.2.2 sub first active=ok out) :
    WellFormed choices a out := by
  unfold shake.slh.parallel.sign_loop6_loop0 at ran
  apply checked_range _ (fun j st k => groupHeight a choices sub first active j st k) _ _ _ _ _ _ _ inv ran
  · rintro it ⟨js,ms,start⟩;exact groupHeight_source _ _ _ _ _ _ _ _ _
  · intro j hj old good;exact groupHeight_sound choices a sub j first active ha hj small range old good

theorem forestGroup_sound (k : Usize) (choices : alloc.vec.Vec U32) (a sub lo : U32) (first : Usize)
    (ha : a.val≤14) (small : choices.length≤35) (size : k.val≤choices.length) (s : ForestState)
    (inv : WellFormed choices a s) : Sends (fun f => forestGroup k a choices sub lo first s f) (WellFormed choices a) := by
  intro T finish out returned
  obtain ⟨js,ms,start⟩ := s
  unfold forestGroup at returned
  simp only [lift,bind_ok] at returned
  obtain ⟨rem,left,returned⟩ := split_normal _ _ _ returned
  obtain ⟨weight,_,returned⟩ := split_normal _ _ _ returned
  obtain ⟨js1,_,returned⟩ := split_normal _ _ _ returned
  obtain ⟨⟨jobs,ms1,last⟩,inner,returned⟩ := split_normal _ _ _ returned
  let active := core.cmp.impls.OrdUsize.min rem shake256.parallel.WIDTH
  have le : active.val≤rem.val := by
    change (if shake256.parallel.WIDTH < rem then shake256.parallel.WIDTH else rem).val ≤ _
    split <;> scalar_tac
  have range : first.val+active.val≤choices.length := by obtain ⟨hw,hv⟩ := sub_value left;omega
  exact ⟨(jobs,ms1,last),groupHeight_run choices a sub lo first active ha small range
    (js1,ms,start) (jobs,ms1,last) inv inner,returned⟩

theorem forestGroup_run (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))
    (positive : 0 < it.step_by.val) (k : Usize) (choices : alloc.vec.Vec U32) (a sub lo : U32)
    (ha : a.val≤14) (small : choices.length≤35) (size : k.val≤choices.length) (s out : ForestState)
    (inv : WellFormed choices a s)
    (ran : shake.slh.parallel.sign_loop6 it k a choices s.1 s.2.1 s.2.2 sub lo=ok out) : WellFormed choices a out := by
  unfold shake.slh.parallel.sign_loop6 at ran
  let I := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
  apply loop_normal _ (fun q : I × ForestState => q.1.iter.end.val-q.1.iter.start.val)
    (fun q => 0<q.1.step_by.val ∧ WellFormed choices a q.2) _ _ _ _ _ ran
  · rintro ⟨cursor,js,ms,start⟩ ⟨width,good⟩ flow step
    dsimp only at width good step ⊢
    rw [forestGroup_source] at step
    obtain ⟨⟨opt,next⟩,read,info,ends,stride⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec cursor width)
    rw [read,bind_ok] at step
    by_cases live : cursor.iter.start.val<cursor.iter.end.val
    · simp only [ite_eq_left live] at info
      obtain ⟨tag,inc⟩ := info
      simp only [tag] at step
      obtain ⟨s1,valid,ret⟩ := forestGroup_sound k choices a sub lo cursor.iter.start ha small size (js,ms,start) good (fun s => ok (cont (next,s))) flow step
      cases Result.ok_injective ret
      try dsimp only
      exact ⟨⟨(by rw [stride];exact width),valid⟩,by rw [ends,inc];omega⟩
    · simp only [ite_eq_right live] at info
      simp only [info.1] at step
      cases Result.ok_injective step
      exact good
  · exact ⟨positive,inv⟩

/-- The full FORS queue call made by each production setup policy. -/
def ForestCall (p : params.Params) (pol : Policy) (d : Draft) : Prop :=
  let empty := alloc.vec.Vec.new shake.slh.parallel.ForsSplitMeta
  let out := ok (d.jobs,d.fors_split_meta,d.fors_split_count)
  let iter := ⟨0#u32,p.k⟩
  let k := UScalar.cast .Usize p.k
  match pol with
  | .eight => ∃ initial sub lo, shake.slh.parallel.sign_loop4 iter p.a d.fors_indices initial
      d.fors_stride empty 0#usize lo sub = out
  | .scalar => ∃ initial sub lo, shake.slh.parallel.sign_loop8 iter p.a d.fors_indices initial
      d.fors_stride empty 0#usize sub lo = out
  | .vertical => ∃ initial sub lo, shake.slh.parallel.sign_loop6 ⟨⟨0#usize,k⟩,shake256.parallel.WIDTH⟩
      k p.a d.fors_indices initial empty 0#usize sub lo=out

def Normal {A : Type} (r : Result A) (P : A → Prop) := ∀ a, r = ok a → P a

theorem normal_bind {A B} (r : Result A) (f : A → Result B) (P : B → Prop)
    (next : ∀ a, r=ok a → Normal (f a) P) : Normal (r >>= f) P := by
  intro b returned
  obtain ⟨a,call,tail⟩ := split_normal _ _ _ returned
  exact next a call b tail

theorem normal_if {A} (p : Prop) [Decidable p] (a b : Result A) (P : A → Prop)
    (l : Normal a P) (r : Normal b P) : Normal (if p then a else b) P := by split <;> assumption

theorem normal_ok {A} (a : A) (P : A → Prop) (h : P a) : Normal (ok a) P :=
  fun _ eq => Result.ok_injective eq ▸ h

theorem prepared_forest_call (N : Usize) (p : params.Params) (md : Slice U8) (tree : U64) (leaf : U32)
    (pol : Policy) (draft : Draft) (built : prepare N p md tree leaf = ok (some (pol,draft))) :
    ForestCall p pol draft := by
  let P : Option (Policy × Draft) → Prop
    | none => True
    | some (q,d) => ForestCall p q d
  have width : shake256.parallel.WIDTH.val ≠ 0 := by decide +kernel
  have valid : Normal (prepare N p md tree leaf) P := by
    unfold prepare throughSetup
    simp only [lift,core.iter.traits.iterator.Iterator.step_by.trait_default,
      core.iter.traits.iterator.Iterator.step_by.default,width,ite_false,bind_ok]
    repeat' first
      | exact normal_ok _ _ True.intro
      | exact normal_ok _ _ ⟨_,_,_,by assumption⟩
      | apply normal_if
      | apply normal_bind; intro v hv; try (guard_hyp v : _ × _ × _; rcases v with ⟨_,_,_⟩)
  exact valid _ built

theorem prepared_forest_of_length (N : Usize) (p : params.Params) (ha : p.a.val≤14)
    (small : p.k.val≤35) (md : Slice U8) (tree : U64) (leaf : U32) (pol : Policy) (draft : Draft)
    (size : draft.fors_indices.length=p.k.val)
    (built : prepare N p md tree leaf = ok (some (pol,draft))) :
    ForestLayout draft.fors_indices p.a draft.fors_split_meta.val draft.fors_split_count.val := by
  have call := prepared_forest_call N p md tree leaf pol draft built
  have count : draft.fors_indices.length≤35 := size ▸ small
  have init (js) : WellFormed draft.fors_indices p.a (js,alloc.vec.Vec.new _,0#usize) := .nil
  cases pol with
  | eight =>
    obtain ⟨js,sub,lo,ran⟩ := call
    exact wideTree_run draft.fors_indices p.a draft.fors_stride sub lo p.k ha size.ge count _ _ (init js) ran
  | scalar =>
    obtain ⟨js,sub,lo,ran⟩ := call
    exact scalarTree_run draft.fors_indices p.a draft.fors_stride sub lo p.k ha size.ge count _ _ (init js) ran
  | vertical =>
    obtain ⟨js,sub,lo,ran⟩ := call
    exact forestGroup_run _ (by change 0<shake256.parallel.WIDTH.val;decide +kernel)
      _ draft.fors_indices p.a sub lo ha count (by simpa only [U32.cast_Usize_val_eq] using size.ge)
      _ _ (init js) ran

/-- Every metadata item is a decoded FIPS sibling with a full contiguous
input interval contained in the production split allocation. -/
theorem ForestLayout.record {choices a xs total} (layout : ForestLayout choices a xs total) :
    ∀ m∈xs, m.tree.val<choices.length ∧ m.height.val<a.val ∧ m.sub_h.val<m.height.val ∧
      m.root_idx.val=_root_.slhdsa.ForsDriver.sibling choices.slice a m.tree.val m.height.val ∧
      m.chunks.val=2^(m.height.val-m.sub_h.val) ∧ m.slot_start.val+m.chunks.val ≤ total := by
  induction layout with
  | nil => simp
  | @push xs start prev recd live field lower root base chunks ih =>
    intro m mem
    rcases List.mem_append.mp mem with old|last
    · obtain ⟨t,h,l,r,c,fit⟩ := ih m old
      exact ⟨t,h,l,r,c,by omega⟩
    · obtain rfl : m=recd := by simpa using last
      exact ⟨live,field,lower,root,chunks,by rw [base]⟩

theorem ForestLayout.intervals {choices a xs total} (layout : ForestLayout choices a xs total) :
    xs.flatMap (fun m => List.range' m.slot_start.val m.chunks.val) = List.range total := by
  induction layout with
  | nil => rfl
  | @push xs start prev recd live field lower root base chunks ih =>
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,ih,base,List.range_eq_range']
    rw [←List.range'_append]
    simp

/-- For a well-formed FIPS digest, every successful production setup allocates
split-FORS inputs in order and records the mathematical sibling of each row. -/
theorem prepared_forest {N : Usize} (p : params.Params) (valid : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (length : md.length=(_root_.slhdsa.Shake.params (nativeParams p)).mdBytes)
    (tree : U64) (leaf : U32) (pol : Policy) (draft : Draft)
    (built : prepare N p md tree leaf = ok (some (pol,draft))) :
    ForestLayout draft.fors_indices p.a draft.fors_split_meta.val draft.fors_split_count.val := by
  have dims := prepared_inputs p valid.valid.hp_le md tree leaf pol draft built
  have aMax : p.a.val≤14 := valid.valid.a_le
  have aPos : 1≤p.a.val := valid.valid.a_pos
  have bits : p.k.val*p.a.val ≤ 8*md.length := by
    change md.length=(p.k.val*p.a.val+7)/8 at length
    omega
  obtain ⟨choices,ran,_,size,_⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.base_2b_spec md p.a
    (UScalar.cast .Usize p.k) (by omega) (by simpa using bits))
  have same := Result.ok_injective (ran.symm.trans dims.2.1)
  exact prepared_forest_of_length N p aMax valid.valid.k_le md tree leaf pol draft
    (by simpa only [←same,U32.cast_Usize_val_eq] using size) built

end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.ForestLayout.record
#print axioms NativeSigner.slhdsa.WorkerSetup.ForestLayout.intervals
#print axioms NativeSigner.slhdsa.WorkerSetup.prepared_forest

#print axioms NativeSigner.slhdsa.WorkerSetup.group_lanes_length
