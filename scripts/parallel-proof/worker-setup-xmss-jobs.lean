namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result
open _root_.slhdsa.ParallelRawChunks (offset)
open _root_.slhdsa.ParallelXmssTicket (depth root)
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option maxHeartbeats 450000

def selectedIndex (layers : alloc.vec.Vec (address.Adrs × U32)) (j : Nat) : U32 :=
  (layers.val[j]?.map Prod.snd).getD 0#u32

def ChunkAt (layers : alloc.vec.Vec (address.Adrs × U32)) (w i c : Nat) (job : shake.slh.parallel.WorkItem) :=
  ∃ l x z s, job.kind=.XmssSubtree l x z s ∧ l.val=i/w ∧
    x.val = root (selectedIndex layers (i/w)).val (i%w)*2^depth w (i%w)+c ∧
    z.val=(i%w)-depth w (i%w) ∧ s.val=offset w i+c

structure XmssJobs (layers : alloc.vec.Vec (address.Adrs × U32)) (w q : Nat)
    (jobs : alloc.vec.Vec shake.slh.parallel.WorkItem) : Prop where
  length : jobs.val.length=offset w q
  covers : ∀ i<q, ∀ c<2^depth w (i%w), ∃ job∈jobs.val, ChunkAt layers w i c job
  origins : ∀ job∈jobs.val, ∃ i<q, ∃ c<2^depth w (i%w), ChunkAt layers w i c job

  ordered : jobs.val.map destination=(List.range (offset w q)).map _root_.slhdsa.WorkerSetup.Destination.xmss

/-- The entire actual XMSS prefix issues exactly the FIPS child-node
coordinates at the prefix offsets computed by the native reducer. -/
theorem XmssEmitted.jobs {layers w n js} (issued : XmssEmitted layers w n js)
    (positive : 0<w) (narrow : w≤9) (limit : n≤22*9)
    (digits : ∀ j<layers.length, (selectedIndex layers j).val < 2^w) : XmssJobs layers w n js := by
  induction issued with
  | nil =>
    exact ⟨by simp [offset,_root_.slhdsa.ParallelRawChunks.slots,alloc.vec.Vec.new],
      by simp,by simp [alloc.vec.Vec.new],by simp [offset,_root_.slhdsa.ParallelRawChunks.slots,alloc.vec.Vec.new]⟩
  | @row q js history j li h r sp z weight start count out lookup layer level rootIdx split sub whereAt amount run ih =>
    have former := ih (by omega)
    have picked : selectedIndex layers j.val=li.2 := by simp [selectedIndex,lookup]
    have live : j.val<layers.length := List.getElem?_eq_some_iff.mp lookup |>.choose
    have bound := digits j.val live
    rw [picked] at bound
    have shiftFits : sp.val≤9 := by
      rw [split,←level];unfold depth
      have := Nat.mod_lt q positive;omega
    have maxIndex : r.val < 512 := by
      rw [rootIdx,root]
      have below := Nat.div_le_self li.2.val (2^h.val)
      have power := Nat.pow_le_pow_right (by decide : 0 < 2) narrow
      exact Nat.xor_lt_two_pow (show li.2.val/2^h.val<2^9 by omega) (by decide : 1<2^9)
    have countEq : count.val=2^sp.val := by rw [split,amount]
    have powLe := Nat.pow_le_pow_right (by decide : 0<2) shiftFits
    have roomIdx : r.val*2^sp.val+count.val≤2^32 := by
      have cap := Nat.mul_le_mul maxIndex.le powLe
      rw [countEq];omega
    have succ : offset w (q+1)=offset w q+2^depth w (q%w) := by
      simp [offset,_root_.slhdsa.ParallelRawChunks.slots,List.range_succ,_root_.slhdsa.ParallelRawChunks.group]
    have space : offset w (q+1)≤Usize.max := by
      have cap := _root_.slhdsa.ParallelRawChunks.capacity w (q+1) positive narrow
      change _root_.slhdsa.ParallelRawChunks.offset w (q+1) ≤ _ at cap
      have platform : 2^32-1≤Usize.max := by agrind
      omega
    have sRoom : start.val+count.val≤Usize.max := by rwa [succ,level,←amount,←whereAt] at space
    obtain ⟨full,done,items⟩ := _root_.slhdsa.spec_imp_exists
      (chunk_queue j r sp z weight start count js (by omega) roomIdx sRoom (by rw [former.length,←whereAt];exact sRoom))
    have eq := Result.ok_injective (run.symm.trans done)
    rw [←eq] at items
    have layerFit : (UScalar.cast .U16 j).val=j.val := by
      have qbound := Nat.div_le_self q w
      scalar_tac
    have chunk (c : Nat) (hc : c<count.val) : ChunkAt layers w q c (chunkJob j r sp z weight start c) := by
      have idxBound : r.val*2^sp.val+c<2^32 := by omega
      have slotBound : start.val+c < 2^UScalarTy.Usize.numBits := by scalar_tac
      refine ⟨_,_,_,_,rfl,layerFit.trans layer.symm,?_,?_,?_⟩
      · change (r.val*2^sp.val+c)%2^32=_
        rw [Nat.mod_eq_of_lt idxBound,layer,level,picked,←rootIdx,←split]
      · rw [level,←split];exact sub
      · change (start.val+c)%2^UScalarTy.Usize.numBits=_
        rw [Nat.mod_eq_of_lt slotBound,whereAt]
    refine ⟨?_,?_,?_,?_⟩
    · rw [items,List.length_append,List.length_map,List.length_range',former.length,succ,level,amount]
    · intro i hi c hc
      by_cases old : i<q
      · obtain ⟨job,mem,geo⟩ := former.covers i old c hc
        exact ⟨job,by rw [items];exact List.mem_append_left _ mem,geo⟩
      · have isLast : i=q := by omega
        subst i
        have inside : c<count.val := by simpa only [amount,level] using hc
        refine ⟨_,?_,chunk c inside⟩
        rw [items]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨c,by simpa only [←List.range_eq_range'] using List.mem_range.mpr inside,rfl⟩)
    · intro job mem
      rw [items] at mem
      rcases List.mem_append.mp mem with early|late
      · obtain ⟨i,hi,c,hc,geo⟩ := former.origins job early
        exact ⟨i,by omega,c,hc,geo⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp late
        have inside : c<count.val := List.mem_range.mp (by simpa only [←List.range_eq_range'] using hc)
        exact ⟨q,by omega,c,by simpa only [amount,level] using inside,chunk c inside⟩
    · rw [items,List.map_append,former.ordered,succ,List.range_add,List.map_append]
      congr 1
      rw [←List.range_eq_range',level,←amount]
      simp only [List.map_map]
      apply List.map_congr_left
      intro c mem
      obtain ⟨l,x,z,s,kind,_,_,_,slot⟩ := chunk c (List.mem_range.mp mem)
      simp [Function.comp_def,destination,kind,slot]


end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.XmssEmitted.jobs
