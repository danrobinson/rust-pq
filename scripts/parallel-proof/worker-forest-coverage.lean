/-- Every FORS split metadata field obtains its correctly positioned native
ticket. The retained prefix carries prior XMSS/leaf tickets across FORS. -/
structure Coverage (d : WorkerSetup.Draft) (initial : List shake.slh.parallel.WorkItem)
    (s : WorkerSetup.ForestState) : Prop where
  retained : initial.Sublist s.1.val
  layout : WorkerSetup.WellFormed d.fors_indices specialization.p.a s
  children : ∀ m∈s.2.1.val, ∀ c<m.chunks.val, ∃ job∈s.1.val,
    (Key.forsSplit (m.slot_start.val+c),NodePosition.fors (m.root_idx.val*m.chunks.val+c) m.sub_h.val)∈positions d job

private theorem coverage_extend {d initial} {js js' : Tickets} {ms n} (old : Coverage d initial (js,ms,n))
    (extra : js.val <+: js'.val) : Coverage d initial (js',ms,n) where
  retained := old.retained.trans extra.sublist
  layout := old.layout
  children := by
    intro m hm c hc
    obtain ⟨job,mem,pos⟩ := old.children m hm c hc
    exact ⟨job, extra.subset mem,pos⟩

private theorem coverage_split {d initial} {js js' : Tickets} {ms ms' : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta}
    {start last : Usize} {root sub level split weight : U32} {chunks : Usize} {t : U32}
    (old : Coverage d initial (js,ms,start))
    (newRows : js'.val=js.val++(List.range chunks.val).map (forsChunk root split sub weight start))
    (newMeta : ms'.val=ms.val++[⟨t,level,root,sub,start,chunks⟩])
    (pos : t.val<d.fors_indices.length) (height : level.val<specialization.p.a.val) (lower : sub.val<level.val)
    (rootEq : root.val=_root_.slhdsa.ForsDriver.sibling d.fors_indices.slice specialization.p.a t.val level.val)
    (width : chunks.val=2^split.val) (delta : split.val=level.val-sub.val) (size : last.val=start.val+chunks.val)
    (room : root.val*2^split.val+chunks.val≤2^32) : Coverage d initial (js',ms',last) := by
  have prior : js.val<+:js'.val := ⟨_,newRows.symm⟩
  refine ⟨old.retained.trans prior.sublist,?_,?_⟩
  · change WorkerSetup.ForestLayout _ _ ms'.val last.val
    rw [newMeta,size]
    exact .push old.layout _ pos height lower rootEq rfl (by rwa [←delta])
  · intro m member c hc
    rw [newMeta,List.mem_append] at member
    rcases member with prev | pushed
    · obtain ⟨job,existsJob,owned⟩ := old.children m prev c hc
      exact ⟨job,prior.subset existsJob,owned⟩
    · obtain rfl := List.mem_singleton.mp pushed
      change c<chunks.val at hc
      refine ⟨forsChunk root split sub weight start c,?_,?_⟩
      · rw [newRows,List.mem_append]
        exact Or.inr (List.mem_map_of_mem (List.mem_range.mpr hc))
      · have cap : start.val+c < 2^UScalarTy.Usize.numBits := by
          have : last.val<2^UScalarTy.Usize.numBits := last.bv.isLt
          omega
        have index : root.val*2^split.val+c<2^32 := by omega
        change (_,_)∈[(_,NodePosition.fors ((root.val*2^split.val+c)%2^32) sub.val)]
        change (Key.forsSplit (start.val+c),NodePosition.fors (root.val*chunks.val+c) sub.val) ∈
          [(Key.forsSplit ((start.val+c)%_),NodePosition.fors ((root.val*2^split.val+c)%2^32) sub.val)]
        rw [Nat.mod_eq_of_lt index,Nat.mod_eq_of_lt cap,width]
        exact List.mem_singleton_self _

private theorem coverage_batch {d initial} {js js' : Tickets} {ms ms' : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta}
    {start last first active chunks : Usize} {j sub weight : U32}
    (old : Coverage d initial (js,ms,start))
    (queue : js'.val=js.val++(List.range chunks.val).map (batchChunk first active j sub start chunks weight))
    (metas : WorkerSetup.GroupRows d.fors_indices specialization.p.a j sub first chunks start ms ms' active.val)
    (layout : WorkerSetup.ForestLayout d.fors_indices specialization.p.a ms'.val last.val)
    (small : first.val+active.val≤35) (ha : j.val≤14) (lower : sub.val≤j.val)
    (count : chunks.val=2^(j.val-sub.val)) : Coverage d initial (js',ms',last) := by
  have prior : js.val<+:js'.val := ⟨_,queue.symm⟩
  refine ⟨old.retained.trans prior.sublist,layout,?_⟩
  intro m member c inside
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp member
  change i<ms'.val.length at hi
  have atM : ms'.val[i]?=some m := by simp [List.getElem?_eq_getElem hi,e]
  by_cases oldMem : i<ms.val.length
  · have eq := metas.2.1.getElem oldMem
    have em : m∈ms.val := by rw [←e,←eq];exact List.getElem_mem _
    obtain ⟨job,hj,pos⟩ := old.children m em c inside
    exact ⟨job,prior.subset hj,pos⟩
  · let l := i-ms.val.length
    have iv : ms.val.length+l=i := by dsimp [l];omega
    have live : l<active.val := by have length := metas.1;omega
    obtain ⟨row,whereAt,tree,height,subheight,root,offset,cnum⟩ := metas.2.2 l live
    rw [iv,atM] at whereAt
    cases Option.some.inj whereAt
    rw [cnum] at inside
    refine ⟨batchChunk first active j sub start chunks weight c,?_,?_⟩
    · rw [queue,List.mem_append]
      exact Or.inr (List.mem_map_of_mem (List.mem_range.mpr inside))
    · have fc : (UScalar.cast .U16 first).val=first.val := by scalar_tac
      have ac : (UScalar.cast .U8 active).val=active.val := by scalar_tac
      have jc : (UScalar.cast .U8 j).val=j.val := by scalar_tac
      have zc : (UScalar.cast .U8 sub).val=sub.val := by scalar_tac
      have maxPow := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j.val-sub.val≤14)
      have cc : c<2^32 := by rw [count] at inside;omega
      simp only [positions,batchChunk,fc,ac,jc,zc,List.mem_flatMap,List.mem_singleton,List.mem_range]
      refine ⟨l,live,?_⟩
      change (Key.forsSplit (m.slot_start.val+c),NodePosition.fors (m.root_idx.val*m.chunks.val+c) m.sub_h.val) =
        (.forsSplit (start.val+l*chunks.val+c%2^32),.fors
          (_root_.slhdsa.ForsDriver.sibling d.fors_indices.slice specialization.p.a (first.val+l) j.val*
            2^(j.val-sub.val)+c%2^32) sub.val)
      rw [Nat.mod_eq_of_lt cc,offset,root,cnum,count,subheight]
