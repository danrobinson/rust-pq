private theorem HEIGHT_tally (a : U32) (stride : Usize) (sub t idx j : U32) (s : ForestState) :
    Sends (fun k => HEIGHT a stride sub t idx j s k) (fun out => fieldCount out=fieldCount s+1) := by
  intro T finish out ran
  obtain ⟨js,ms,start⟩ := s
  unfold HEIGHT at ran
  iterate 3 (obtain ⟨_,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran)
  simp only [lift,bind_ok] at ran
  obtain ⟨root,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran
  PICK_DELTA
  by_cases zero : split=0#u32
  · simp only [zero,ite_true,lift,bind_ok] at ran
    iterate 4 (obtain ⟨_,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran)
    obtain ⟨jobs,push,ret⟩ := WorkerSetup.split_normal _ _ _ ran
    refine ⟨_,?_,ret⟩
    have wrote := count_single push
    change writeCount jobs.val=writeCount js.val+1 at wrote
    simp only [fieldCount,wrote]
    omega
  · simp only [zero,ite_false,lift,bind_ok] at ran
    obtain ⟨chunks,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨next,add,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨ms1,mpush,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨weight,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran
    obtain ⟨jobs,call,ret⟩ := WorkerSetup.split_normal _ _ _ ran
    refine ⟨_,?_,ret⟩
    have wrote := scalar_chunks_size chunks sub root split start weight js jobs call
    simp only [fieldCount,wrote,WorkerSetup.push_normal _ _ _ mpush,List.length_append,List.length_singleton,
      WorkerSetup.add_value add]
    omega

private theorem TREE_mass (a : U32) (choices : alloc.vec.Vec U32) (stride : Usize) (sub lo k : U32)
    (depth : lo.val≤a.val) (s out : ForestState)
    (ran : shake.slh.parallel.LOOP ⟨0#u32,k⟩ a choices s.1 stride s.2.1 s.2.2 ARGS=ok out) :
    fieldCount out=fieldCount s+(k.val : Int)*TOTAL := by
  unfold shake.slh.parallel.LOOP at ran
  have whole := count_range (fun (it,js,ms,n) => shake.slh.parallel.LOOP.body a choices stride ARGS it js ms n) (fun t state f => TREE a choices stride ARGS t state f)
    (by rintro it ⟨js,ms,start⟩; exact TREE_source _ _ _ _ _ _ _ _ _) 0#u32 k (Nat.zero_le _)
    fieldCount (WEIGHT)
  have eq := whole (by
    intro t _ state T finish result action
    obtain ⟨js,ms,start⟩ := state
    unfold TREE at action
    simp only [lift,bind_ok] at action
    obtain ⟨idx,_,action⟩ := WorkerSetup.split_normal _ _ _ action
    LOW_COST
    obtain ⟨⟨jobs,ms1,last⟩,inner,ret⟩ := WorkerSetup.split_normal _ _ _ action
    refine ⟨_,?_,ret⟩
    unfold shake.slh.parallel.LOOP_loop0 at inner
    have cost := count_range (fun (it,js,ms,n) => shake.slh.parallel.LOOP_loop0.body a stride sub t idx it js ms n) (fun j st f => HEIGHT a stride sub t idx j st f)
      (by rintro it ⟨old,rows,first⟩;exact HEIGHT_source _ _ _ _ _ _ _ _ _)
      lo a depth fieldCount 1 (fun j _ st => HEIGHT_tally a stride sub t idx j st) (_ : ForestState) _ inner
    push_cast at cost ⊢
    SIMPLIFY_COST
    omega) s out ran
  push_cast at eq ⊢
  simpa [show (0#u32).val=0 from by decide] using eq
