/-- A deliberately coarse architecture-independent ceiling on the length of
the actual mixed queue. Each height contributes at most 2^14 chunk tickets,
and each tree or SIMD group contributes at most one additional low ticket. -/
theorem prepared_ticket_budget {N} (p : params.Params) (valid : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (tree : U64) (leaf : U32) (bound : leaf.val<2^p.hp.val)
    (pol : Policy) (d : Draft) (built : prepare N p md tree leaf=ok (some (pol,d))) :
    d.jobs.val.length≤22*9*512+22+35*(14*16384+2) := by
  obtain ⟨xs,initial,path⟩ := prepared_xmss_prefix p valid md tree leaf bound pol d built
  obtain ⟨nodes,shape,eq⟩ := initial.source
  have small : p.hp.val≤9 := valid.valid.hp_le
  have positive : 0<p.hp.val := valid.valid.hp_pos
  have count : p.d.val≤22 := valid.valid.d_le
  have lower : 2≤p.d.val := valid.valid.d_ge
  have trees : p.k.val≤35 := valid.valid.k_le
  have ha : p.a.val≤14 := valid.valid.a_le
  have leaves := (prepared_dimensions p (by omega) ha md tree leaf pol d built).1
  have tab := (prepared_inputs p small md tree leaf pol d built).1
  have len : d.layers1.val.length=p.d.val := by simpa [nativeLayers,alloc.vec.Vec.length] using tab.1
  have cap := _root_.slhdsa.ParallelRawChunks.capacity p.hp.val (p.d.val*p.hp.val) positive small
  change _root_.slhdsa.ParallelRawChunks.offset _ _≤_ at cap
  have before : xs.val.length≤22*9*512+22 := by
    rw [eq,List.length_append,List.length_map,List.length_range,shape.length,len]
    have mul := Nat.mul_le_mul count small
    omega
  have width : 0 < shake256.parallel.WIDTH.val := by decide +kernel
  cases pol with
  | eight =>
    obtain ⟨_,_,grouped,sub,low,rest⟩ := path
    have groups := budget_3 (by exact width) low
    have heights := budget_4 ha rest
    simp only [U32.cast_Usize_val_eq,Nat.mul_one] at groups heights
    omega
  | vertical =>
    obtain ⟨_,_,sub,rest⟩ := path
    have heights := budget_6 ha (by exact width) rest
    simp only [U32.cast_Usize_val_eq] at heights
    omega
  | scalar =>
    obtain ⟨sub,rest⟩ := path
    have heights := budget_8 ha rest
    change d.jobs.val.length≤xs.val.length+(p.k.val-0)*229377 at heights
    omega

/-- The limit sent to the source pool permits phase-one work allocation and
both per-worker exhaustion fetches without wrapping a supported usize. -/
theorem prepared_ticket_room {N} (p : params.Params) (valid : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (tree : U64) (leaf : U32) (bound : leaf.val<2^p.hp.val)
    (pol : Policy) (d : Draft) (built : prepare N p md tree leaf=ok (some (pol,d)))
    (workers : Nat) (pool : workers≤max 1 d.jobs.val.length) :
    d.jobs.val.length+workers+workers<2^System.Platform.numBits := by
  have size := prepared_ticket_budget p valid md tree leaf bound pol d built
  have bits : 32≤System.Platform.numBits := by have := System.Platform.numBits_eq;omega
  have capacity := Nat.pow_le_pow_right (by decide : 0<2) bits
  omega

end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.prepared_ticket_budget
#print axioms NativeSigner.slhdsa.WorkerSetup.prepared_ticket_room
