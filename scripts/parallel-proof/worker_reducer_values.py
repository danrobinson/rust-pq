"""Link the generated native reduction loops to their byte-level specifications."""

REDUCER_VALUES = """
namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std ControlFlow Result

theorem frozen_fors_pack {N : Usize} (ops : Ops Option Result)
    (get : ∀ {T : Type} (v : Option T), ops.get v = ok v)
    (loops : ∀ {A B : Type} (f : A → Result (ControlFlow A B)), ops.runLoop f = loop f)
    (iter : core.slice.iter.Iter (Option (Array U8 N))) (v : alloc.vec.Vec U8) :
    interpreted.reduce_loop1 ops iter v = _root_.slhdsa.ParallelForestPack.pack_fors_loop iter v := by
  simp [interpreted.reduce_loop1, _root_.slhdsa.ParallelForestPack.pack_fors_loop,
    loops, interpreted.reduce_loop1.body, _root_.slhdsa.ParallelForestPack.pack_fors_loop.body,
    get, _root_.slhdsa.ParallelSignJoin.readCell]
  congr 1
  funext x
  congr 1
  funext pair
  rcases pair with ⟨o,it⟩
  cases o <;> rfl

/-- One generated root-walk iteration, including its native hash and address fields. -/
theorem native_root_climb_body {Cell : Type → Type} (ops : Ops Cell Result)
    {N : Usize} (hp : Usize) (seed : Array U8 N) (auth : alloc.vec.Vec (Array U8 N))
    (j : Usize) (a : address.Adrs) (it : core.ops.range.Range U32) (node : Array U8 N) (idx : U32) :
    interpreted.reduce_loop3_loop0.body ops hp seed auth j a it node idx =
      @_root_.slhdsa.ParallelRootWalk.all_roots_loop0_loop0.body
        (_root_.slhdsa.ParallelRootWalk.hosted _root_.slhdsa.WorkerCrypto.rootHost)
        N hp seed auth j (nativeAddress a) it node idx := by
  unfold interpreted.reduce_loop3_loop0.body _root_.slhdsa.ParallelRootWalk.all_roots_loop0_loop0.body
  congr 1
  funext pair
  rcases pair with ⟨o,next⟩
  cases o with
  | none => rfl
  | some h =>
    have same {T : Type} (x : Result T) : (liftM x : Result T) = x := rfl
    have unwrap {A B : Type} (x : A) (f : A → Result B) : (ok x >>= f) = f x := by simp
    simp only [unwrap,same,address.Adrs.with_word2,address.Adrs.with_word3,
      _root_.slhdsa.address.Adrs.with_word2,_root_.slhdsa.address.Adrs.with_word3,
      shake.xmss.hash2,_root_.slhdsa.WorkerCrypto.hash,nativeAddress,bind_ok]
    rfl

theorem native_root_climb {Cell : Type → Type} (ops : Ops Cell Result)
    (loops : ∀ {A B : Type} (f : A → Result (ControlFlow A B)), ops.runLoop f = loop f)
    {N : Usize} (it : core.ops.range.Range U32) (hp : Usize) (seed : Array U8 N)
    (auth : alloc.vec.Vec (Array U8 N)) (j : Usize) (a : address.Adrs) (node : Array U8 N) (idx : U32) :
    interpreted.reduce_loop3_loop0 ops it hp seed auth j a node idx =
      @_root_.slhdsa.ParallelRootWalk.all_roots_loop0_loop0
        (_root_.slhdsa.ParallelRootWalk.hosted _root_.slhdsa.WorkerCrypto.rootHost)
        N it hp seed auth j (nativeAddress a) node idx := by
  simp only [interpreted.reduce_loop3_loop0,_root_.slhdsa.ParallelRootWalk.all_roots_loop0_loop0,
    loops,native_root_climb_body]

/-- Packing a snapshot of the published direct slots produces the FIPS FORS signature. -/
theorem frozen_fors_fips {N : Usize} (ops : Ops Option Result)
    (get : ∀ {T : Type} (v : Option T), ops.get v = ok v)
    (loops : ∀ {A B : Type} (f : A → Result (ControlFlow A B)), ops.runLoop f = loop f)
    (p : _root_.slhdsa.params.Params) (hp : _root_.slhdsa.PN p N)
    (cells : alloc.vec.Vec (Option (Array U8 N))) (md sk pk : Spec.Bytes) (a : Spec.Adrs)
    (count : cells.length=p.k.val*(1+p.a.val))
    (published : ∀ j<cells.length, ∃ row, cells.val[j]! = some row ∧
      _root_.slhdsa.bytes row.val=(_root_.ParallelCached.forsRows (_root_.slhdsa.Shake.params p) md sk pk a)[j]!) :
    (do let cap ← _root_.slhdsa.params.Params.fors_sig_bytes p
        let it ← core.slice.Slice.iter cells.deref
        interpreted.reduce_loop1 ops it (alloc.vec.Vec.with_capacity U8 cap))
      ⦃ out => _root_.slhdsa.bytes out.val=Spec.forsSign (_root_.slhdsa.Shake.params p) md sk pk a ⦄ := by
  simp only [frozen_fors_pack ops get loops]
  exact _root_.slhdsa.ParallelForestPack.pack_fips p hp cells md sk pk a count published
open Aeneas.Data.Coinductive
open ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave ParallelWorkerCounterSafety ParallelWorkerFrozenReads
set_option maxHeartbeats 800000 in
theorem scheduled_tree_reads {N M : Usize} (base : Shared N) (refs : Slice (Physical N (Array U8 M)))
    (seed : Array U8 M) (a : address.Adrs) (root sub height : U32) (out : Array U8 M)
    (full : ∀ p ∈ refs.val, ∃ value, p.ref.read base = some value)
    (native : shakeReduction (Slice.from (refs.val.map fun p => p.ref.read base) (by simp)) seed a root sub height = ok out) :
    Reads base ((certifiedOps N).tree refs seed a root sub height).raw out := by
  unfold certifiedOps
  rw [raw_bind]
  apply (collect base refs.val full).bind
  have bound : refs.val.length ≤ Usize.max := by simp
  simp only [List.length_map,bound,reduceDIte,raw_lift,native,lifted_ok]
  exact .done _

private theorem physical_pack_aux {N : Usize} (base : Shared N) (rows : Slice (Physical N (Array U8 N)))
    (field : Nat → Spec.Bytes)
    (written : ∀ i (hi : i < rows.length), ∃ a, rows.val[i].ref.read base = some a ∧ _root_.slhdsa.bytes a.val=field i)
    (fits : rows.length*N.val ≤ Usize.max)
    (it : core.slice.iter.Iter (Physical N (Array U8 N))) (cur : alloc.vec.Vec U8)
    (same : it.slice=rows) (le : it.i≤rows.length)
    (len : cur.length=it.i*N.val) (prior : _root_.slhdsa.bytes cur.val=(List.range it.i).flatMap field) :
    ∃ out, Reads base (interpreted.reduce_loop1 (certifiedOps N) it cur).raw out ∧
      _root_.slhdsa.bytes out.val=(List.range rows.length).flatMap field := by
  have unroll : (interpreted.reduce_loop1 (certifiedOps N) it cur).raw =
      ((interpreted.reduce_loop1.body (certifiedOps N) it cur).raw >>= fun st =>
        match st with
        | .done result => pure result
        | .cont (next,acc) => (interpreted.reduce_loop1 (certifiedOps N) next acc).raw) := by
    unfold interpreted.reduce_loop1
    change runLoop (fun (x : core.slice.iter.Iter _ × alloc.vec.Vec U8) =>
        (interpreted.reduce_loop1.body (certifiedOps N) x.1 x.2).raw) (it,cur) = _
    rw [runLoop_unfold]
    congr 1
    funext st
    cases st with
    | done => rfl
    | cont pair => cases pair; rfl
  rw [unroll]
  by_cases more : it.i<rows.length
  · let next := {it with i:=it.i+1}
    have read : core.slice.iter.IteratorSliceIter.next it=ok (some rows.val[it.i],next) := by
      have inRange : it.i < it.slice.len.val := by simpa [same] using more
      simp [core.slice.iter.IteratorSliceIter.next,inRange,next,same,more,Slice.length]
    obtain ⟨a,full,value⟩ := written it.i more
    have cap := Nat.mul_le_mul_right N.val more
    rw [Nat.succ_mul] at cap
    obtain ⟨acc,append,saved,size⟩ := _root_.slhdsa.spec_imp_exists
      (_root_.slhdsa.util_extend_from_slice_u8_spec cur a.to_slice (by simpa [len] using cap.trans fits))
    obtain ⟨out,after,bytes⟩ := physical_pack_aux base rows field written fits next acc same
      (by change it.i+1 ≤ rows.length; omega) (by simp [size,len,next,Nat.succ_mul])
      (by simp [saved,_root_.slhdsa.bytes_append,Array.val_to_slice,prior,value,next,List.range_succ])
    refine ⟨out,?_,bytes⟩
    unfold interpreted.reduce_loop1.body
    simp only [read,raw_bind,raw_lift,lifted_ok,pure_bind,bind_assoc]
    apply (typed_load base _ _ full).bind
    have ret {A B : Type} (x : A) (k : A → Program (Shared N) B) : (ITree.ret x >>= k) = k x := itree_ret_bind x k
    simpa [ret,core.option.Option.expect,ofOption,lift,raw_bind,raw_lift,append,lifted_ok,pure_bind] using after
  · have read : core.slice.iter.IteratorSliceIter.next it=ok (none,it) := by
      simp [core.slice.iter.IteratorSliceIter.next,same,more,Slice.length]
    refine ⟨cur,?_,(show it.i=rows.length by omega) ▸ prior⟩
    unfold interpreted.reduce_loop1.body
    simp only [read,raw_bind,raw_lift,lifted_ok,pure_bind]
    exact .done _
termination_by rows.length-it.i
decreasing_by change rows.length-(it.i+1) < rows.length-it.i; omega

/-- The actual scheduled FORS packing loop, starting with Rust's empty buffer. -/
theorem physical_pack_fips {N : Usize} (base : Shared N) (p : _root_.slhdsa.params.Params)
    (hp : _root_.slhdsa.PN p N) (refs : Slice (Physical N (Array U8 N))) (cap : Usize)
    (md sk pk : Spec.Bytes) (a : Spec.Adrs) (count : refs.length=p.k.val*(1+p.a.val))
    (written : ∀ i (hi : i<refs.length), ∃ row, refs.val[i].ref.read base=some row ∧
      _root_.slhdsa.bytes row.val=(_root_.ParallelCached.forsRows (_root_.slhdsa.Shake.params p) md sk pk a)[i]!) :
    ∃ sig, Reads base (interpreted.reduce_loop1 (certifiedOps N) ⟨refs,0⟩
      (alloc.vec.Vec.with_capacity U8 cap)).raw sig ∧
      _root_.slhdsa.bytes sig.val=Spec.forsSign (_root_.slhdsa.Shake.params p) md sk pk a := by
  let rows := _root_.ParallelCached.forsRows (_root_.slhdsa.Shake.params p) md sk pk a
  have size : rows.length=refs.length := (_root_.ParallelCached.fors_length _ _ _ _ _).trans count.symm
  have fits : refs.length*N.val≤Usize.max := by
    have k : p.k.val≤35 := hp.valid.k_le
    have a : p.a.val≤14 := hp.valid.a_le
    have limit := Nat.mul_le_mul (Nat.mul_le_mul k (show 1+p.a.val≤15 by omega)) hp.le32
    rw [count]; scalar_tac
  obtain ⟨sig,reads,bytes⟩ := physical_pack_aux base refs (fun i => rows[i]!) written fits ⟨refs,0⟩
    (alloc.vec.Vec.with_capacity U8 cap) rfl (Nat.zero_le _) (by change 0=0*N.val; simp) rfl
  refine ⟨sig,reads,?_⟩
  rw [bytes,←_root_.ParallelCached.fors_bytes]
  have indices : (List.range refs.length).map (fun i => rows[i]!)=rows := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi hj
      have valid : i<refs.length := size ▸ hj
      simp [List.getElem?_eq_getElem hj]
  exact congrArg List.flatten indices

/-- Any normally returning scheduled execution of Rust's physical packing loop returns the
FIPS FORS bytes. Other certified workers may write or advance counters between loads. -/
theorem fors_pack_returned {N : Usize} (base last : Shared N) (p : _root_.slhdsa.params.Params)
    (hp : _root_.slhdsa.PN p N) (count cap : Usize) (size : count.val=p.k.val*(1+p.a.val))
    (md sk pk : Spec.Bytes) (a : Spec.Adrs)
    (written : ∀ i<count.val, ∃ row, base.cells (.forsDirect i)=some row ∧
      _root_.slhdsa.bytes row.val=(_root_.ParallelCached.forsRows (_root_.slhdsa.Shake.params p) md sk pk a)[i]!)
    (workers out : List (Program (Shared N) (alloc.vec.Vec U8))) (i : Nat)
    (position : workers[i]?=some (interpreted.reduce_loop1 (certifiedOps N)
      ⟨(physicalTable N Key.forsDirect _ (fun _ => rfl) count).deref,0⟩ (alloc.vec.Vec.with_capacity U8 cap)).raw)
    (safe : All workers) (run : Steps base workers last out) (sig : alloc.vec.Vec U8)
    (returned : out[i]? = some (.ret sig)) :
    _root_.slhdsa.bytes sig.val=Spec.forsSign (_root_.slhdsa.Shake.params p) md sk pk a := by
  let refs := (physicalTable N Key.forsDirect _ (fun _ => rfl) count).deref
  have length : refs.length=count.val := by simp [refs,physicalTable,Slice.length,alloc.vec.Vec.deref]
  obtain ⟨actual,checked,bytes⟩ := physical_pack_fips base p hp refs cap md sk pk a (length.trans size) (by
    intro j hj
    have valid : j<count.val := length ▸ hj
    obtain ⟨row,cell,data⟩ := written j valid
    refine ⟨row,?_,data⟩
    have which : refs.val[j] = physicalSlot N (.forsDirect j) := by
      simp [refs,physicalTable,alloc.vec.Vec.deref,alloc.vec.Vec.from_val,Slice.from_val,physicalSlot] <;> rfl
    rw [which]
    exact cell)
  exact (_root_.ParallelWorkerFrozenReads.returned safe run i position checked sig returned) ▸ bytes

/-- The three writes performed at the end of the source reducer use the three separate
physical allocation sites. Unrelated worker positions are preserved. -/
theorem physical_outputs {N : Usize} (h : Shared N) (sig : alloc.vec.Vec U8)
    (auth roots : alloc.vec.Vec (Array U8 N)) (l r : List (Program (Shared N) Unit))
    (fs : h.cells .sigFors=none) (as_ : h.cells .xmssAuth=none) (rs : h.cells .roots=none) :
    ∃ dest, Steps h (l ++ (publishOutputs (certifiedOps N) (physicalSlot N .sigFors)
        (physicalSlot N .xmssAuth) (physicalSlot N .roots) sig auth roots).raw :: r) dest
      (l ++ pure () :: r) ∧ dest.cells .sigFors=some sig ∧ dest.cells .xmssAuth=some auth ∧
      dest.cells .roots=some roots := by
  have ha : (slot N .xmssAuth).read ((slot N .sigFors).write sig h)=none := by
    simpa [slot,write] using as_
  have hr : (slot N .roots).read ((slot N .xmssAuth).write auth ((slot N .sigFors).write sig h))=none := by
    simpa [slot,write] using rs
  refine ⟨_,output_three_steps (slot N .sigFors) (slot N .xmssAuth) (slot N .roots)
    sig auth roots h l r fs ha hr,?_,?_,?_⟩ <;> rfl

end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.physical_outputs
#print axioms NativeSigner.slhdsa.WorkerEffects.scheduled_tree_reads
#print axioms NativeSigner.slhdsa.WorkerEffects.fors_pack_returned
#print axioms NativeSigner.slhdsa.WorkerEffects.frozen_fors_fips
#print axioms NativeSigner.slhdsa.WorkerEffects.native_root_climb
"""
