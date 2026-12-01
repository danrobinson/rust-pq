open ParallelWorkerHeap ParallelWorkerInterleave ParallelWorkerSplitCut ParallelDispatchWrites
def mergedIndex (p : _root_.slhdsa.params.Params) (m : shake.slh.parallel.ForsSplitMeta) :=
  m.tree.val*(1+p.a.val)+1+m.height.val

def mergedBytes {N} (p : _root_.slhdsa.params.Params) (seed : Array U8 N) (addr : address.Adrs)
    (sk : Spec.Bytes) (m : shake.slh.parallel.ForsSplitMeta) :=
  Spec.forsNode (_root_.slhdsa.Shake.params p) sk m.root_idx.val m.height.val (_root_.slhdsa.bytes seed.val)
    (_root_.slhdsa.adrsS (nativeAddress addr))

/-- Slot ranges and predecessor values of one actual split metadata record. -/
structure SplitInputs {N} (base : Shared N) (p : _root_.slhdsa.params.Params) (seed : Array U8 N)
    (addr : address.Adrs) (sk : Spec.Bytes) (slots : alloc.vec.Vec (Physical N (Array U8 N)))
    (m : shake.slh.parallel.ForsSplitMeta) : Prop where
  tree : m.tree.val<p.k.val
  height : m.height.val<p.a.val
  lower : m.sub_h.val≤m.height.val
  chunks : m.chunks.val=2^(m.height.val-m.sub_h.val)
  fits : m.slot_start.val+m.chunks.val ≤ slots.length
  room : (m.root_idx.val+1)*2^(m.height.val-m.sub_h.val)≤2^32
  children : ∀ c<m.chunks.val, ∃ v, (inputRows base slots).val[m.slot_start.val+c]! = some v ∧
      _root_.slhdsa.bytes v.val=Spec.forsNode (_root_.slhdsa.Shake.params p) sk
        (m.root_idx.val*m.chunks.val+c) m.sub_h.val (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr))

/-- The exact ordered split publications of the generated source. This segment may
be embedded into an arbitrary following reducer or complete callback. -/
theorem split_phase_segment {N A} (base : Shared N) (p : _root_.slhdsa.params.Params) (pn : _root_.slhdsa.PN p N)
    (seed : Array U8 N) (addr : address.Adrs) (sk : Spec.Bytes) (stride len : Usize)
    (strideOk : stride.val=1+p.a.val) (directSize : len.val=p.k.val*(1+p.a.val))
    (slots : alloc.vec.Vec (Physical N (Array U8 N))) (full : ∀ s ∈ slots.val, (s.ref.read base).isSome)
    (metadata : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (inputs : ∀ m∈metadata.val, SplitInputs base p seed addr sk slots m)
    (tail : Unit → Program (Shared N) A) :
    ∃ rows : shake.slh.parallel.ForsSplitMeta → Usize × Array U8 N,
      (∀ m ∈ metadata.val, (rows m).1.val=mergedIndex p m ∧
        _root_.slhdsa.bytes (rows m).2.val=mergedBytes p seed addr sk m) ∧
      Productive base (tail ()) ((interpreted.reduce_loop0 (certifiedOps N) ⟨metadata.deref,0⟩ stride addr seed
        (physicalTable N Key.forsDirect _ (fun _ => rfl) len) slots).raw >>= tail)
        (metadata.val.map fun m => splitItem N (rows m)) := by
  classical
  have total (m) (mem : m∈metadata.val) := native_split_row base p pn m slots full sk seed addr stride
    (inputs m mem).tree (inputs m mem).height strideOk (inputs m mem).lower (inputs m mem).chunks
    (inputs m mem).fits (inputs m mem).room (inputs m mem).children
  let rows := fun m => if hm : m∈metadata.val then (total m hm).choose else (0#usize,seed)
  have law (m) (hm : m∈metadata.val) :
      Reads base (splitRow (certifiedOps N) m slots seed addr stride).raw (rows m) ∧
        (rows m).1.val=mergedIndex p m ∧ _root_.slhdsa.bytes (rows m).2.val=mergedBytes p seed addr sk m := by
    simpa only [rows,dif_pos hm,mergedIndex,mergedBytes] using (total m hm).choose_spec
  have segment := split_segment base stride addr seed len slots rows ⟨metadata.deref,0⟩ tail (by
    intro m member
    have hm : m ∈ metadata.val := by simpa [_root_.slhdsa.vec_deref_val] using member
    have info := inputs m hm
    refine ⟨(law m hm).1,?_⟩
    rw [(law m hm).2.1,mergedIndex,directSize]
    have cap := Nat.mul_le_mul_right (1+p.a.val) info.tree
    rw [Nat.succ_mul] at cap
    have := info.height
    omega)
  exact ⟨rows,fun m hm => (law m hm).2,by simpa [_root_.slhdsa.vec_deref_val] using segment⟩

/-- Cut a normal arbitrary schedule at the point after the last split-FORS metadata record.
Each direct destination holds the native FIPS subtree specified by its record. -/
theorem split_phase_cut {N A} (base h last : Shared N) (p : _root_.slhdsa.params.Params) (pn : _root_.slhdsa.PN p N)
    (seed : Array U8 N) (addr : address.Adrs) (sk : Spec.Bytes) (stride len : Usize)
    (strideOk : stride.val=1+p.a.val) (directSize : len.val=p.k.val*(1+p.a.val))
    (slots : alloc.vec.Vec (Physical N (Array U8 N))) (full : ∀ s ∈ slots.val, (s.ref.read base).isSome)
    (metadata : alloc.vec.Vec shake.slh.parallel.ForsSplitMeta)
    (inputs : ∀ m∈metadata.val, SplitInputs base p seed addr sk slots m)
    (tail : Unit → Program (Shared N) A) (l r out : List (Program (Shared N) A)) (ext : Extends base h)
    (normal : ∀ t∈out, ∃ x, t=pure x) :
    let initial := l ++ ((interpreted.reduce_loop0 (certifiedOps N) ⟨metadata.deref,0⟩ stride addr seed
      (physicalTable N Key.forsDirect _ (fun _ => rfl) len) slots).raw >>= tail) :: r
    All initial → Steps h initial last out →
    ∃ mid left right, Steps h initial mid (left ++ tail () :: right) ∧
      Steps mid (left ++ tail () :: right) last out ∧
      ∀ m ∈ metadata.val, ∃ row, mid.cells (.forsDirect (mergedIndex p m))=some row ∧
        _root_.slhdsa.bytes row.val=mergedBytes p seed addr sk m := by
  intro initial safe run
  obtain ⟨rows,law,segment⟩ := split_phase_segment base p pn seed addr sk stride len strideOk directSize
    slots full metadata inputs tail
  obtain ⟨mid,left,right,first,rest,writes⟩ := segment.segment.cut l r ext safe run normal
  refine ⟨mid,left,right,first,rest,?_⟩
  intro m hm
  have val := law m hm
  have member : splitItem N (rows m) ∈ metadata.val.map (fun m => splitItem N (rows m)) :=
    List.mem_map.mpr ⟨m,hm,rfl⟩
  have saved := writes (splitItem N (rows m)) member
  change mid.cells (.forsDirect (rows m).1.val) = some (rows m).2 at saved
  rw [val.1] at saved
  exact ⟨(rows m).2,saved,val.2⟩
