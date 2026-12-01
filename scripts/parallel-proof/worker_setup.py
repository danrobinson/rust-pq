"""Expose the exact work queue and metadata supplied by the generated signer."""

import re
import textwrap

PREFIX = "shake.slh.parallel."
FIELDS = {
    "threads": "Std.Usize",
    "d": "Std.Usize",
    "hp": "Std.Usize",
    "k": "Std.Usize",
    "leaf_pk_count": "Std.Usize",
    "fors_stride": "Std.Usize",
    "xmss_slot_count": "Std.Usize",
    "fors_split_count": "Std.Usize",
    "jobs": "alloc.vec.Vec shake.slh.parallel.WorkItem",
    "layers1": "alloc.vec.Vec (address.Adrs × Std.U32)",
    "fors_indices": "alloc.vec.Vec Std.U32",
    "xmss_meta1": "alloc.vec.Vec shake.slh.parallel.XmssAuthMeta",
    "fors_split_meta": "alloc.vec.Vec shake.slh.parallel.ForsSplitMeta",
}

HEADER = """namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result ControlFlow
noncomputable section
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

inductive Policy where | eight | vertical | scalar deriving DecidableEq
"""


def setup_witness(generated):
    signer = generated.split("def " + PREFIX + "sign\n", 1)[1].split("\nend", 1)[0]
    body = signer.split("  := do\n", 1)[1].rstrip()
    branches = list(
        re.finditer(
            r"(?m)^( +)let \(s1, deref_mut_back\) ← lift \(alloc.vec.Vec.deref_mut (jobs\d+)\)"
            r".*?\n\1ok \(some signature3\)",
            body,
            re.S,
        )
    )
    if len(branches) != 3 or body.count("pool.execute") != 3:
        raise ValueError("unexpected number of planner branches")
    out = [HEADER, "structure Draft where\n", *(f"  {n} : {ty}\n" for n, ty in FIELDS.items())]
    prefix = body
    tails = []
    for m, policy in zip(branches, ("eight", "vertical", "scalar")):
        indent, jobs = m.groups()
        before = textwrap.dedent(m[0])
        (sorted_jobs,) = re.findall(r"let (jobs\d+) := deref_mut_back s2", before)
        start = before.index("let m ←")
        if not re.fullmatch(
            r"let \(s1, deref_mut_back\) ← lift \(alloc.vec.Vec.deref_mut jobs\d+\)\s+"
            r"let s2 ←\s+core.slice.Slice.sort_unstable_by\s+"
            r"\(shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering\s+"
            r"N\) s1 \(\)\s+",
            before[:start],
        ):
            raise ValueError("unexpected sort comparator or operands")
        after = before[start:].replace(f"let {sorted_jobs} := deref_mut_back s2\n", "")
        if re.search(rf"\b{jobs}\b", after):
            raise ValueError("worker also consumes unsorted tickets")
        after = re.sub(rf"\b{sorted_jobs}\b", "sorted", after)
        for name in FIELDS:
            if name != "jobs":
                after = re.sub(rf"(?<![.\w]){name}(?!\w)", "draft." + name, after)
        snapshots = ", ".join(jobs if n == "jobs" else n for n in FIELDS)
        prefix = prefix.replace(m[0], indent + f"continueWith .{policy} ⟨{snapshots}⟩", 1)
        tails.append(textwrap.indent(after, "  "))
    if prefix.count("ok none") != 2:
        raise ValueError("unexpected unavailable branch")
    forest_start = prefix.index("      let b ← shake.batch.available N")
    forest = textwrap.dedent(prefix[forest_start:])
    out += [
        """
def prepareForest (N : Std.Usize) (p : params.Params)
    (threads d hp k leaf_pk_count fors_stride xmss_slot_count : Std.Usize)
    (jobs1 : alloc.vec.Vec shake.slh.parallel.WorkItem) (layers1 : alloc.vec.Vec (address.Adrs × Std.U32))
    (fors_indices : alloc.vec.Vec Std.U32) (xmss_meta1 : alloc.vec.Vec shake.slh.parallel.XmssAuthMeta) :
    Result (Option (Policy × Draft)) := do
  let continueWith := fun policy draft => ok (some (policy,draft))
""",
        textwrap.indent(forest, "  "),
    ]
    out += [
        """
def throughSetup {T : Type} (N : Std.Usize) (p : params.Params) (md : Slice Std.U8)
    (tree : Std.U64) (leaf : Std.U32) (unavailable : Result T) (continueWith : Policy → Draft → Result T) :
    Result T := do
""",
        prefix.replace("ok none", "unavailable"),
        """

def sortThen {T : Type} (N : Std.Usize) (draft : Draft)
    (continueWith : alloc.vec.Vec shake.slh.parallel.WorkItem → Result T) : Result T := do
  let (slice,back) ← lift (alloc.vec.Vec.deref_mut draft.jobs)
  let sorted ← core.slice.Slice.sort_unstable_by
    (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N) slice ()
  continueWith (back sorted)
""",
    ]
    for i, tail in enumerate(tails):
        out += [
            f"""
def afterSort{i} {{N : Std.Usize}} (p : params.Params) (md : Slice Std.U8) (sk seed : Array Std.U8 N)
    (fors_addr : address.Adrs) (r : Array Std.U8 N) (draft : Draft)
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) : Result (Option (alloc.vec.Vec Std.U8)) := do
""",
            tail,
        ]
    out.append("""
def afterSort {N : Std.Usize} (p : params.Params) (md : Slice Std.U8) (sk seed : Array Std.U8 N)
    (addr : address.Adrs) (r : Array Std.U8 N) (policy : Policy) (draft : Draft) :=
  match policy with
  | .eight => afterSort0 p md sk seed addr r draft
  | .vertical => afterSort1 p md sk seed addr r draft
  | .scalar => afterSort2 p md sk seed addr r draft

def resume {N : Std.Usize} (p : params.Params) (md : Slice Std.U8) (sk seed : Array Std.U8 N)
    (addr : address.Adrs) (r : Array Std.U8 N) (policy : Policy) (draft : Draft) :=
  sortThen N draft (afterSort p md sk seed addr r policy draft)

/-- Kernel equality for the complete signer, including sorting, allocations,
the selected persistent-pool callback and the byte copy for each branch. -/
theorem setup_to_sign {N : Std.Usize} (p : params.Params) (md : Slice Std.U8) (sk seed : Array Std.U8 N)
    (addr : address.Adrs) (r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32) :
    throughSetup N p md tree leaf (ok none) (resume p md sk seed addr r) =
    shake.slh.parallel.sign p md sk seed addr r tree leaf := rfl

def prepare (N : Std.Usize) (p : params.Params) (md : Slice Std.U8) (tree : Std.U64) (leaf : Std.U32) :=
  throughSetup N p md tree leaf (ok none) (fun policy draft => ok (some (policy,draft)))

private theorem bind_if {A B} (c : Prop) [Decidable c] (x y : Result A) (f : A → Result B) :
    Aeneas.Std.bind (if c then x else y) f = if c then Aeneas.Std.bind x f else Aeneas.Std.bind y f := by split <;> rfl

private theorem same_bind {A B} (r : Result A) (f g : A → Result B) (h : ∀a, f a = g a) :
    Aeneas.Std.bind r f = Aeneas.Std.bind r g := congrArg (Aeneas.Std.bind r) (funext h)

private theorem continue_bind {A B C} (x : Result A) (f : A → Result B) (g : B → Result C)
    (k : A → Result C) (post : ∀ a, Aeneas.Std.bind (f a) g = k a) :
    Aeneas.Std.bind (Aeneas.Std.bind x f) g = Aeneas.Std.bind x k := by
  rw [Aeneas.Std.bind_assoc]
  exact congrArg (Aeneas.Std.bind x) (funext post)

private theorem same_if {A} (p : Prop) [Decidable p] (a b c d : A) (l : a=c) (r : b=d) :
    (if p then a else b) = if p then c else d := by cases l;cases r;rfl

theorem prepare_bind {T} (N : Std.Usize) (p : params.Params) (md : Slice Std.U8)
    (tree : Std.U64) (leaf : Std.U32) (unavailable : Result T) (k : Policy → Draft → Result T) :
    (do let entry ← prepare N p md tree leaf
        match entry with
        | none => unavailable
        | some (policy,draft) => k policy draft) =
    throughSetup N p md tree leaf unavailable k := by
  unfold prepare throughSetup
  repeat' first
    | rfl
    | exact Aeneas.Std.bind_ok _ _
    | apply same_if
    | simp +zetaHave +zetaDelta only [Aeneas.Std.bind_assoc,bind_ok,lift,bind_if]
    | apply continue_bind; intro v
    | apply same_bind; intro v; try (guard_hyp v : _ × _ × _; rcases v with ⟨a,b,c⟩)

theorem descending (N : Std.Usize) (x y : shake.slh.parallel.WorkItem) :
    (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N).call_mut
      () (x,y) = (do
        let order ← lift (core.cmp.impls.OrdU32.cmp y.weight x.weight)
        ok (order, ())) := rfl

private theorem bind_success {A B : Type} (x : Result A) (f : A → Result B) (y : B)
    (h : (x >>= f) = ok y) : ∃ z, x = ok z ∧ f z = ok y := by
  cases x with
  | ret z => exact ⟨z,rfl,by simpa only [bind_tc_ok] using h⟩
  | div => simp [bind_tc_eq] at h
  | vis eff k =>
    cases eff with
    | fail e =>
      have eq : k = PEmpty.elim := funext (fun v => nomatch v)
      subst k
      change (Result.fail e >>= f) = ok y at h
      simp [bind_tc_eq] at h

/-- A successful call passes its complete reordered queue to the worker.
The permutation property is the contract on Rust's external slice sorter. -/
theorem sorted_queue {T} (N : Std.Usize) (draft : Draft)
    (k : alloc.vec.Vec shake.slh.parallel.WorkItem → Result T) (r : T)
    (sortPerm : ∀ out, core.slice.Slice.sort_unstable_by
      (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N)
      draft.jobs.slice () = ok out → out.val.Perm draft.jobs.val)
    (success : sortThen N draft k = ok r) :
    ∃ sorted, sorted.val.Perm draft.jobs.val ∧ k sorted = ok r := by
  unfold sortThen at success
  simp only [alloc.vec.Vec.deref_mut,lift,bind_ok] at success
  obtain ⟨sorted,called,returned⟩ := bind_success _ _ _ success
  exact ⟨⟨sorted⟩, sortPerm sorted called, returned⟩

/-- Every successful full signer call yields an actual input draft and sorted
queue on the same execution. The post-sort computation returns its signature. -/
theorem signing_setup {N : Std.Usize} (p : params.Params) (md : Slice Std.U8) (sk seed : Array Std.U8 N)
    (addr : address.Adrs) (r : Array Std.U8 N) (tree : Std.U64) (leaf : Std.U32)
    (sig : alloc.vec.Vec Std.U8)
    (sortPerm : ∀ (xs out : Slice shake.slh.parallel.WorkItem), core.slice.Slice.sort_unstable_by
      (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N)
      xs () = ok out → out.val.Perm xs.val)
    (returned : shake.slh.parallel.sign p md sk seed addr r tree leaf = ok (some sig)) :
    ∃ pol draft sorted, prepare N p md tree leaf = ok (some (pol,draft)) ∧
      sorted.val.Perm draft.jobs.val ∧ afterSort p md sk seed addr r pol draft sorted = ok (some sig) := by
  have run := (prepare_bind N p md tree leaf (ok none) (resume p md sk seed addr r)).trans
    ((setup_to_sign p md sk seed addr r tree leaf).trans returned)
  obtain ⟨entry,built,finished⟩ := bind_success _ _ _ run
  cases entry with
  | none => cases Result.ok_injective finished
  | some pair =>
    obtain ⟨pol,draft⟩ := pair
    obtain ⟨sorted,order,ran⟩ := sorted_queue N draft _ _ (sortPerm draft.jobs.slice) finished
    exact ⟨pol,draft,sorted,built,order,ran⟩

def leafJob (j : Nat) : shake.slh.parallel.WorkItem :=
  ⟨256#u32, .XmssLeafPk ⟨BitVec.ofNat 16 j⟩⟩

/-- The actual leaf planner appends one correctly indexed ticket for every
non-top layer and preserves every earlier XMSS subtree work item. -/
theorem leaf_queue (last : Std.Usize) (base : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (room : base.val.length + last.val ≤ Std.Usize.max) :
    shake.slh.parallel.sign_loop2 {start := 0#usize, «end» := last} base
    ⦃ out => out.val = base.val ++ (List.range' 0 last.val).map leafJob ⦄ := by
  unfold shake.slh.parallel.sign_loop2
  apply loop.spec_decr_nat
    (measure := fun q : core.ops.range.Range Std.Usize × alloc.vec.Vec shake.slh.parallel.WorkItem =>
      last.val-q.1.start.val)
    (inv := fun q => q.1.end = last ∧ q.1.start.val ≤ last.val ∧
      q.2.val = base.val ++ (List.range' 0 q.1.start.val).map leafJob)
  · rintro ⟨it,jobs⟩ ⟨ends,bound,earlier⟩
    simp only at ends bound earlier ⊢
    unfold shake.slh.parallel.sign_loop2.body
    by_cases more : it.start.val < last.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [ends];exact more) as ⟨_,next,tag,inc,ends'⟩
      simp only [tag,lift,bind_ok]
      have n : jobs.val.length = base.val.length + it.start.val := by simp [earlier]
      step with alloc.vec.Vec.push_spec jobs _ (by omega) as ⟨out,pushed⟩
      refine ⟨ends'.trans ends, by omega, ?_, by omega⟩
      rw [pushed,earlier,inc,List.range'_concat]
      simp [List.append_assoc,leafJob,UScalar.cast]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends];omega) as ⟨_,_,tag,_⟩
      simp only [tag,step_simps]
      exact (show it.start.val = last.val by omega) ▸ earlier
  · simp

end
end slhdsa.WorkerSetup
""")
    return "\n".join(out)

NATIVE_SETUP = """
namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result ControlFlow ParallelSigning
set_option maxHeartbeats 1000000

def chunkJob (j : Usize) (root split height weight : U32) (start : Usize) (c : Nat) :
    shake.slh.parallel.WorkItem :=
  ⟨weight,.XmssSubtree (UScalar.cast .U16 j)
    ⟨BitVec.ofNat 32 (root.val*2^split.val+c)⟩ height
    ⟨BitVec.ofNat _ (start.val+c)⟩⟩

/-- Every iteration of the production XMSS chunk planner appends the child
and destination identified by the native subtree-ticket formula. -/
theorem chunk_queue (j : Usize) (root split height weight : U32) (start count : Usize)
    (base : alloc.vec.Vec shake.slh.parallel.WorkItem)
    (shiftFits : split.val < 32) (indexFits : root.val*2^split.val+count.val ≤ 2^32)
    (slotFits : start.val+count.val ≤ Usize.max) (room : base.val.length+count.val ≤ Usize.max) :
    shake.slh.parallel.sign_loop1_loop0_loop0 ⟨0#usize,count⟩ base j root split height start weight
    ⦃ out => out.val = base.val ++
      (List.range' 0 count.val).map (chunkJob j root split height weight start) ⦄ := by
  unfold shake.slh.parallel.sign_loop1_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : core.ops.range.Range Usize × alloc.vec.Vec shake.slh.parallel.WorkItem =>
      count.val-q.1.start.val)
    (inv := fun q => q.1.end=count ∧ q.1.start.val ≤ count.val ∧ q.2.val = base.val ++
      (List.range' 0 q.1.start.val).map (chunkJob j root split height weight start))
  · rintro ⟨it,jobs⟩ ⟨ends,bound,earlier⟩
    simp only at ends bound earlier ⊢
    unfold shake.slh.parallel.sign_loop1_loop0_loop0.body
    by_cases more : it.start.val<count.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [ends];exact more) as ⟨_,next,tag,inc,ends'⟩
      simp only [tag,lift,bind_ok]
      step with U32.ShiftLeft_spec root split shiftFits as ⟨high,hv,_⟩
      have baseVal : high.val = root.val*2^split.val := by
        rw [hv,Nat.shiftLeft_eq,Nat.mod_eq_of_lt];rw [U32.size_eq];omega
      have castVal := _root_.slhdsa.cast_u32_usize_val it.start (by omega)
      try simp only [lift,bind_ok]
      step as ⟨idx,iv⟩
      all_goals try scalar_tac
      step as ⟨slot,sv⟩
      all_goals try scalar_tac
      have len : jobs.val.length = base.val.length+it.start.val := by simp [earlier]
      step with alloc.vec.Vec.push_spec jobs _ (by omega) as ⟨out,pushed⟩
      refine ⟨ends'.trans ends,by omega,?_,by omega⟩
      rw [pushed,earlier,inc,List.range'_concat]
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,zero_add,one_mul]
      have eqIdx : idx = (⟨BitVec.ofNat 32 (root.val*2^split.val+it.start.val)⟩ : U32) := by
        apply UScalar.eq_of_val_eq
        change idx.val = (root.val*2^split.val+it.start.val) % 2^32
        rw [Nat.mod_eq_of_lt (by omega),iv,baseVal,castVal]
      have eqSlot : slot = (⟨BitVec.ofNat _ (start.val+it.start.val)⟩ : Usize) := by
        apply UScalar.eq_of_val_eq
        change slot.val = (start.val+it.start.val) % (2^UScalarTy.Usize.numBits)
        rw [←sv]
        exact (Nat.mod_eq_of_lt (show slot.val < 2^UScalarTy.Usize.numBits from slot.bv.isLt)).symm
      rw [eqIdx,eqSlot]
      rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [ends];omega) as ⟨_,_,tag,_⟩
      simp only [tag,step_simps]
      exact (show it.start.val=count.val by omega) ▸ earlier
  · simp

def destination (job : shake.slh.parallel.WorkItem) : _root_.slhdsa.WorkerSetup.Destination :=
  match job.kind with
  | .XmssSubtree _ _ _ s => .xmss s.val
  | .XmssLeafPk j => .leaf j.val
  | .ForsTreeLow t h => .low t.val h.val
  | .ForsNodeDirect _ _ s => .direct s.val
  | .ForsNodeSplit _ _ s => .split s.val
  | .ForsShakeLow t lanes h => .batchLow t.val lanes.val h.val
  | .ForsShakeDirect t lanes h => .batchDirect t.val lanes.val h.val
  | .ForsShakeSplit _ lanes _ _ c base count => .batchSplit lanes.val c.val base.val count.val

def physicalFields (draft : Draft) (forest : Nat) (job : shake.slh.parallel.WorkItem) :=
  ((destination job).slots draft.xmss_slot_count.val draft.leaf_pk_count.val forest draft.fors_stride.val).map
    (fun k => (k, ()))

theorem sorted_physical_plan {T} (N : Std.Usize) (draft : Draft)
    (k : alloc.vec.Vec shake.slh.parallel.WorkItem → Result T) (r : T) (f : Nat)
    (plan : _root_.slhdsa.MaximalWorker.PhasePlan f draft.xmss_slot_count.val draft.leaf_pk_count.val)
    (original : draft.jobs.val.map (physicalFields draft f) = plan.jobs)
    (sortPerm : ∀ out, core.slice.Slice.sort_unstable_by
      (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N)
      draft.jobs.slice () = ok out → out.val.Perm draft.jobs.val)
    (success : sortThen N draft k = ok r) :
    ∃ sorted, k sorted = ok r ∧ ∃ actual : _root_.slhdsa.MaximalWorker.PhasePlan f
        draft.xmss_slot_count.val draft.leaf_pk_count.val,
      actual.jobs = sorted.val.map (physicalFields draft f) ∧ actual.reducer = plan.reducer := by
  obtain ⟨sorted,perm,returned⟩ := sorted_queue N draft k r sortPerm success
  exact ⟨sorted,returned,plan.ofSorted _ _ _ original perm,rfl,rfl⟩

local instance : Inhabited address.Adrs := ⟨⟨0#u32,0#u64,0#u32,0#u32,0#u32,0#u32⟩⟩

def StagedLayers (hp t l n : Nat) (rows : alloc.vec.Vec (address.Adrs × U32)) :=
  rows.length = n ∧ ∀ j<n,
    (_root_.slhdsa.adrsS (nativeAddress rows.val[j]!.1),rows.val[j]!.2.val) =
    (addr j (loc hp t l j).1,(loc hp t l j).2)

theorem staged_layer_table (p : params.Params) (h : p.hp.val ≤ 9) (tree : U64) (leaf : U32)
    (capacity : Usize) :
    shake.slh.parallel.sign_loop0 {start := 0#u32, «end» := p.d} p.hp tree leaf
      (alloc.vec.Vec.with_capacity _ capacity)
    ⦃ rows => StagedLayers p.hp.val tree.val leaf.val p.d.val rows ⦄ := by
  unfold shake.slh.parallel.sign_loop0
  let pos := loc p.hp.val tree.val leaf.val
  apply loop.spec_decr_nat
    (measure := fun q : core.ops.range.Range U32 × U64 × U32 × alloc.vec.Vec (address.Adrs × U32) =>
      p.d.val-q.1.start.val)
    (inv := fun q => q.1.end=p.d ∧ q.1.start.val≤p.d.val ∧
      (q.2.1.val,q.2.2.1.val)=pos q.1.start.val ∧ StagedLayers p.hp.val tree.val leaf.val q.1.start.val q.2.2.2)
  · rintro ⟨it,t,l,rows⟩ ⟨last,bounded,current,table⟩
    simp only at last bounded current table ⊢
    unfold shake.slh.parallel.sign_loop0.body
    by_cases more : it.start.val<p.d.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec it (by rw [last];exact more) as ⟨_,next,tag,inc,ends⟩
      simp only [tag,address.Adrs.new,address.Adrs.with_layer,address.Adrs.with_tree,bind_ok]
      have length : rows.val.length=it.start.val := table.1
      have enough : rows.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec rows _ enough as ⟨out,pushed⟩
      step as ⟨width,shift⟩
      have power := _root_.slhdsa.ht_shl_val width p.hp h shift
      have positive := Nat.two_pow_pos p.hp.val
      step as ⟨mask,maskEq⟩
      simp only [lift,bind_ok]
      step as ⟨nextTree,shr⟩
      all_goals try scalar_tac
      have oldT : t.val=(pos it.start.val).1 := congrArg Prod.fst current
      have oldL : l.val=(pos it.start.val).2 := congrArg Prod.snd current
      have nextLeaf := _root_.slhdsa.ht_leaf_val t mask (t &&& mask) p.hp h (by omega) rfl
      refine ⟨ends.trans last,by omega,?_,?_,by omega⟩
      · rw [inc]
        change (_,_) = ((pos it.start.val).1 >>> p.hp.val,(pos it.start.val).1 % 2^p.hp.val)
        rw [←oldT,nextLeaf,shr]
      · constructor
        · change out.val.length=_
          simp only [pushed,List.length_append,List.length_cons,List.length_nil]
          omega
        · intro j hj
          rw [pushed]
          by_cases prev : j < it.start.val
          · have inRange : j<rows.val.length := by omega
            simp only [List.getElem!_append_left _ _ _ inRange]
            exact table.2 j prev
          · have eq : j=rows.val.length := by omega
            subst j
            simp [nativeAddress,_root_.slhdsa.adrsS,ParallelSigning.addr,Spec.Adrs.zero,oldT,oldL,length,pos]
    · step with core.iter.range.IteratorRange.next_U32_none_spec it (by rw [last];omega) as ⟨_,_,tag,_⟩
      simp only [tag,step_simps]
      exact (show it.start.val=p.d.val by omega) ▸ table
  · exact ⟨rfl,by simp,rfl,rfl,by simp⟩

/-- The rows computed by the production setup satisfy the same address and
leaf-index predicate consumed by the verified native WOTS signing path. -/
theorem layer_table (p : params.Params) (h : p.hp.val ≤ 9) (tree : U64) (leaf : U32)
    (capacity : Usize) :
    ∃ rows, shake.slh.parallel.sign_loop0 {start := 0#u32, «end» := p.d} p.hp tree leaf
      (alloc.vec.Vec.with_capacity _ capacity) = ok rows ∧
      _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree.val leaf.val p.d.val (nativeLayers rows) := by
  obtain ⟨rows,ran,len,contents⟩ := _root_.slhdsa.spec_imp_exists (staged_layer_table p h tree leaf capacity)
  refine ⟨rows,ran,?_,?_⟩
  · simpa [nativeLayers,alloc.vec.Vec.length] using len
  · intro j hj
    have inRange : j<rows.val.length := lt_of_lt_of_eq hj len.symm
    simpa [nativeLayers,getElem!_pos,inRange] using contents j hj

private def Post {A : Type} (r : Result A) (P : A → Prop) := ∀ a, r = ok a → P a

private theorem post_bind {A B} (r : Result A) (f : A → Result B) (P : B → Prop)
    (next : ∀ a, r=ok a → Post (f a) P) : Post (r >>= f) P := by
  intro b returned
  obtain ⟨a,ran,rest⟩ := bind_success _ _ _ returned
  exact next a ran b rest

private theorem post_if {A} (p : Prop) [Decidable p] (a b : Result A) (P : A → Prop)
    (l : Post a P) (r : Post b P) : Post (if p then a else b) P := by split <;> assumption

private theorem post_ok {A} (a : A) (P : A → Prop) (h : P a) : Post (ok a) P := by
  intro b eq
  exact Result.ok_injective eq ▸ h

/-- Preparation exposes the reported thread count and both early-exit guards. -/
theorem prepare_report {N : Usize} (p : params.Params) (md : Slice U8) (tree : U64) (leaf : U32)
    (entry : Option (Policy × Draft)) (built : prepare N p md tree leaf=ok entry) :
    match entry with
    | none => ∃ n, pool.available_threads=ok n ∧ (n<2#usize ∨ p.hp=0#u32)
    | some (_,d) => pool.available_threads=ok d.threads ∧ 2≤d.threads.val ∧ p.hp≠0#u32 := by
  let P : Option (Policy × Draft) → Prop
    | none => ∃ n, pool.available_threads=ok n ∧ (n<2#usize ∨ p.hp=0#u32)
    | some (_,d) => pool.available_threads=ok d.threads ∧ 2≤d.threads.val ∧ p.hp≠0#u32
  have sound : Post (prepare N p md tree leaf) P := by
    unfold prepare throughSetup
    apply post_bind
    intro n report
    by_cases low : n<2#usize
    · simp only [ite_eq_left low]; exact post_ok _ _ ⟨n,report,Or.inl low⟩
    simp only [ite_eq_right low]
    by_cases zero : p.hp=0#u32
    · simp only [ite_eq_left zero]; exact post_ok _ _ ⟨n,report,Or.inr zero⟩
    simp only [ite_eq_right zero,lift,bind_ok]
    have active : 2≤n.val := by change ¬n.val<2 at low;omega
    repeat' first
      | exact post_ok _ _ ⟨report,active,zero⟩
      | apply post_if
      | apply post_bind; intro v hv; try (guard_hyp v : _ × _ × _; rcases v with ⟨_,_,_⟩)
  cases entry with
  | none => exact sound _ built
  | some pair => obtain ⟨pol,d⟩ := pair; exact sound _ built

/-- A successful setup uses the supplied tree, leaf and message digest to
populate the very rows passed to the workers. -/
theorem prepared_inputs {N : Usize} (p : params.Params) (hp : p.hp.val ≤ 9)
    (md : Slice U8) (tree : U64) (leaf : U32) (pol : Policy) (draft : Draft)
    (built : prepare N p md tree leaf = ok (some (pol,draft))) :
    _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree.val leaf.val p.d.val (nativeLayers draft.layers1) ∧
    _root_.slhdsa.util.base_2b md p.a (UScalar.cast .Usize p.k) = ok draft.fors_indices ∧
    draft.d = UScalar.cast .Usize p.d ∧ draft.hp = UScalar.cast .Usize p.hp ∧
    draft.k = UScalar.cast .Usize p.k := by
  obtain ⟨rows,ran,table⟩ := layer_table p hp tree leaf (UScalar.cast .Usize p.d)
  let props : Option (Policy × Draft) → Prop
    | none => True
    | some (_,v) => _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree.val leaf.val p.d.val (nativeLayers v.layers1) ∧
        _root_.slhdsa.util.base_2b md p.a (UScalar.cast .Usize p.k) = ok v.fors_indices ∧
        v.d = UScalar.cast .Usize p.d ∧ v.hp = UScalar.cast .Usize p.hp ∧ v.k = UScalar.cast .Usize p.k
  have sound : Post (prepare N p md tree leaf) props := by
    unfold prepare throughSetup
    simp only [lift,bind_ok,ran]
    repeat' first
      | exact post_ok _ _ True.intro
      | exact post_ok _ _ ⟨table,by assumption,rfl,rfl,rfl⟩
      | apply post_if
      | apply post_bind; intro v hv; try (guard_hyp v : _ × _ × _; rcases v with ⟨_,_,_⟩)
  exact sound _ built

theorem prepared_dimensions {N : Usize} (p : params.Params) (positive : 0<p.d.val) (small : p.a.val≤14)
    (md : Slice U8) (tree : U64) (leaf : U32) (pol : Policy) (draft : Draft)
    (built : prepare N p md tree leaf=ok (some (pol,draft))) :
    draft.leaf_pk_count.val+1=p.d.val ∧ draft.fors_stride.val=1+p.a.val := by
  let d := UScalar.cast .Usize p.d
  let a := UScalar.cast .Usize p.a
  have pred : (core.num.Usize.saturating_sub d 1#usize).val+1=p.d.val := by
    have bound := d.bv.isLt
    change (0 ⊔ (d.val-1)) % 2^System.Platform.numBits+1=p.d.val
    rw [Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by change d.val<2^System.Platform.numBits at bound; omega)]
    simp [d]; omega
  have succ (s : Usize) (ok : a+1#usize=Result.ok s) : s.val=1+p.a.val := by
    have bound : a.val+1≤UScalar.max .Usize := by rw [UScalar.max_USize_eq]; change a.val+1≤Usize.max; simp [a]; scalar_tac
    obtain ⟨v,ran,eq⟩ := _root_.slhdsa.spec_imp_exists (UScalar.add_spec (x:=a) (y:=1#usize) (by simpa using bound))
    rw [ok] at ran
    cases Result.ok_injective ran
    simpa [a,Nat.add_comm] using eq
  let props : Option (Policy × Draft) → Prop
    | none => True
    | some (_,v) => v.leaf_pk_count.val+1=p.d.val ∧ v.fors_stride.val=1+p.a.val
  have sound : Post (prepare N p md tree leaf) props := by
    unfold prepare throughSetup
    simp only [lift,bind_ok]
    repeat' first
      | exact post_ok _ _ True.intro
      | exact post_ok _ _ ⟨pred,succ _ (by assumption)⟩
      | apply post_if
      | apply post_bind; intro v hv; try (guard_hyp v : _ × _ × _; rcases v with ⟨_,_,_⟩)
  exact sound _ built

def xmssGoal (p : params.Params) : U32 := if p.hp >= 6#u32 then 3#u32 else 2#u32

theorem xmssGoal_value (p : params.Params) : (xmssGoal p).val=_root_.slhdsa.ParallelXmssTicket.target p.hp.val := by
  unfold xmssGoal _root_.slhdsa.ParallelXmssTicket.target
  split <;> rename_i h <;> split <;> scalar_tac

/-- The actual planner produces the metadata and slot count subsequently
captured in the worker closure. This handles every policy and pool size. -/
theorem prepared_xmss_call (N : Usize) (p : params.Params) (md : Slice U8) (tree : U64) (leaf : U32)
    (pol : Policy) (draft : Draft) (built : prepare N p md tree leaf = ok (some (pol,draft))) :
    ∃ cap jobs, shake.slh.parallel.sign_loop1 ⟨⟨draft.layers1.deref,0⟩,0#usize⟩ p.hp (alloc.vec.Vec.new _)
      (xmssGoal p) (alloc.vec.Vec.with_capacity _ cap) 0#usize = ok (jobs,draft.xmss_meta1,draft.xmss_slot_count) := by
  let P : Option (Policy × Draft) → Prop
    | none => True
    | some (_,d) => ∃ cap jobs, shake.slh.parallel.sign_loop1 ⟨⟨d.layers1.deref,0⟩,0#usize⟩ p.hp (alloc.vec.Vec.new _)
        (xmssGoal p) (alloc.vec.Vec.with_capacity _ cap) 0#usize = ok (jobs,d.xmss_meta1,d.xmss_slot_count)
  have pick : (if p.hp >= 6#u32 then ok 3#u32 else ok 2#u32) = ok (xmssGoal p) := by
    unfold xmssGoal;split <;> rfl
  have run : Post (prepare N p md tree leaf) P := by
    unfold prepare throughSetup
    simp only [pick,lift,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
    repeat' first
      | exact post_ok _ _ True.intro
      | exact post_ok _ _ ⟨_,_,by assumption⟩
      | apply post_if
      | apply post_bind; intro v hv; try (guard_hyp v : _ × _ × _; rcases v with ⟨_,_,_⟩)
  exact run _ built

theorem signing_inputs {N : Usize} (p : params.Params) (hp : p.hp.val ≤ 9)
    (md : Slice U8) (sk seed : Array U8 N) (addr : address.Adrs) (r : Array U8 N)
    (tree : U64) (leaf : U32) (sig : alloc.vec.Vec U8)
    (sortPerm : ∀ (xs out : Slice shake.slh.parallel.WorkItem), core.slice.Slice.sort_unstable_by
      (shake.slh.parallel.sign.closure.Insts.CoreOpsFunctionFnMutPairShared0WorkItemShared1WorkItemOrdering N)
      xs () = ok out → out.val.Perm xs.val)
    (returned : shake.slh.parallel.sign p md sk seed addr r tree leaf = ok (some sig)) :
    ∃ pol draft sorted, prepare N p md tree leaf = ok (some (pol,draft)) ∧
      sorted.val.Perm draft.jobs.val ∧ afterSort p md sk seed addr r pol draft sorted = ok (some sig) ∧
      _root_.slhdsa.ParallelXmssTicket.LayerTable p.hp.val tree.val leaf.val p.d.val (nativeLayers draft.layers1) ∧
      _root_.slhdsa.util.base_2b md p.a (UScalar.cast .Usize p.k) = ok draft.fors_indices ∧
      draft.d = UScalar.cast .Usize p.d ∧ draft.hp = UScalar.cast .Usize p.hp ∧ draft.k = UScalar.cast .Usize p.k := by
  obtain ⟨pol,draft,sorted,built,order,worker⟩ := signing_setup p md sk seed addr r tree leaf sig sortPerm returned
  exact ⟨pol,draft,sorted,built,order,worker,prepared_inputs p hp md tree leaf pol draft built⟩

end slhdsa.WorkerSetup
#print axioms NativeSigner.slhdsa.WorkerSetup.chunk_queue
#print axioms NativeSigner.slhdsa.WorkerSetup.leaf_queue
#print axioms NativeSigner.slhdsa.WorkerSetup.prepared_inputs
#print axioms NativeSigner.slhdsa.WorkerSetup.layer_table
"""
