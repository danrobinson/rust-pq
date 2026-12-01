"""Transport each generated read-only reducer loop to its physical execution."""

import re
from pathlib import Path

from worker_effects import CELL, FUNCTIONS, PREFIX


def reducer_snapshot(generated: str, target: str) -> str:
    definitions = [
        entry for entry in FUNCTIONS.findall(generated)
        if entry[0].startswith(("reduce_loop1", "reduce_loop2", "reduce_loop3"))
    ]
    expected = {
        name + suffix
        for name in ("reduce_loop1", "reduce_loop2_loop0", "reduce_loop2", "reduce_loop3_loop0", "reduce_loop3")
        for suffix in ("", ".body")
    }
    if {name for name, _, _ in definitions} != expected:
        raise ValueError("unexpected generated read-only reducer bodies")
    out = ["""
namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ControlFlow Error
open ParallelWorkerRuntime ParallelWorkerCounterSafety ParallelWorkerFrozenReads
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000
noncomputable section

def frozenOps (base : Shared N) : Ops (Physical N) (Frozen base) where
  get := frozenGet base
  set := fun p v => {
    actual := ParallelWorkerCounterSafety.set p v
    eval := fail .panic
    sound := by simp
  }
  tree := fun refs seed addr root sub height => {
    actual := (certifiedOps N).tree refs seed addr root sub height
    eval := if ∀ p ∈ refs.val, (p.ref.read base).isSome then
      shakeReduction (Slice.from (refs.val.map fun p => p.ref.read base) (by simp)) seed addr root sub height
      else fail .panic
    sound := by
      intro value eq
      split at eq
      · rename_i occupied
        apply scheduled_tree_reads base refs seed addr root sub height value _ eq
        intro p member
        exact Option.isSome_iff_exists.mp (occupied p member)
      · simp at eq
  }
  runLoop := frozenLoop

/-- Pure evaluation on immutable input cells. An uninitialized physical cell
or a write in these read-only loops causes evaluation to fail. -/
def snapshotOps (base : Shared N) : Ops (Physical N) Result where
  get := fun p => match p.ref.read base with | none => fail .panic | some v => ok (some v)
  set := fun _ _ => fail .panic
  tree := fun refs seed addr r s h => if ∀ p ∈ refs.val, (p.ref.read base).isSome then
    shakeReduction (Slice.from (refs.val.map fun p => p.ref.read base) (by simp)) seed addr r s h
    else fail .panic
  runLoop := Aeneas.Std.loop

private theorem frozen_get_eval (base : Shared N) (p : Physical N T) :
    ((frozenOps base).get p).eval = (snapshotOps base).get p := rfl
private theorem frozen_tree_eval (base : Shared N) {M : Usize} (refs : Slice (Physical N (Array U8 M)))
    (seed : Array U8 M) (addr : address.Adrs) (r s h : U32) :
    ((frozenOps base).tree refs seed addr r s h).eval = (snapshotOps base).tree refs seed addr r s h := rfl
private theorem frozen_loop_eval (base : Shared N) (f : A → Frozen base (ControlFlow A B)) (x : A) :
    ((frozenOps base).runLoop f x).eval = (snapshotOps base).runLoop (fun y => (f y).eval) x := rfl
private theorem frozen_eval_branch {c : Prop} [Decidable c] (x y : Frozen base T) :
    (if c then x else y).eval = if c then x.eval else y.eval := by split <;> rfl

private theorem frozen_get_actual (base : Shared N) (p : Physical N T) :
    ((frozenOps base).get p).actual = (certifiedOps N).get p := rfl

private theorem frozen_tree_actual (base : Shared N) {M : Usize} (refs : Slice (Physical N (Array U8 M)))
    (seed : Array U8 M) (addr : address.Adrs) (r s h : U32) :
    ((frozenOps base).tree refs seed addr r s h).actual = (certifiedOps N).tree refs seed addr r s h := rfl

private theorem frozen_loop_actual (base : Shared N) (f : A → Frozen base (ControlFlow A B)) (x : A) :
    ((frozenOps base).runLoop f x).actual = (certifiedOps N).runLoop (fun y => (f y).actual) x := rfl

private theorem frozen_branch {c : Prop} [Decidable c] (x y : Frozen base T) :
    (if c then x else y).actual = if c then x.actual else y.actual := by split <;> rfl
"""]
    for name, params, body in definitions:
        args = params.rsplit(" :\n  Result ", 1)[0].replace(CELL, "Physical N")
        variables = " ".join(re.findall(r"\((\w+) :", args))
        external = "interpreted." + name
        stem = name.replace(".", "_")
        dependencies = [
            called.replace(".", "_") for called, _, _ in definitions
            if PREFIX + called + " " in body or PREFIX + called + "\n" in body
        ]
        for projection, interpreter, branch in (
            ("actual", "certifiedOps N", "frozen_branch"),
            ("eval", "snapshotOps base", "frozen_eval_branch"),
        ):
            rewrites = ", ".join([
                branch, f"{projection}_bind", f"{projection}_lift",
                f"frozen_loop_{projection}", f"frozen_get_{projection}", f"frozen_tree_{projection}",
                "id_eq", *[f"{called}_{projection}" for called in dependencies],
            ])
            out.append(f"""
theorem {stem}_{projection}
{args} (base : Shared N) :
    ({external} (frozenOps base) {variables}).{projection} =
      {external} ({interpreter}) {variables} := by
  unfold {external}
  all_goals simp only [{rewrites}]
  all_goals first | rfl | (congr 1; funext p; rcases p with ⟨o,iter⟩; cases o <;> simp only [{rewrites}] <;> rfl)
""")
        if name in ("reduce_loop2", "reduce_loop3"):
            out.append(f"""
theorem {stem}_snapshot
{args} (base : Shared N) (out : alloc.vec.Vec (Array U8 N))
    (computed : {external} (snapshotOps base) {variables} = ok out) :
    Reads base ({external} (certifiedOps N) {variables}).raw out := by
  rw [←{stem}_actual]
  exact Frozen.sound _ out (({stem}_eval ..).trans computed)
""")
    auth, merge = {
        "aarch64-apple-darwin": ("AuthTableApple", "RootTableApple"),
        "aarch64-unknown-linux-gnu": ("AuthTableLinux", "RootTableArm"),
        "x86_64-unknown-linux-gnu": ("AuthTableX86", "RootTableX86"),
    }[target]
    for filename in (
        "worker-reducer-roots.lean", "worker-reducer-tree.lean", "worker-reducer-auth.lean",
        "worker-reducer-tables.lean", "worker-reducer-split.lean", "worker-reducer-split-loop.lean",
        "worker-reducer-split-cut.lean", "worker-reducer-complete.lean", "worker-reducer-inputs.lean",
    ):
        proof = Path(__file__).with_name(filename).read_text()
        out.append(proof.replace("AUTH_TABLE_HOST", auth).replace("FORS_MERGE_HOST", merge)
                   .replace("REDUCER_FEATURES", "features" if target == "x86_64-unknown-linux-gnu" else ""))
    return "\n".join(out) + """
end
end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_ticket_ownership
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_reducer_inputs
#print axioms NativeSigner.slhdsa.WorkerEffects.reducer_outputs_cut
#print axioms NativeSigner.slhdsa.WorkerEffects.split_phase_segment
#print axioms NativeSigner.slhdsa.WorkerEffects.split_phase_cut
#print axioms NativeSigner.slhdsa.WorkerEffects.reduce_factors
#print axioms NativeSigner.slhdsa.WorkerEffects.post_split_tables
#print axioms NativeSigner.slhdsa.WorkerEffects.checked_auth_table
#print axioms NativeSigner.slhdsa.WorkerEffects.physical_tree_native
#print axioms NativeSigner.slhdsa.WorkerEffects.checked_root_table
#print axioms NativeSigner.slhdsa.WorkerEffects.reduce_loop2_snapshot
#print axioms NativeSigner.slhdsa.WorkerEffects.reduce_loop3_snapshot
"""
