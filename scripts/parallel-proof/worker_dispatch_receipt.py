"""Derive finite typed write receipts for all generated phase-one dispatch jobs."""

import re

from worker_effects import CELL, FUNCTIONS, PREFIX


def scalar_receipts(params: str, args: str) -> str:
    """Compute the exact singleton receipts, including any native failure."""
    arms = (
        ("xmss_subtree", "XmssSubtree layer idx height slot", "xmss_slots"),
        ("xmss_leaf", "XmssLeafPk layer", "leaf_pks"),
        ("fors_direct", "ForsNodeDirect idx height slot", "fors_direct"),
        ("fors_split", "ForsNodeSplit idx height slot", "fors_split"),
    )
    proofs = []
    for name, kind, table in arms:
        layer = table in ("xmss_slots", "leaf_pks")
        leaf = table == "leaf_pks"
        extra = ("(layer : Std.U16) " if layer else "") + (
            "" if leaf else "(idx height : Std.U32) (slot : Std.Usize)"
        )
        destination = "(UScalar.cast .Usize layer)" if leaf else "slot"
        computations = []
        if layer:
            computations.append(
                "let row ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) "
                "layers (UScalar.cast .Usize layer)"
            )
            indices = "row.2 0#u32" if leaf else "idx height"
            computations.append(f"let value ← shake.xmss.xmss_node sk {indices} seed row.1")
        else:
            computations.append("let value ← shake.fors.fors_node sk idx height seed fors_addr")
        computations.append(
            f"let ref ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) {table} {destination}"
        )
        computations.append("ok ([⟨ref.key,ref.payloadType.symm ▸ value⟩],())")
        rhs = "\n      ".join(computations)
        proofs.append(f"""
theorem {name}_receipt
{params} {extra} (kind : item.kind = .{kind}) (fuel : Nat) :
    (receipted.dispatch {args}).receipt fuel = (do
      {rhs}) := by
  simp [receipted.dispatch,kind,receipt_lift_bind,receipt_checkedSet,lift,bind_tc_eq]
""")
    return "\n".join(proofs)


def dispatch_receipt_witness(generated: str) -> str:
    definitions = [
        fn for fn in FUNCTIONS.findall(generated) if fn[0].startswith("dispatch")
    ]
    refs = re.compile(
        re.escape(PREFIX)
        + "("
        + "|".join(
            re.escape(n) for n, _, _ in sorted(definitions, key=lambda fn: -len(fn[0]))
        )
        + r")(?![\w.])"
    )
    stores = re.compile(
        r"(?m)^([ ]*)let r ← " + re.escape(CELL) + r"\.set (\w+) (\w+)\n"
        r"\1core\.result\.Result\.expect \((Array\.Insts\.CoreFmtDebug N core\.fmt\.DebugU8)\) r\n"
        r'\s+\(toStr ("[^"]+")\)'
    )
    out = [
        """
namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std ControlFlow Result Error
open ParallelDispatchWrites ParallelWorkerCounterSafety ParallelWorkerInterleave
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
private theorem certified_store_ref {N T} (p : Physical N T) (v : T) :
    ((certifiedOps N).set p v).raw = ParallelWorkerInterleave.set p.ref v := reference_set p v

private theorem concurrent_store_ref {N T} (p : ParallelWorkerCells.Ref (ParallelWorkerRuntime.Shared N) T) (v : T) :
    (concurrentOps.set p v) = ParallelWorkerInterleave.set p v := rfl

private theorem certified_ref_loop {N A B} (body : A → Certified N (ControlFlow A B)) (a : A) :
    ((certifiedOps N).runLoop body a).raw = runLoop (fun x => (body x).raw) a := rfl

private theorem concurrent_ref_loop {N A B} (body : A → Program (ParallelWorkerRuntime.Shared N) (ControlFlow A B)) (a : A) :
    concurrentOps.runLoop body a = runLoop body a := rfl
"""
    ]
    count = 0
    for name, signature, body in definitions:
        params, result = signature.rsplit(" :\n  Result ", 1)
        params = params.replace(CELL, "Physical N")
        args = " ".join(re.findall(r"\((\w+) :", params))
        deps = list(dict.fromkeys(m[1] for m in refs.finditer(body)))
        body, n = stores.subn(r"\1checkedSet \2 \3 (\4) (toStr \5)", body)
        count += n
        if CELL + ".set" in body or CELL + ".get" in body:
            raise ValueError(f"unexpected shared operation in {name}")
        body = refs.sub(lambda m: "receipted." + m[1], body).replace(CELL, "Physical N")
        body = body.replace("←\n      if ", "← id <|\n      if ")
        body = re.sub(r"(?m)^  loop$", "  ParallelDispatchWrites.loop", body)
        out.append(
            f"def receipted.{name}\n{params} :\n  RecordedJob N {result}\n  := do\n{body}\n"
        )
        lemma = name.replace(".", "_") + "_live"
        simp = ", ".join(
            [
                "live_bind",
                "live_lift",
                "live_checkedSet",
                "raw_bind",
                "raw_lift",
                "raw_record_loop",
                "raw_cert_loop",
                "bind_assoc",
            ]
            + [n.replace(".", "_") + "_live" for n in deps]
        )
        proof = f"  unfold receipted.{name} interpreted.{name}\n"
        if name == "dispatch":
            proof += "  cases h : item.kind <;> simp only [h]\n"
        proof += f"  all_goals simp only [{simp}]\n  all_goals first | rfl | (congr 1; funext p; rcases p with ⟨o, iter⟩; cases o <;> simp only [{simp}] <;> rfl)\n"
        out.append(
            f"theorem {lemma}\n{params} :\n    (receipted.{name} {args}).live.raw =\n"
            f"    (interpreted.{name} (certifiedOps N) {args}).raw := by\n{proof}"
        )
        projected = " ".join(
            f"(referenceVector {arg})" if arg in ("xmss_slots", "leaf_pks", "fors_direct", "fors_split") else arg
            for arg in args.split()
        )
        ref_name = name.replace(".", "_") + "_references"
        ref_simp = ", ".join(
            ["certified_store_ref", "concurrent_store_ref", "certified_ref_loop", "concurrent_ref_loop", "raw_bind", "raw_lift",
             "alloc.vec.Vec.index_slice_index", "reference_index", "reference_set",
             "bind_assoc", "pure_bind"] + [dep.replace(".", "_") + "_references" for dep in deps]
        )
        # Erasure of every recursive call links the whole dispatch tree to
        # the independent, formula-based physical lane theorems.
        out.append(
            f"theorem {ref_name}\n{params} :\n"
            f"    (interpreted.{name} (certifiedOps N) {args}).raw =\n"
            f"    interpreted.{name} concurrentOps {projected} := by\n"
            f"  unfold interpreted.{name}\n"
            + ("  cases h : item.kind <;> simp only [h]\n" if name == "dispatch" else "")
            + f"  all_goals simp only [{ref_simp}]\n"
            + "  all_goals first | rfl | (congr 1; funext z; rcases z with ⟨o,iter⟩; "
            + f"cases o <;> (try simp only [{ref_simp}]) <;> rfl)\n"
        )
        if name == "dispatch":
            out.append(f"""
theorem dispatch_published
{params} (fuel : Nat) (writes : List (Publication N))
    (receipt : (receipted.dispatch {args}).receipt fuel = ok (writes,()))
    {{h peers dest final}} (safe : All peers)
    (run : Steps h ((interpreted.dispatch (certifiedOps N) {args}).raw :: peers) dest (pure () :: final)) :
    ∀ w ∈ writes, dest.cells w.key = some w.value := by
  apply RecordedJob.completed _ fuel writes receipt safe
  rwa [dispatch_live]

theorem dispatch_return_publications
{params} {{h peers dest final}} (safe : All peers)
    (run : Steps h ((interpreted.dispatch (certifiedOps N) {args}).raw :: peers) dest (pure () :: final)) :
    ∃ ws bound, (∀ fuel ≥ bound, (receipted.dispatch {args}).receipt fuel = ok (ws,())) ∧
      ∀ w ∈ ws, dest.cells w.key = some w.value := by
  apply RecordedJob.completed_writes _ safe
  rwa [dispatch_live]

/-- Every reference-schedule payload is covered by the real job's finite list. -/
theorem dispatch_reference_coverage
{params} {{solo}} (alone : Steps (ParallelWorkerRuntime.fresh N)
      [interpreted.dispatch concurrentOps {projected}] solo [pure ()]) :
    ∃ ws bound, (∀ fuel ≥ bound, (receipted.dispatch {args}).receipt fuel = ok (ws,())) ∧
      ∀ key value, solo.cells key = some value ↔ ⟨key,value⟩ ∈ ws := by
  apply RecordedJob.solo_coverage
  rwa [dispatch_live,dispatch_references]

theorem dispatch_reference_visible
{params} {{solo h peers dest final}} (safe : All peers)
    (alone : Steps (ParallelWorkerRuntime.fresh N)
      [interpreted.dispatch concurrentOps {projected}] solo [pure ()])
    (run : Steps h ((interpreted.dispatch (certifiedOps N) {args}).raw :: peers) dest (pure () :: final)) :
    ∀ key value, solo.cells key = some value → dest.cells key = some value := by
  obtain ⟨ws,bound,evaluate,covered⟩ := dispatch_reference_coverage {args} alone
  have written := dispatch_published {args} bound ws (evaluate bound (by omega)) safe run
  exact fun key value full => written ⟨key,value⟩ ((covered key value).mp full)
""")
            out.append(scalar_receipts(params, args))
    if len(definitions) != 13 or count != 10:
        raise ValueError(
            f"unexpected dispatch receipt coverage: {len(definitions)} functions, {count} stores"
        )
    return "\n".join(out) + "\nend\nend slhdsa.WorkerEffects\n"
