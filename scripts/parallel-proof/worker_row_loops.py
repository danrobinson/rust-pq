"""Physical array scatter receipts for the scalar/SIMD FORS worker iterations."""

import re
import textwrap

from worker_lane_effects import lane_arithmetic


def lane_rows(generated):
    (width,) = set(
        re.findall(r"\(secret : Array \(Array Std.U8 N\) (\d+)#usize\)", generated)
    )
    output = []
    for suffix, site in (
        ("1", "forsDirect"),
        ("2_loop0", "forsDirect"),
        ("3", "forsDirect"),
        ("4", "forsSplit"),
    ):
        mode = {"1": "secret", "2_loop0": "sibling", "3": "sibling", "4": "split"}[suffix]
        _, _, idx, _, arithmetic, _, proof, slot = lane_arithmetic(mode)
        idx_fn = idx.replace("it.start.val", "lane")
        table = f"(physicalTable N .{site} _ (fun _ => rfl) count)"
        constructor = "splitRow" if site == "forsSplit" else "directRow"
        bounds = (
            "(sumFits : ∀ lane < active.val, first.val + lane ≤ Usize.max)"
            if suffix != "4"
            else ""
        )
        param = "(stride first : Usize)" + (
            " (level : U32)" if suffix in ("2_loop0", "3") else ""
        )
        args = (
            f"stride {table} first"
            + (" level" if suffix in ("2_loop0", "3") else "")
            + " rows"
        )
        if suffix == "4":
            param = "(chunk : U32) (base chunks : Usize)"
            args = f"{table} chunk base chunks rows"
        rules = (
            ["e₁", "e₂"]
            + (["e₃"] if suffix != "1" else [])
            + (["e₄"] if suffix in ("2_loop0", "3") else [])
        )
        output.append(f"""
theorem scatter_{suffix}_rows {{N : Usize}} (count : Usize) {param} (rows : Array (Array U8 N) {width}#usize)
    (active : Usize) (width : active.val ≤ rows.length) {bounds}
    (fits : ∀ lane < active.val, {idx_fn} < count.val) (fuel : Nat) (enough : active.val < fuel) :
    (receipted.dispatch_loop{suffix} ⟨0#usize,active⟩ {args}).receipt fuel =
      ok ((List.range' 0 active.val).flatMap (fun lane => [{constructor} ({idx_fn}) rows.val[lane]!]),()) := by
  let emit := fun lane : Nat => [{constructor} ({idx_fn}) rows.val[lane]!]
  apply range_receipt (emit:=emit) (bound:=0) (limit:=active) <;> try rfl <;> try omega
  · intro it stop lt
    have live : it.start.val < it.end.val := by rwa [stop]
    obtain ⟨⟨tag,next⟩,advance,tagEq,inc,ends⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec it live)
    subst tag
    have room := fits it.start.val lt
    have bound := count.bv.isLt
    have capacity : count.val ≤ Usize.max := by scalar_tac
    have maximum := UScalar.max_USize_eq
    {("have sumFits := sumFits it.start.val lt" if bounds else "")}
{textwrap.indent(arithmetic.replace("spec_imp_exists", "_root_.slhdsa.spec_imp_exists"), "  ")}
    have position : {slot}.val = {idx} := {proof}
    have liveSlot : {slot}.val < count.val := by rwa [position]
    have gets := index_physical N .{site} _ (fun _ => rfl) count {slot} liveSlot
    rw [alloc.vec.Vec.index_slice_index] at gets
    have inRows : it.start.val < rows.val.length := by change it.start.val < rows.length; omega
    obtain ⟨value,lookup,valueEq⟩ := _root_.slhdsa.spec_imp_exists
      (Array.index_usize_spec rows it.start (by omega))
    refine ⟨next,inc,ends.trans stop,fun budget _ => ?_⟩
    simp [receipted.dispatch_loop{suffix}.body,receipt_lift_bind,receipt_lift_return,receipt_checkedSet,
      receipt_set_then,advance,{", ".join(rules)},lift,gets,
      lookup,emit,{constructor},position,valueEq,List.getElem?_eq_getElem inRows]
  · intro it stop past budget unused
    obtain ⟨⟨tag,next⟩,advance,tagEq,ends⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec it (by rwa [stop]))
    subst tag
    simp [receipted.dispatch_loop{suffix}.body,receipt_lift_bind,advance,receipt_lift_return]
  all_goals first | simpa using enough | exact Nat.zero_le _
""")
    return "\n".join(output)


def index_rows(width):
    """Transport the independently proved native FORS index callbacks."""
    from pathlib import Path

    path = (
        Path(__file__).resolve().parents[2] / "lean-hw/Parallel/ForsTicketIndices.lean"
    )
    text = path.read_text()
    declarations = []
    for src, target, end in (
        ("direct_ids", "closure_2", "theorem sub_room"),
        ("split_ids", "closure_3", "end slhdsa.ParallelForsTicket"),
    ):
        theorem = text[text.index("theorem " + src) : text.index(end)]
        theorem = theorem.replace("theorem " + src, "theorem physical_" + src)
        prefix = (
            "direct_ticket.closure" if src == "direct_ids" else "split_ticket.closure"
        )
        theorem = theorem.replace(prefix, "shake.slh.parallel.dispatch." + target)
        theorem = theorem.replace("3#usize", f"{width}#usize").replace(
            "∀ l<3,", f"∀ l<{width},"
        )
        declarations.append(theorem)
    return "\nopen _root_.slhdsa.ParallelForsTicket _root_.slhdsa\n" + "\n".join(
        declarations
    )
