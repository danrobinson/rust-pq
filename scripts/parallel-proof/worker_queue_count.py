"""Generation of the shared count proof for the two scalar FORS height planners."""

from pathlib import Path


def queue_count_witness(width):
    source = Path(__file__).with_name("worker-queue-count.lean").read_text()
    scalar = Path(__file__).with_name("worker-scalar-count.lean").read_text()
    definitions = []
    for name, loop in (("wide", "sign_loop4"), ("scalar", "sign_loop8")):
        low = name == "scalar"
        delta = (
            "obtain ⟨split,_,ran⟩ := WorkerSetup.split_normal _ _ _ ran"
            if low
            else "let split := core.num.U32.saturating_sub j sub\n  "
            "try simp only [lift,bind_ok,←show split=core.num.U32.saturating_sub j sub from rfl] at ran"
        )
        definitions.append(
            scalar.replace("HEIGHT", name + "Height")
            .replace("TREE", name + "Tree")
            .replace("LOOP", loop)
            .replace("ARGS", "sub lo" if low else "lo sub")
            .replace("PICK_DELTA", delta)
            .replace("WEIGHT", "a.val+1" if low else "a.val-lo.val")
            .replace("TOTAL", "(a.val+1)" if low else "((a.val-lo.val : Nat) : Int)")
            .replace(
                "LOW_COST",
                """obtain ⟨weight,_,action⟩ := WorkerSetup.split_normal _ _ _ action
    obtain ⟨js1,push,action⟩ := WorkerSetup.split_normal _ _ _ action
    have grew := count_single push
    change writeCount js1.val=writeCount js.val+(lo.val+1) at grew"""
                if low
                else "",
            )
            .replace(
                "SIMPLIFY_COST",
                "simp only [fieldCount] at cost ⊢"
                if low
                else "rw [Int.ofNat_sub depth]",
            )
        )
    definitions.append(
        Path(__file__)
        .with_name("worker-group-count.lean")
        .read_text()
        .replace("LANES", str(width))
    )
    definitions.append(
        Path(__file__).with_name("worker-prepared-count.lean").read_text()
    )
    return source.replace(
        "end slhdsa.WorkerEffects",
        "\n".join(definitions) + "\nend slhdsa.WorkerEffects",
    )
