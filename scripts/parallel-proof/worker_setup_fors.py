"""Factor generated FORS plan builders at each iterator yield."""

import re
import textwrap
from pathlib import Path


def fors_actions(generated):
    out = ["namespace slhdsa.WorkerSetup\nopen Aeneas Aeneas.Std Result ControlFlow\n",
           "abbrev ForestState := alloc.vec.Vec shake.slh.parallel.WorkItem × alloc.vec.Vec shake.slh.parallel.ForsSplitMeta × Usize\n"]
    for n, name, index, args in (
        ("4_loop0", "wideHeight", "j", "(a : U32) (fors_stride : Usize) (fors_target t idx : U32)"),
        ("8_loop0", "scalarHeight", "j", "(a : U32) (fors_stride : Usize) (fors_target t idx : U32)"),
        ("4", "wideTree", "t", "(a : U32) (fors_indices : alloc.vec.Vec U32) (fors_stride : Usize) (low_h fors_target : U32)"),
        ("8", "scalarTree", "t", "(a : U32) (fors_indices : alloc.vec.Vec U32) (fors_stride : Usize) (fors_target low_h : U32)"),
        ("6_loop0", "groupHeight", "j", "(a : U32) (fors_indices : alloc.vec.Vec U32) (fors_target : U32) (first active : Usize)"),
        ("6", "forestGroup", "first", "(k : Usize) (a : U32) (fors_indices : alloc.vec.Vec U32) (fors_target low_h : U32)"),
    ):
        step = f"shake.slh.parallel.sign_loop{n}.body"
        body = generated.split("def " + step + "\n")[1].split("\n\n", 1)[0]
        match = body.split(f"  | some {index} =>\n", 1)[1]
        match, count = re.subn(r"ok \(cont \(iter1, ([\w]+), ([\w]+), ([\w]+)\)\)", r"finish (\1,\2,\3)", match)
        if not count or "cont (" in match:
            raise ValueError(f"unexpected planner yield in {step}")
        typ = "Usize" if n == "6" else "U32"
        out.append(f"def {name} {{T : Type}} {args} ({index} : {typ}) (state : ForestState) (finish : ForestState → Result T) : Result T := do\n"
                   "  let (jobs,fors_split_meta,fors_split_count) := state\n" + textwrap.indent(textwrap.dedent(match), "  ") + "\n")
        vars_ = " ".join(" ".join(re.findall(r"\(([^:]+) :", args)).split())
        it = 'core.iter.adapters.step_by.IteratorStepBy.next (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)' if n == "6" else 'core.iter.range.IteratorRange.next core.iter.range.StepU32'
        out.append(f"""theorem {name}_source {args} (iter jobs ms count) :
    {step} {vars_} iter jobs ms count = (do
      let (o,it) ← {it} iter
      match o with
      | none => ok (done (jobs,ms,count))
      | some i => {name} {vars_} i (jobs,ms,count) (fun s => ok (cont (it,s)))) := rfl
""")
    out.append("end slhdsa.WorkerSetup")
    return "\n".join(out)+"\n"
