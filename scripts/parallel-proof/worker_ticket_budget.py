"""Bound ticket allocations of the generated first-phase planning loops."""

import re
from pathlib import Path


def _binders(signature):
    depth = 0
    result = []
    for char in signature:
        if char == "(":
            result.append("{" if not depth else char)
            depth += 1
        elif char == ")":
            depth -= 1
            result.append("}" if not depth else char)
        else:
            result.append(char)
    return "".join(result)


def _charges(body, loop):
    # Rust let-bindings below the iterator yield correspond to Result.bind.
    # Record their return equations so each length bound uses the actual push,
    # nested enumeration, split, or shift that supplied its result.
    proof = []
    indent = ""
    branch = None
    first_in_branch = False
    for line in body.splitlines():
        line = line.strip()
        if line.startswith("if split ="):
            proof.append("split at run")
        elif line in ("then", "else"):
            indent = "  "
            branch = line
            first_in_branch = True
        elif line.startswith("let ") and "←" in line:
            binder, expr = line[4:].split("←", 1)
            if expr.strip().startswith("lift"):
                continue
            key = binder.strip()
            if key.startswith("("):
                pattern = "⟨"+",".join(i.strip() for i in key[1:-1].split(","))+"⟩"
                key = key[1:-1].split(",")[0]
            else:
                pattern = key
            marker = "· " if first_in_branch else indent
            first_in_branch = False
            proof.append(marker+f"obtain ⟨{pattern},eq_{key},run⟩ := split_normal _ _ _ run")
        elif line.startswith("ok (cont"):
            facts = []
            if "jobs2" in line:
                # There is one low ticket in scalar and grouped tree plans.
                if loop != "4":
                    facts.append("have pushed := push_length eq_jobs1")
                name = "jobs2"
            else:
                name = "jobs1"
            if "_loop0_loop" in loop or loop == "3" or branch == "then":
                facts.append(f"have pushed := push_length eq_{name}")
            elif loop in ("4","6","8"):
                facts.append(f"have nested := budget_{loop}_loop0 ha rfl eq_{name}")
                facts.append("have rate := Nat.mul_le_mul_right 16384 ha")
            else:
                kind = "6_loop0_loop1" if loop.startswith("6") else loop+"_loop0"
                facts.append(f"have nested := budget_{kind} eq_{name}")
                delta = "(saturating_delta _ _)" if loop.startswith("4") else "(sub_value eq_split).2"
                facts.append(f"have limit := chunk_budget _ _ _ _ (by omega) {delta} eq_chunks")
            facts += ["cases Result.ok_injective run", "exact ⟨nextValid,drop,by dsimp only at *;omega⟩"]
            proof.extend(indent+f for f in facts)
    return "\n".join("    "+line for line in proof)


def budget_witness(generated):
    output = [Path(__file__).with_name("worker-ticket-budget.lean").read_text()]
    for loop in ("3","4_loop0_loop0","6_loop0_loop1","8_loop0_loop0","4_loop0","6_loop0","8_loop0","4","6","8"):
        source = "shake.slh.parallel.sign_loop"+loop
        header = generated.split("def "+source+"\n",1)[1].split("\n  := do",1)[0].rsplit(" :\n",1)[0]
        args = " ".join(re.findall(r"\((\w+) :",header))
        body = generated.split("def "+source+".body\n",1)[1].split("\n\n",1)[0].split("  | some ",1)[1].split(" =>\n",1)[1]
        step = loop in ("6","3")
        triple = "fors_split_meta" in args
        height = loop.endswith("_loop0") and loop.count("_loop")==1
        child = loop.count("_loop")==2
        tree = not height and not child and loop != "3"
        unit = 16384 if height else 229377 if tree else 1
        state = "ForestState" if triple else "alloc.vec.Vec shake.slh.parallel.WorkItem"
        typ = "U32" if not step and not child else "Usize"
        iter_type = "core.ops.range.Range "+typ
        if step:
            iter_type = "core.iter.adapters.step_by.StepBy ("+iter_type+")"
        attr = ".iter" if step else ""
        goal_len = "out.1.val.length" if triple else "out.val.length"
        measure = f"fun it : {iter_type} => it{attr}.end.val-it{attr}.start.val"
        valid = f"fun it : {iter_type} => it{attr}.end=iter{attr}.end"+(" ∧ 0 < it.step_by.val" if step else "")
        proofs = (" (ha : a.val≤14)" if tree or height else "")+(" (width : 0 < iter.step_by.val)" if step else "")+(" (endIs : iter.end=a)" if height else "")
        hints = "⟨rfl,width⟩" if step else "rfl"
        pref = f"budget_{loop}"
        output.append(f"""
private theorem {pref}
{_binders(header)}
    {{out}}{proofs} (ran : {source} {args}=ok out) :
    {goal_len}≤jobs.val.length+(iter{attr}.end.val-iter{attr}.start.val)*{unit} := by
  unfold {source} at ran
  apply iteration_budget ({measure}) ({valid}) (fun s : {state} => s{'.1' if triple else ''}.val.length) {unit} _ _ _ _ {hints} ran
  rintro it {'⟨js,ms,count⟩' if triple else 'js'} good flow run
  dsimp only at run
  unfold {source}.body at run
""")
        if step:
            output.append("""  obtain ⟨same,positive⟩ := good
  obtain ⟨⟨opt,next⟩,read,info,ends,stride⟩ := _root_.slhdsa.spec_imp_exists
    (core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec it positive)
  rw [read,bind_ok] at run
  by_cases live : it.iter.start.val < it.iter.end.val
  · simp only [ite_eq_left live] at info
    obtain ⟨tag,inc⟩ := info
    simp only [tag,lift,bind_ok] at run
    have nextValid : next.iter.end=iter.iter.end ∧ 0 < next.step_by.val := ⟨ends.trans same,stride ▸ positive⟩
    have drop : next.iter.end.val-next.iter.start.val < it.iter.end.val-it.iter.start.val := by rw [ends,inc];omega
""")
        else:
            output.append(f"""  by_cases live : it.start.val < it.end.val
  · obtain ⟨⟨_,next⟩,read,tag,inc,ends⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_{typ}_some_spec it live)
    rw [read,bind_ok] at run
    simp only [tag,lift,bind_ok] at run
    have nextValid : next.end=iter.end := ends.trans good
    have drop : next.end.val-next.start.val < it.end.val-it.start.val := by rw [inc,ends];omega
""")
        if height:
            output.append("    have indexBound : it.start.val<14 := live.trans_le (by rw [good,endIs];exact ha)\n")
        output.append(_charges(body, loop))
        if step:
            output.append("""  · simp only [ite_eq_right live] at info
    simp only [info.1] at run
    cases Result.ok_injective run
    exact Nat.le_refl _
""")
        else:
            output.append(f"""  · obtain ⟨⟨_,next⟩,read,tag,_⟩ := _root_.slhdsa.spec_imp_exists
      (core.iter.range.IteratorRange.next_{typ}_none_spec it (by omega))
    rw [read,bind_ok] at run
    simp only [tag] at run
    cases Result.ok_injective run
    exact Nat.le_refl _
""")
    output.append(Path(__file__).with_name("worker-prepared-budget.lean").read_text())
    return "\n".join(output)
