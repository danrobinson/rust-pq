"""Bind each generated post-sort caller to its allocation, pool, and copy operands."""

import re

from worker_setup import setup_witness


def pool_call_witness(generated):
    setup = setup_witness(generated)
    source = [
        """
namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result
noncomputable section
set_option backward.isDefEq.respectTransparency false
structure Launch (N : Std.Usize) (Closure : Type) where
  limit : Std.Usize
  closure : Closure
  forest : std.sync.once_lock.OnceLock (alloc.vec.Vec Std.U8)
  auth : std.sync.once_lock.OnceLock (alloc.vec.Vec (Array Std.U8 N))
  wots : alloc.vec.Vec (std.sync.once_lock.OnceLock (alloc.vec.Vec Std.U8))

def TableOrigins {T : Type} (table : alloc.vec.Vec T) (len : Std.Usize)
    (f : core.ops.function.FnMut Unit Std.Usize T) : Prop :=
  table.length=len.val ∧ ∀ i (hi : i<table.length), ∃ index : Std.Usize,
    index.val=i ∧ f.call_mut () index=ok (table.val[i],())
"""
    ]
    for branch in range(3):
        body = setup.split(f"def afterSort{branch} ", 1)[1].split("\ndef ", 1)[0]
        header, code = body.split(
            " : Result (Option (alloc.vec.Vec Std.U8)) := do\n", 1
        )
        allocation, rest = code.split("  pool.execute\n", 1)
        pool, reads = rest.split(
            "  let o ← std.sync.once_lock.OnceLock.get sig_fors_cell\n", 1
        )
        call = re.fullmatch(
            r"\s*\((shake\.slh\.parallel\.sign\.closure_\d+)(\.Insts\.CoreOpsFunctionFnTupleTuple)\s+N\) "
            r"(\w+) true (\([^)]+\))\s*",
            pool,
        )
        if call is None:
            raise ValueError("unexpected pool.execute operand list")
        closure, instance, count, capture = call.groups()
        capture_fields = [x.strip() for x in capture[1:-1].split(",")]
        if len(capture_fields) != 30 or capture_fields[-4:] != [
            "sig_fors_cell",
            "xmss_auth_cell",
            "roots_cell",
            "wots_sigs",
        ]:
            raise ValueError("unexpected allocation captures at the join")
        readback = "  let o ← std.sync.once_lock.OnceLock.get sig_fors_cell\n" + reads
        for name, field in (
            ("sig_fors_cell", "forest"),
            ("xmss_auth_cell", "auth"),
            ("wots_sigs", "wots"),
        ):
            readback = re.sub(r"\b" + name + r"\b", "call." + field, readback)
        args = "p md sk seed fors_addr r draft sorted"

        def field(index):
            suffix = ".2" * index
            return "call.closure" + suffix + (".1" if index < 29 else "")

        immutable = [
            "draft.d",
            "draft.hp",
            "draft.leaf_pk_count",
            "draft.fors_stride",
            "alloc.vec.Vec.len sorted",
            "p.a",
            "fors_addr",
            "p",
            "md",
            "sk",
            "seed",
            "sorted",
            "draft.layers1",
            "draft.fors_indices",
            "draft.xmss_meta1",
            "draft.fors_split_meta",
        ]
        equalities = [
            f"{field(index)} = {value}" for index, value in enumerate(immutable)
        ]
        equalities.extend(
            f"{field(index)} = call.{name}"
            for index, name in ((26, "forest"), (27, "auth"), (29, "wots"))
        )
        equalities.append("call.limit.val = min draft.threads.val sorted.length")
        frame = " ∧\n      ".join(equalities)
        table_fields = [
            ("xmss_slots", 16, "draft.xmss_slot_count"),
            ("leaf_pks", 17, "draft.leaf_pk_count"),
            ("fors_direct", 18, "direct"),
            ("fors_split", 19, "draft.fors_split_count"),
            ("wots_sigs", 29, "draft.d"),
        ]
        tables = []
        proofs = []
        binds = re.findall(r"^  let (\w+) ←", allocation, re.MULTILINE)
        evidence = "\n".join(
            f"  obtain ⟨{name},made_{name},made⟩ := split_normal _ _ _ made"
            for name in binds
        )
        (multiplication,) = re.findall(
            r"let (\w+) ← draft.k \* draft.fors_stride", allocation
        )
        for j, (name, index, length) in enumerate(table_fields, 1):
            (fn,) = set(
                re.findall(
                    rf"(shake\.slh\.parallel\.sign\.closure_{j}\.Insts\.\w+)",
                    allocation,
                )
            )
            iterator = binds[binds.index(name) - 1]
            tables.append(f"TableOrigins {field(index)} {length} ({fn} N)")
            actual_len = multiplication if length == "direct" else length
            proofs.append(f"""  · cases Result.ok_injective made_{iterator}
    exact _root_.ParallelWorkerIterators.allocationRows _ ({fn} N) rfl {actual_len} _ made_{name}""")
        allocation_facts = " ∧\n      ".join(tables)
        prove_tables = "\n".join(proofs)
        cells = [("phase1_next", 20), ("phase1_done", 21), ("phase2_next", 22)]
        singles = [
            f"shake.slh.parallel.alloc_{key} = ok {field(ix)}" for key, ix in cells
        ]
        singles += [
            f"shake.slh.parallel.alloc_{key} _ = ok {field(ix)}"
            for key, ix in (
                ("sig_fors_cell", 26),
                ("xmss_auth_cell", 27),
                ("roots_cell", 28),
            )
        ]
        single_facts = " ∧\n      ".join(singles)
        source.append(f"""
def launch{branch} {header} : Result (Launch N ({closure} N)) := do
{allocation}  ok ⟨{count}, {capture}, sig_fors_cell, xmss_auth_cell, wots_sigs⟩

/-- Every successful allocation passes the prepared values and the exact readback
objects in the closure, with the pool limited by the sorted queue length. -/
theorem launch_frame{branch} {header} (call : Launch N ({closure} N))
    (made : launch{branch} {args}=ok call) :
    {frame} := by
  unfold launch{branch} at made
  repeat obtain ⟨_,hstep,made⟩ := split_normal _ _ _ made
  cases Result.ok_injective made
  repeat' apply And.intro
  all_goals try rfl
  cases Result.ok_injective hstep
  simp [core.cmp.impls.OrdUsize.min,alloc.vec.Vec.len]
  split
  · rw [Usize.ofNatCore_val_eq]
    exact (Nat.min_eq_right (by omega)).symm
  · exact (Nat.min_eq_left (by omega)).symm

theorem launch_allocations{branch} {header} (call : Launch N ({closure} N))
    (made : launch{branch} {args}=ok call) :
    ∃ direct, draft.k*draft.fors_stride=ok direct ∧
      {single_facts} ∧
      {allocation_facts} := by
  unfold launch{branch} at made
{evidence}
  cases Result.ok_injective made
  refine ⟨{multiplication},made_{multiplication},made_phase1_next,made_phase1_done,made_phase2_next,
    made_sig_fors_cell,made_xmss_auth_cell,made_roots_cell,?_,?_,?_,?_,?_⟩
{prove_tables}

def return{branch} {{N : Std.Usize}} (p : params.Params) (r : Array Std.U8 N) (draft : Draft)
    (call : Launch N ({closure} N)) : Result (Option (alloc.vec.Vec Std.U8)) := do
  pool.execute ({closure}{instance} N) call.limit true call.closure
{readback}

theorem return_reads{branch} {{N : Std.Usize}} (p : params.Params) (r : Array Std.U8 N) (draft : Draft)
    (call : Launch N ({closure} N)) :
    return{branch} p r draft call =
      (do pool.execute ({closure}{instance} N) call.limit true call.closure
          WorkerEffects.readBranch{branch}_tail std.sync.once_lock.OnceLock (@std.sync.once_lock.OnceLock.get)
            p r draft.d draft.hp call.forest call.auth call.wots) := rfl

theorem caller_launch{branch} {header} :
    afterSort{branch} {args} =
      (launch{branch} {args} >>= return{branch} p r draft) := by
  unfold afterSort{branch} launch{branch} return{branch}
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok]

theorem caller_result{branch} {header} (sig : alloc.vec.Vec Std.U8)
    (normal : afterSort{branch} {args} = ok (some sig)) :
    ∃ call, launch{branch} {args}=ok call ∧ return{branch} p r draft call=ok (some sig) := by
  rw [caller_launch{branch}] at normal
  exact split_normal _ _ _ normal
""")
    source.append("""
/-- The original worker returns the fallback value immediately in the two
unavailable cases, before planning, allocation or pool dispatch. -/
theorem source_unavailable {N : Std.Usize} (p : params.Params) (md : Slice Std.U8)
    (sk seed : Array Std.U8 N) (addr : address.Adrs) (r : Array Std.U8 N)
    (tree : Std.U64) (leaf : Std.U32) (threads : Std.Usize)
    (reported : pool.available_threads = ok threads) (fallback : threads<2#usize ∨ p.hp=0#u32) :
    shake.slh.parallel.sign p md sk seed addr r tree leaf = ok none := by
  rw [←setup_to_sign]
  unfold throughSetup
  simp only [reported,bind_tc_eq,bind_ok]
  rcases fallback with off|zero
  · simp only [ite_eq_left off]
  · rw [zero]; split <;> rfl
""")
    return "\n".join(source) + "\nend\nend slhdsa.WorkerSetup\n"
