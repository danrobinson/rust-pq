"""Check physical dispatch publications against the native hash specifications."""

import re
from pathlib import Path

from worker_queue_count import queue_count_witness
from worker_row_loops import index_rows, lane_rows

COMMON = """
namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ParallelWorkerHeap ParallelWorkerRuntime
open ParallelDispatchWrites ParallelWorkerCounterSafety
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited address.Adrs := ⟨⟨0#u32,0#u64,0#u32,0#u32,0#u32,0#u32⟩⟩

def physicalRowJob {N : Usize} (draft : WorkerSetup.Draft) (forest : Usize)
    (addr : address.Adrs) (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem) :=
  receipted.dispatch draft.fors_stride specialization.p.a addr sk seed draft.layers1 draft.fors_indices
    (physicalTable N .xmssSlots _ (fun _ => rfl) draft.xmss_slot_count)
    (physicalTable N .leafPks _ (fun _ => rfl) draft.leaf_pk_count)
    (physicalTable N .forsDirect _ (fun _ => rfl) forest)
    (physicalTable N .forsSplit _ (fun _ => rfl) draft.fors_split_count) item

private theorem layers_index (layers : alloc.vec.Vec (address.Adrs × U32)) (layer : U16)
    (inside : layer.val < layers.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) layers (UScalar.cast .Usize layer) =
      ok layers.val[layer.val]! := by
  have val : (UScalar.cast .Usize layer).val = layer.val := by scalar_tac
  simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,
    val,List.getElem?_eq_getElem inside,List.getElem!_eq_getElem?_getD]
"""


def native_rows_witness(generated, target, machine, perm, wide):
    output = [COMMON]
    for name, kind, key, length in (
        (
            "xmss_subtree",
            "XmssSubtree layer i z dest",
            "xmssSlots",
            "draft.xmss_slot_count",
        ),
        ("xmss_leaf", "XmssLeafPk layer", "leafPks", "draft.leaf_pk_count"),
        ("fors_direct", "ForsNodeDirect i z dest", "forsDirect", "forest"),
        ("fors_split", "ForsNodeSplit i z dest", "forsSplit", "draft.fors_split_count"),
    ):
        xmss = name.startswith("xmss")
        leaf = name == "xmss_leaf"
        idx = "draft.layers1.val[layer.val]!.2" if leaf else "i"
        height = "0#u32" if leaf else "z"
        slot = "(UScalar.cast .Usize layer)" if leaf else "dest"
        addr = "draft.layers1.val[layer.val]!.1" if xmss else "addr"
        node = "xmssNode" if xmss else "forsNode"
        args = ["(layer : U16)"] if xmss else []
        if not leaf:
            args.append("(i z : U32) (dest : Usize)")
        limits = (
            "(inside : layer.val < draft.layers1.length)"
            if xmss
            else (
                "(dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr)) (height : z.val≤14)"
            )
        )
        calc = (
            f"_root_.slhdsa.WorkerCrypto.xmss_value hp sk seed (nativeAddress {addr}) {idx} {height} room"
            if xmss
            else "_root_.slhdsa.WorkerCrypto.node_value hp sk seed (nativeAddress addr) dom i z height room"
        )
        output.append(f"""
theorem {name}_fips_row {{N : Usize}} (draft : WorkerSetup.Draft) (forest : Usize)
    (addr : address.Adrs) (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem)
    {" ".join(args)} (kind : item.kind = .{kind}) (hp : _root_.slhdsa.PN specialization.p N)
    {limits} (fits : {slot}.val < {length}.val) (room : ({idx}.val+1)*2^{height}.val≤{512 if xmss else 1048576}) :
    ∃ row : Array U8 N, _root_.slhdsa.bytes row.val =
      _root_.Spec.{node} (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes sk.val)
        {idx}.val {height}.val (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress {addr})) ∧
      ∀ fuel, (physicalRowJob draft forest addr sk seed item).receipt fuel =
        ok ([⟨.{key} {slot}.val,row⟩],()) := by
  obtain ⟨row,computed,spec⟩ := {calc}
  refine ⟨row,spec,fun fuel => ?_⟩
  unfold physicalRowJob
  rw [{name}_receipt _ _ _ _ _ _ _ _ _ _ _ _ {"layer " if xmss else ""}{"" if leaf else "i z dest "}kind]
  simp only [{"layers_index _ layer inside,bind_ok," if xmss else ""}
    {"shake.xmss.xmss_node" if xmss else "shake.fors.fors_node"},computed,bind_ok,
    index_physical _ _ _ _ _ _ fits]
""")
    (width,) = set(
        re.findall(r"\(secret : Array \(Array Std.U8 N\) (\d+)#usize\)", generated)
    )
    output.append(lane_rows(generated))
    output.append(index_rows(width))
    output.append(Path(__file__).with_name("worker-native-scalar-low.lean").read_text())
    output.append(native_group_rows(target, width, machine, perm, wide))
    output.append(
        Path(__file__)
        .with_name("worker-fors-ticket-shapes.lean")
        .read_text()
        .replace("WIDTH", str(width))
    )
    output.append(Path(__file__).with_name("worker-forest-coverage.lean").read_text())
    output.append(height_shape_witness())
    output.append(
        re.sub(
            r"(?<!\.)WIDTH",
            str(width),
            Path(__file__).with_name("worker-forest-group-shapes.lean").read_text(),
        )
    )
    output += ["end", "end slhdsa.WorkerEffects", queue_count_witness(width)]
    output += [
        "#print axioms NativeSigner.slhdsa.WorkerEffects." + name
        for name in (
            "xmss_subtree_fips_row",
            "xmss_leaf_fips_row",
            "fors_direct_fips_row",
            "fors_split_fips_row",
            "scalar_low_fips_rows",
            "group_low_fips_rows",
            "group_direct_fips_rows",
            "group_split_fips_rows",
            "physical_fips_receipt",
            "mixed_fips_fields",
            "expected_physical_fields",
            "draft_reducer_fields",
            "prepared_reducer_fields",
            "draft_outputs_empty",
            "fors_chunks",
            "scalar_fors_chunks",
            "batch_fors_chunks",
            "fors_chunk_shape",
            "batch_chunk_shape",
            "wideTree_ticket_queue",
            "scalarTree_ticket_queue",
            "vertical_ticket_queue",
            "forest_ticket_ownership",
            "prepared_split_children",
            "prepared_row_shapes",
            "prepared_key_count",
        )
    ]
    return "\n".join(output)


def native_group_rows(target, width, machine, perm, wide):
    # The x86 eight-lane queue only executes after the AVX-512 probe succeeds.
    x86 = target == "x86_64-unknown-linux-gnu"
    probe = "(detected : _root_.GatherRust.avx512Available=true)" if x86 else ""
    feature = "detected" if x86 else ""
    law = {
        "aarch64-apple-darwin": "(_root_.slhdsa.NativeVerify.apple specialization.sha3)",
        "x86_64-unknown-linux-gnu": "(_root_.slhdsa.NativeVerify.x86 detected)",
        "aarch64-unknown-linux-gnu": "_root_.slhdsa.NativeVerify.linux",
    }[target]
    preamble = f"""
private theorem group_node_values {{N : Usize}} (hp : _root_.slhdsa.PN specialization.p N)
    (sk seed : Array U8 N) (addr : address.Adrs) (ids : Array U32 {width}#usize) (active : Usize)
    (z : U32) (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (width : active.val ≤ {width}) (bounds : ∀ l < {width}, (ids.val[l]!.val+1)*2^z.val < 2^32)
    (guard : ({width}#usize) ≠ 8#usize ∨ z.val<3) {probe} :
    ∃ rows, shake.slh.parallel.shake_fors_simd.nodes_active sk seed addr ids active z = ok rows ∧
      ∀ l<active.val, _root_.slhdsa.bytes rows.val[l]!.val =
        Spec.forsNode (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes sk.val)
          ids.val[l]!.val z.val (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr)) :=
  _root_.slhdsa.spec_imp_exists (@_root_.slhdsa.ParallelLowFors.nodes_spec {machine} {perm} {wide} {law}
    N specialization.p hp sk seed (nativeAddress addr) ids active z dom width bounds guard)

private theorem group_secret_values {{N : Usize}} (hp : _root_.slhdsa.PN specialization.p N)
    (sk seed : Array U8 N) (addr : address.Adrs) (ids : Array U32 {width}#usize) (active : Usize)
    (width : active.val ≤ {width}) {probe} :
    ∃ rows, shake.slh.parallel.shake_fors_simd.secrets sk seed addr ids active = ok rows ∧
      ∀ l<active.val, _root_.slhdsa.bytes rows.val[l]!.val =
        Spec.forsSkGen (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes sk.val)
          (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr)) ids.val[l]!.val :=
  _root_.slhdsa.spec_imp_exists (@_root_.slhdsa.ParallelLowFors.secrets_spec {machine} {perm}
    N specialization.p hp sk seed (nativeAddress addr) ids active width {law})
"""
    declarations = [preamble]
    for split in (False, True):
        name = "split" if split else "direct"
        keys = "(chunk : U32) (base chunks : Usize)" if split else ""
        kind = (
            "ForsShakeSplit first active h sub chunk base chunks"
            if split
            else "ForsShakeDirect first active h"
        )
        loc = (
            "base.val+l*chunks.val+chunk.val"
            if split
            else "(first.val+l)*draft.fors_stride.val+1+h.val"
        )
        pos = (
            "(_root_.slhdsa.ParallelForsTicket.sibling draft.fors_indices specialization.p.a "
            "(core.convert.num.FromU32U8.from h) (first.val+l))"
        )
        if split:
            pos = f"({pos}*2^(h.val-sub.val)+chunk.val)"
        height = "sub" if split else "h"
        threshold = (
            "(lower : sub.val≤h.val) (part : chunk.val<2^(h.val-sub.val))"
            if split
            else ""
        )
        node = "physical_split_ids" if split else "physical_direct_ids"
        count = "draft.fors_split_count" if split else "forest"
        get_ids = (
            f"{node} N f n specialization.p.a j z delta chunk draft.fors_indices"
            if split
            else f"{node} N f n specialization.p.a j draft.fors_indices"
        )
        args = "lower deltaV partOk" if split else ""
        computation = (
            "obtain ⟨delta,subtract,deltaV,_⟩ := _root_.slhdsa.spec_imp_exists (UScalar.sub_spec (x:=j) (y:=z) (by omega))\n"
            "  have partOk : chunk.val<2^delta.val := by rwa [deltaV,jv,zv]\n  "
            if split
            else ""
        )
        if split:
            bound = (
                "have r := sub_room (sibling draft.fors_indices specialization.p.a j (treeAt f.val n.val l)) j.val z.val chunk.val rootRoom "
                "(by omega) (by simpa only [jv,zv] using part)\n    rw [deltaV]\n    omega"
            )
        else:
            bound = "change _*2^j.val < _\n    omega"
        entry = (
            "scatter_4_rows draft.fors_split_count chunk base chunks rows n widthN room fuel (by omega)"
            if split
            else "scatter_3_rows forest draft.fors_stride f j rows n widthN (fun l hl => by have := live l hl; scalar_tac) room fuel (by omega)"
        )
        declarations.append(f"""
theorem group_{name}_fips_rows {{N : Usize}} (draft : WorkerSetup.Draft) (forest : Usize)
    (addr : address.Adrs) (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem)
    (first : U16) (active h {"sub" if split else ""} : U8) {keys}
    (kind : item.kind = .{kind}) (hp : _root_.slhdsa.PN specialization.p N)
    (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (count : draft.fors_indices.length≤35) (digits : ∀ t<draft.fors_indices.length,
      draft.fors_indices.val[t]!.val<2^specialization.p.a.val)
    (enabled : 0<active.val) (width : active.val≤{width}) (capacity : first.val+active.val≤draft.fors_indices.length)
    (below : h.val<specialization.p.a.val) {threshold}
    (guard : ({width}#usize) ≠ 8#usize ∨ {height}.val<3)
    (fits : ∀ l<active.val, {loc} < {count}.val) {probe} :
    ∃ rows : Array (Array U8 N) {width}#usize, (∀ l<active.val, _root_.slhdsa.bytes rows.val[l]!.val =
      Spec.forsNode (_root_.slhdsa.Shake.params specialization.p) (_root_.slhdsa.bytes sk.val)
        {pos} {height}.val (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr))) ∧
      ∀ fuel>active.val, (physicalRowJob draft forest addr sk seed item).receipt fuel =
        ok ((List.range' 0 active.val).flatMap (fun l => [{"splitRow" if split else "directRow"} ({loc}) rows.val[l]!]),()) := by
  let f := UScalar.cast .Usize first
  let n := UScalar.cast .Usize active
  let j := core.convert.num.FromU32U8.from h
  let z := core.convert.num.FromU32U8.from {height}
  have fv : f.val=first.val := U16.cast_Usize_val_eq _
  have nv : n.val=active.val := U8.cast_Usize_val_eq _
  have jv : j.val=h.val := core.convert.num.FromU32U8.from_val_eq _
  have zv : z.val={height}.val := core.convert.num.FromU32U8.from_val_eq _
  have live (l : Nat) (hl : l < n.val) : f.val+l < draft.fors_indices.length := by omega
  {computation}obtain ⟨ids,constructed,indices⟩ := _root_.slhdsa.spec_imp_exists ({get_ids}
    hp.valid.a_le (by omega) count (by omega) (by omega) digits {args})
  have positions := fun l hl => indices l hl
  simp only [Array.getElem!_Nat_eq] at positions
  have bounds (l : Nat) (hl : l < {width}) : (ids.val[l]!.val+1)*2^z.val<2^32 := by
    have tree : treeAt f.val n.val l < draft.fors_indices.length := by
      unfold treeAt; have := Nat.min_le_right l (n.val-1); omega
    have rootRoom := sibling_room draft.fors_indices specialization.p.a j _ hp.valid.a_le (by omega) count tree (digits _ tree)
    rw [positions l hl]
    {bound}
  obtain ⟨rows,hashed,values⟩ := group_node_values hp sk seed addr ids n z dom (by omega) bounds (by simpa only [zv] using guard) {feature}
  refine ⟨rows,?_,?_⟩
  · intro l hl
    have route : treeAt f.val n.val l = first.val+l := by unfold treeAt; rw [min_eq_left (by omega),fv]
    simpa only [positions l (by omega),route,zv{",deltaV,jv" if split else ""}] using values l (by omega)
  · intro fuel enough
    have widthN : n.val≤rows.length := by change n.val≤rows.val.length; rw [rows.property]; exact (nv ▸ width)
    have room := fits
    {"simp only [← fv,← nv,← jv] at room" if not split else "simp only [← nv] at room"}
    have eq := {entry}
    unfold physicalRowJob
    simp only [receipted.dispatch,kind,receipt_lift_bind,lift,bind_tc_eq,bind_ok]
    {"rw [subtract,bind_ok]" if split else ""}
    rw [constructed,bind_ok,hashed,bind_ok]
    simpa only [fv,nv,jv] using eq
""")
    declarations.append(
        Path(__file__)
        .with_name("worker-native-group-low.lean")
        .read_text()
        .replace("WIDTH", str(width))
        .replace("MACHINE", machine)
        .replace("PROBE", probe)
        .replace("FEATURE", feature)
    )
    declarations.append(
        Path(__file__)
        .with_name("worker-native-row-spec.lean")
        .read_text()
        .replace("WIDTH", str(width))
        .replace(
            "TARGET_FEATURE",
            "_root_.GatherRust.avx512Available=true" if x86 else "True",
        )
        .replace("ITEM_GUARD", "(enabled : RowFeature item)" if x86 else "")
        .replace(
            "GROUP_FEATURE",
            "(by simpa only [RowFeature,kind] using enabled)" if x86 else "",
        )
        .replace("MEMBER_FEATURE", "(enabled item found)" if x86 else "")
        .replace("ITEM_FEATURE", "enabled" if x86 else "")
        .replace(
            "JOBS_GUARD", "(enabled : ∀ item∈jobs.val, RowFeature item)" if x86 else ""
        )
        .replace("JOB_FEATURE", "(enabled _ (List.getElem_mem inside))" if x86 else "")
        .replace(
            "DRAFT_GUARD",
            "(enabled : ∀ item∈draft.jobs.val, RowFeature item)" if x86 else "",
        )
        .replace(
            "DRAFT_FEATURE",
            "(fun item h => enabled item (permutation.mem_iff.mp h))" if x86 else "",
        )
    )
    return "\n".join(declarations)


def height_shape_witness():
    template = Path(__file__).with_name("worker-forest-height-shapes.lean").read_text()
    common, theorem = template.split("theorem HEIGHT_shapes", 1)
    normal = """obtain ⟨split,delta,returned⟩ := WorkerSetup.split_normal _ _ _ returned
  have sv := (WorkerSetup.sub_value delta).2"""
    saturating = """let split := core.num.U32.saturating_sub j sub
  have sv : split.val=j.val-sub.val := by
    change (0 ⊔ (j.val-sub.val)) % 2^32 = _
    rw [Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by omega)]
  try simp only [lift,bind_ok] at returned
  try simp only [←show split = core.num.U32.saturating_sub j sub from rfl] at returned"""
    low_action = """obtain ⟨weight,_,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    obtain ⟨js1,push,returned⟩ := WorkerSetup.split_normal _ _ _ returned
    have lowInv : ShapePrefix initial draft forest (js1,ms,start) := by
      refine ⟨coverage_extend inv.witnesses ⟨_,(WorkerSetup.push_normal _ _ _ push).symm⟩,?_⟩
      intro last enough item member
      change item∈js1.val at member
      rw [WorkerSetup.push_normal _ _ _ push,List.mem_append] at member
      rcases member with old | new
      · exact inv.shaped last enough item old
      · obtain rfl := List.mem_singleton.mp new
        right
        exact ⟨inside,depth,by dsimp;omega⟩"""
    return common + "\n".join(
        ("theorem HEIGHT_shapes" + theorem)
        .replace("HEIGHT", name)
        .replace("DELTA", delta)
        .replace("CHUNKS", chunks)
        .replace("TREE", name.replace("Height", "Tree"))
        .replace("LOOP", "sign_loop4" if name == "wideHeight" else "sign_loop8")
        .replace("ARGS", "lo sub" if name == "wideHeight" else "sub lo")
        .replace("CURRENT_INV", "inv" if name == "wideHeight" else "lowInv")
        .replace("LOW_ACTION", "" if name == "wideHeight" else low_action)
        for name, delta, chunks in (
            ("wideHeight", saturating, "fors_chunks"),
            ("scalarHeight", normal, "scalar_fors_chunks"),
        )
    )
