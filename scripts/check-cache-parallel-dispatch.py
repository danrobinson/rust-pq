#!/usr/bin/env python3
"""Re-extract both parallel signing callers and their fallbacks on each replay target."""
import json
import re
from pathlib import Path
import runpy
import tempfile
import subprocess

endtoend = runpy.run_path(str(Path(__file__).with_name("check-cache-endtoend.py")))
facade = endtoend["facade"]
lean = endtoend["LEAN"]
decls = endtoend["generated_declarations"]
module = "CacheopsRust.cache.parallelSign"
families = ("sha2", "shake")
worker_arms = runpy.run_path(str(Path(__file__).with_name("parallel-proof") / "cached_worker_arms.py"))
portable_hosts = ("i686-unknown-linux-gnu", "powerpc64-unknown-linux-gnu")
extra_x86_hosts = facade["X86_HOSTS"][1:]


def packed_target(target):
    return target not in portable_hosts


def check_owned_extension():
    toolchain = lean.parent / ".tools/aeneas/charon"
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], cwd=toolchain, text=True).strip()
    vec = Path(sysroot, "lib/rustlib/src/rust/library/alloc/src/vec")
    bodies = {
        "mod.rs": [
            """fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
                <Self as SpecExtend<T, I::IntoIter>>::spec_extend(self, iter.into_iter())
            }""",
            """unsafe fn append_elements(&mut self, other: *const [T]) {
                self.reserve(other.len()); unsafe { self.append_elements_unreserved(other); }
            }""",
            """unsafe fn append_elements_unreserved(&mut self, other: *const [T]) {
                let count = other.len(); let len = self.len();
                if count > 0 {
                    unsafe { ptr::copy_nonoverlapping(other as *const T, self.as_mut_ptr().add(len), count) };
                }
                self.len += count;
            }""",
        ],
        "spec_extend.rs": [
            """impl<T, A1: Allocator, A2: Allocator> SpecExtend<T, IntoIter<T, A2>> for Vec<T, A1> {
                fn spec_extend(&mut self, iterator: IntoIter<T, A2>) {
                    unsafe { self.append_elements(iterator.as_slice() as _); }
                    iterator.forget_remaining_elements_and_dealloc();
                }
            }""",
        ],
        "into_iter.rs": [
            """pub fn as_slice(&self) -> &[T] {
                unsafe { slice::from_raw_parts(self.ptr.as_ptr(), self.len()) }
            }""",
            """pub(crate) fn forget_remaining_elements_and_dealloc(self) {
                let mut this = ManuallyDrop::new(self); unsafe { this.dealloc_only(); }
            }""",
        ],
    }
    for name, fragments in bodies.items():
        source = re.sub(r"//[^\n]*", "", (vec / name).read_text())
        normalized = "".join(source.split())
        for fragment in fragments:
            if normalized.count("".join(fragment.split())) != 1:
                raise ValueError(f"pinned owned Vec extension changed in {name}")


def check(target, scratch):
    rust_modules = [f"crate::cache::{family}_ops::" for family in families]
    fresh = endtoend["extract_target"](
        target, scratch, [name + "sign_from_digest" for name in rust_modules],
        (*endtoend["OPAQUES"], *(name + "sign_parallel" for name in rust_modules)),
        features="parallel,platform-sha2",
    )
    checked = decls(lean / "Parallel/CacheDispatchProgram.lean", module)
    for kind in ("Types", "Funs"):
        extracted = decls(fresh / f"{kind}.lean", "CacheopsRust", strict=True)
        common = decls(lean / f"Cacheops/{kind}.lean", "CacheopsRust")
        for name, body in extracted.items():
            for family in families:
                entry = f"cache.{family}_ops."
                if name == entry + "sign_from_digest":
                    expected = body.replace("def " + name, "def " + family + "Caller")
                    expected = expected.replace("{N : Std.Usize}", "{N : Std.Usize} (worker : " + family + "Worker N)", 1)
                    expected = expected.replace(entry + "sign_parallel", "worker")
                    if expected != checked[family + "Caller"]:
                        raise ValueError(f"parallel dispatch changed on {target}: {name}")
                    break
            else:
                if common.get(name) != body:
                    raise ValueError(f"parallel caller dependency differs on {target}: {name}")
        if kind == "Funs" and any(f"cache.{f}_ops.sign_from_digest" not in extracted for f in families):
            raise ValueError(f"missing a parallel caller on {target}")


def check_xmss_plan(family, translated, model):
    prefix = f"cache.{family}_ops.sign_parallel"
    names = {prefix + "_loop1_loop0": "heights", prefix + "_loop1": "layers"}
    for original, name in names.items():
        for suffix in ("", ".body"):
            expected = model[name + suffix]
            expected = expected.replace(" {J : Type} (xmss : Usize → U32 → Usize → J)", "")
            for source, local in names.items():
                expected = re.sub(r"\b" + local + r"(\.body)? xmss\b",
                                  lambda m: source + (m[1] or ""), expected)
            expected = expected.replace("def " + name + suffix + " ", "def " + original + suffix + " ")
            expected = expected.replace(" × J", " × " + prefix + ".Job")
            expected = expected.replace("xmss j height slot", prefix + ".Job.Xmss j height slot")
            if expected != translated[original + suffix]:
                raise ValueError(f"cached planner changed in {original}{suffix}")


def check_group_wrappers(target, scratch):
    simd = "crate::cache::shake_ops::simd::"
    group_names = {"fors_group_level": "groupLevel", "fors_group_secrets": "groupSecrets"}
    fresh = endtoend["extract_target"](target, scratch, [simd + name for name in group_names],
        [simd + "fors_nodes", simd + "fors_secrets"], features="parallel,platform-sha2")
    source = decls(fresh / "Funs.lean", "CacheopsRust", strict=True)
    shared = " ".join((lean / "Shakebatch/SignProgram.lean").read_text().split())
    model = decls(lean / "Parallel/CacheShakeValues.lean", module + ".shakePlan")
    prefix = "cache.shake_ops.simd."
    shared_prefix = "shake.fors_batch.sign"
    width = 3 if target == "aarch64-unknown-linux-gnu" else 8
    for name, local in group_names.items():
        original = prefix + name
        for key, body in source.items():
            if key.startswith(original + "."):
                if body.replace(original, shared_prefix) not in shared:
                    raise ValueError(f"{target} cached SHAKE group callback changed in {key}")
        expected = model[local].split(" := do ", 1)[1]
        actual = source[original].split(" := do ", 1)[1]
        actual = actual.replace(original + ".", "").replace(f"{width}#usize", "machine.width")
        actual = actual.replace("selections", "digits").replace("(first, active, p, digits)",
            "(first,active,toSlhParams p,digits)")
        actual = actual.replace("let indices ←", "let ids ←").replace(" indices j", " ids height")
        actual = actual.replace("let a ← core.array.Array.map", "let siblings ← core.array.Array.map")
        actual = actual.replace(prefix + "fors_nodes sk seed addr a j",
            "shake.fors_batch.nodes sk seed (toSlhAdrs a) siblings height")
        actual = actual.replace(prefix + "fors_secrets sk seed addr indices",
            "shake.fors_batch.secrets sk seed (toSlhAdrs a) ids")
        if actual != expected:
            raise ValueError(f"{target} cached SHAKE packed wrapper changed in {original}")


def check_worker_guards(target, scratch):
    """Translate the callers and closure methods with only the two fill bodies opaque.

    Aeneas cannot yet merge the nested loans in the worker closures. Only
    abstract the failing Fn::call bodies after checking the worker arms in LLBC.
    """
    scratch.mkdir()
    roots = [f"crate::cache::{family}_ops::sign_parallel" for family in families]
    artifact = scratch / "guards.llbc"
    run = facade["run"]
    run([endtoend["CHARON"], "cargo", "--preset=aeneas", "--no-dedup-serialized-ast",
         *(arg for root in roots for arg in ("--start-from", root, "--include", root)),
         "--opaque", "crate", "--include", "crate::params::Params", "--dest-file", artifact,
         "--", "--locked", "--features", "parallel,platform-sha2", "--target", target],
        endtoend["ROOT"] / "rust")
    data = json.loads(artifact.read_bytes())
    if data["has_errors"]:
        raise ValueError(f"Charon reported errors for {target}")
    entries = set()
    callbacks = []
    collections = []
    for function in data["translated"]["fun_decls"]:
        if not function:
            continue
        path = function["item_meta"]["name"]
        names = [part.get("Ident", [None])[0] for part in path]
        if names[:2] != ["slhdsa", "cache"] or names[2:4] not in (
            ["sha2_ops", "sign_parallel"], ["shake_ops", "sign_parallel"]
        ):
            continue
        if len(path) == 4 and "Structured" in function["body"]:
            entries.add(names[2])
        elif len(path) == 6 and "Impl" in path[4] and names[5] in ("call_mut", "call_once", "call"):
            if names[5] == "call_mut":
                collection = worker_arms["collection_callback"](data["translated"], function)
                if collection is not None:
                    collections.append((names[2], collection))
            if names[5] == "call":
                family = names[2].removesuffix("_ops")
                worker_arms["check_ticket_claim"](data["translated"], function, family)
                worker_arms["check_arm"](data["translated"], function, family)
                worker_arms["check_slot_mutation"](data["translated"], function, family)
                constructors = ("ForsNode", "ForsSmall") if family == "sha2" else ("ForsGroupLevel", "ForsGroupSmall")
                for constructor in constructors:
                    worker_arms["check_arm"](data["translated"], function, family, constructor,
                                             packed_enabled=packed_target(target))
                callbacks.append(names[2])
                function["body"] = "Opaque"
    if (entries != {"sha2_ops", "shake_ops"} or sorted(callbacks) != sorted(entries)
            or sorted(collections) != [(entry, i) for entry in sorted(entries) for i in (1, 2, 3)]):
        raise ValueError(f"missing cached worker bodies on {target}")
    artifact.write_text(json.dumps(data))
    run([endtoend["AENEAS"], "-backend", "lean", "-abort-on-error", "-no-progress-bar",
         "-split-files", "-namespace", "CacheopsRust", "-dest", scratch, artifact], endtoend["ROOT"])
    check_closure_methods(scratch)
    check_extracted_workers(target, scratch)


def check_closure_methods(scratch):
    """Kernel-check equations on the fresh Aeneas methods, retaining their external calls."""
    parser = facade["common"]
    types = (scratch / "TypesExternal_Template.lean").read_text()
    external = (scratch / "FunsExternal_Template.lean").read_text()
    declarations = parser["declarations"](parser["body"](scratch / "Funs.lean", "CacheopsRust"))
    code = ["import Aeneas", "open Aeneas Aeneas.Std Result ControlFlow Error",
            "noncomputable section", types[types.index("/--"):],
            "namespace CacheopsRust", parser["body"](scratch / "Types.lean", "CacheopsRust"),
            "end CacheopsRust", "open CacheopsRust"]
    for item in parser["declarations"](external[external.index("/--"):]):
        if re.search(r"\baxiom\s+(?:std\.sync\.once_lock\.OnceLock\.new|"
                     r"cache\.(?:sha2|shake)_ops\.sign_parallel\.closure_4\.Insts\.CoreOpsFunctionFnTupleTuple\.call)\b", item):
            code.append(item)
    code.append("namespace CacheopsRust")
    for item in declarations:
        name = re.search(r"\bdef\s+(cache\.\w+_ops\.sign_parallel\.closure[^\s]*)", item)
        if name and (".closure_4." not in name[1] or name[1].endswith((".call_mut", ".call_once"))):
            code.append(item)
    template = (Path(__file__).parent / "cache-proof/ClosureMethods.lean.in").read_text()
    code.extend(template.replace("FAMILY", family) for family in families)
    code.append("end CacheopsRust")
    names = [f"CacheopsRust.cache.{family}_ops.sign_parallel.{name}" for family in families for name in
             ("compare_mut", "compare_once", "sort_less", "job_mut", "job_once", "collect_jobs", "xmss_slot_mut",
              "xmss_slot_once", "fors_slot_mut", "fors_slot_once", "worker_mut", "worker_once")]
    external = [f"cache.{family}_ops.sign_parallel.closure_4.Insts.CoreOpsFunctionFnTupleTuple.call"
                for family in families] + ["std.sync.once_lock.OnceLock.new"]
    worker_arms["audit_proofs"](scratch / "ClosureMethods.lean", code, names, external, facade["run"], lean)


def check_collections(parent, signer, target):
    iterator = "core.iter.traits.iterator"
    job = signer + ".Job"
    vec_iter = f"({iterator}.IteratorVecIntoIter (Std.U64 × {job}))"
    range_iter = f"({iterator}.IteratorRange core.iter.range.StepUsize)"
    table_cell = "(std.sync.once_lock.OnceLock (Array Std.U8 N))"
    map_method = iterator + ".Iterator.map.default"
    collect_method = iterator + ".Iterator.collect.default"
    map_trait = "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator"
    vec_collect = "core.iter.traits.collect.FromIteratorVec"
    queue = "let ii ← alloc.vec.IntoIteratorVec.into_iter weighted_jobs3 "
    for index, variable, output, inputs, method, argument, item in (
        (1, "m", "jobs", vec_iter, "TuplePairU64JobJob", "ii", job),
        (2, "m1", "xmss_slots", range_iter, "TupleUsizeOnceLockArrayU8N",
         "{ start := 0#usize, «end» := xmss_count }", table_cell),
        (3, "m2", "fors_slots", range_iter, "TupleUsizeOnceLockArrayU8N",
         "{ start := 0#usize, «end» := fors_total_nodes }", table_cell),
    ):
        closure = f"({signer}.closure_{index}.Insts.CoreOpsFunctionFnMut{method} N)"
        queue += (f"let {variable} ← {map_method} {inputs} {closure} {argument} () "
                  f"let {output} ← {collect_method} ({map_trait} {inputs} {closure}) "
                  f"({vec_collect} {item}) {variable} ")
    if parent.count("let weighted_jobs3 := deref_mut_back " + ("s2 " if ".sha2_" in signer else "s1 ") + queue) != 1:
        raise ValueError(f"{target} {signer} cached queue or empty slot collection changed")


def check_extracted_workers(target, scratch):
    model = (lean / "Parallel/CacheWorkerGuard.lean").read_text()
    prefix = model.split("  := do\n", 1)[1].split("      resume p1 active_layers workers\n", 1)[0]
    prefix = prefix.replace("let workers ← query", "let workers ← pool.available_threads")
    generated = (scratch / "Funs.lean").read_text()
    sha2_plan = decls(lean / "Parallel/CacheSha2Plan.lean", module + ".sha2Plan")
    shake_plan = decls(lean / "Parallel/CacheShakePlan.lean", module + ".shakePlan")
    planner_model = decls(lean / "Parallel/CacheXmssPlanner.lean", module + ".plan")
    layers_model = decls(lean / "Parallel/CacheLayerTable.lean", module)
    hypertree_source = (lean / "Parallel/CacheHypertree.lean").read_text()
    hypertree_body, hypertree_loop = hypertree_source.split("def hypertree.body ", 1)[1].split(
        "@[rust_loop]\ndef hypertree ", 1)
    expected_hypertree = " ".join(hypertree_body.split()).split(" := do ", 1)[1]
    expected_hypertree = expected_hypertree.replace("CacheopsRust.cache.", "cache.")
    expected_loop = " ".join(hypertree_loop.split("abbrev Nodes", 1)[0].split()).split(" := ", 1)[1]
    auth_model = decls(lean / "Parallel/CacheAuthRead.lean", "slhdsa.ParallelCachedAuthRead")
    copy_model = decls(lean / "Parallel/CacheForsRead.lean", "slhdsa.ParallelCachedRead")
    copied = decls(scratch / "Funs.lean", "CacheopsRust")
    pack_model = (lean / "Parallel/CacheForestPrefix.lean").read_text()
    pack_body = pack_model.split(":= do\n", 1)[1].split("  ok (sig2,fors)", 1)[0]
    for family in families:
        entry = generated.split(f"def cache.{family}_ops.sign_parallel\n", 1)[1]
        body = entry.split("  := do\n", 1)[1]
        if not body.startswith(prefix + "      let i1 ← lift (UScalar.cast .Usize p1.d)\n"):
            raise ValueError(f"{target} {family} cached worker fallback changed")
        loop = f"cache.{family}_ops.sign_parallel_loop3"
        if family == "sha2":
            pattern = "cache.sha2_ops.sign_parallel"
            for loop_name, local in ((pattern + "_loop2_loop0", "highs"), (pattern + "_loop2", "forest")):
                for suffix in ("", ".body"):
                    normalized = copied[loop_name + suffix].replace(pattern + "_loop2_loop0", "highs")
                    normalized = normalized.replace(pattern + "_loop2", "forest").replace(pattern + ".Job", "Job")
                    if normalized != sha2_plan[local + suffix]:
                        raise ValueError(f"{target} cached SHA-2 FORS loop changed in {loop_name}{suffix}")
            node_model = (lean / "Parallel/CacheForsNode.lean").read_text()
            node_ops = node_model.split(":= do\n", 1)[1].split("    ok (weight,h,node_idx,slot)", 1)[0]
            node_store = ("let weighted_jobs1 ← alloc.vec.Vec.push weighted_jobs (weight, "
                          "cache.sha2_ops.sign_parallel.Job.ForsNode h node_idx slot) "
                          "ok (cont (iter1, weighted_jobs1))")
            branch = copied["cache.sha2_ops.sign_parallel_loop2_loop0.body"].split("| some h => ", 1)[1]
            if " ".join(node_ops.split()) + " " + node_store != branch:
                raise ValueError(f"{target} cached SHA-2 FORS planner operands changed")
        else:
            pattern = "cache.shake_ops.sign_parallel"
            for local, source in (("highs", pattern + "_loop2_loop0"), ("groups", pattern + "_loop2")):
                for suffix in ("", ".body"):
                    normalized = copied[source + suffix].replace(pattern + "_loop2_loop0", "highs")
                    normalized = normalized.replace(pattern + "_loop2", "groups").replace(pattern + ".Job", "Job")
                    expected = shake_plan[local + suffix]
                    if local == "groups" and not packed_target(target):
                        expected = expected.replace(" (group_w : Std.Usize)", "")
                        expected = expected.replace("i i1 group_w small_end", "i i1 small_end")
                        expected = expected.replace("OrdUsize.min i3 group_w", "OrdUsize.min i3 1#usize")
                    if normalized != expected:
                        raise ValueError(f"{target} cached SHAKE FORS loop changed in {source}{suffix}")
        check_xmss_plan(family, copied, planner_model)
        layers = f"cache.{family}_ops.sign_parallel_loop0"
        for suffix in ("", ".body"):
            if copied[layers + suffix].replace(layers, "build_layers_loop") != layers_model["build_layers_loop" + suffix]:
                raise ValueError(f"{target} {family} cached layer loop changed")
        auth_loops = [f"cache.{family}_ops.sign_parallel_loop4_loop{n}" for n in (0, 1)]
        for name, checked in [(loop, copy_model), *((auth, auth_model) for auth in auth_loops)]:
            for suffix in ("", ".body"):
                expected = copied[name + suffix].replace(name, "copy")
                expected = expected.replace("std.sync.once_lock.OnceLock.get", "ParallelSignJoin.readCell")
                expected = expected.replace("std.sync.once_lock.OnceLock", "Option")
                if expected != checked["copy" + suffix]:
                    raise ValueError(f"{target} {name}{suffix} cached readback changed")
        layer = copied[f"cache.{family}_ops.sign_parallel_loop4.body"]
        recovery = "xmss.xmss_pk_from_sig" if family == "sha2" else "cache.shake_ops.xmss_pk_from_sig"
        seed = "seed" if family == "sha2" else "pk_seed"
        wots = "wots.wots_sign" if family == "sha2" else "cache.shake_ops.wots_sign"
        append = ("let start := alloc.vec.Vec.len sig let i7 ← address.WOTS_HASH "
                  "let a ← address.Adrs.with_type addr i7 let a1 ← address.Adrs.with_keypair a index "
                  f"let v ← {wots} root sk_seed {seed} a1 let sig1 ← "
                  "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global "
                  "(core.iter.traits.collect.IntoIteratorVec Std.U8) sig v")
        if layer.count(append) != 1:
            raise ValueError(f"{target} {family} cached WOTS input or extension changed")
        segment = ("let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) "
                   f"sig2 {{ start }} let root1 ← {recovery} "
                   "{ n := i, h := i1, d := i2, hp := i3, a := i4, k := i5, m := i6 } "
                   f"index s root {seed} addr")
        if layer.count("let start := alloc.vec.Vec.len sig ") != 1 or layer.count(segment) != 2:
            raise ValueError(f"{target} {family} cached XMSS recovery range or input changed")
        for auth in auth_loops:
            call = f"{auth} {{ start := 0#u32, «end» := i3 }} i3 xmss_slots sig1 j"
            if layer.count(call) != 1:
                raise ValueError(f"{target} {auth} cached XMSS read inputs changed")
        projected = layer.split(" := do ", 1)[1]
        projected = projected.replace("| some p => let (j, (addr, index)) := p",
                                      "| some (j, (addr, index)) =>")
        projected = projected.replace(append,
            "let start := alloc.vec.Vec.len sig let sig1 ← layerWots seed sig root sk addr index")
        projected = projected.replace(segment,
            "let root1 ← recoverLayer seed p index sig2 start root addr")
        for auth in auth_loops:
            projected = projected.replace(auth, "ParallelCachedAuthRead.copy")
        projected = re.sub(r"\bi2\b", "p.d", projected)
        projected = re.sub(r"\bi3\b", "p.hp", projected)
        projected = projected.replace("Std.U32", "U32")
        if projected != expected_hypertree:
            raise ValueError(f"{target} {family} cached hypertree branches or operands changed")
        loop_name = f"cache.{family}_ops.sign_parallel_loop4"
        projected_loop = copied[loop_name].split(" := do ", 1)[1].replace(
            f"{loop_name}.body i i1 i2 i3 i4 i5 i6 sk_seed {seed}",
            "hypertree.body p sk seed")
        if projected_loop != expected_loop:
            raise ValueError(f"{target} {family} cached hypertree loop state changed")
        parent = " ".join(body.split())
        # These fields are the operands of the closure arm in the original LLBC.
        captured = "seed" if family == "sha2" else "pk_seed"
        closure = (f"pool.execute (cache.{family}_ops.sign_parallel.closure_4."
                   "Insts.CoreOpsFunctionFnTupleTuple N) active_workers true "
                   f"(next, jobs, layers1, sk_seed, {captured}, xmss_slots,")
        if family == "sha2":
            closure += " fors_adrs, fors_slots, fors_stride, p1)"
        elif packed_target(target):
            closure += " p1, fors_indices, fors_adrs, fors_stride, fors_slots)"
        else:
            closure += " fors_indices, p1, fors_adrs, fors_stride, fors_slots)"
        if parent.count(closure) != 1:
            raise ValueError(f"{target} {family} cached worker captures changed")
        alignment = 4 if target == "i686-unknown-linux-gnu" else 8
        worker_count = ("let i10 := alloc.vec.Vec.len jobs let i11 ← lift (core.cmp.impls.OrdUsize.max i10 1#usize) "
                        "let active_workers ← lift (core.cmp.impls.OrdUsize.min workers i11) "
                        f"let next ← core.sync.atomic.AtomicUsizeAlign{alignment}Usize.new 0#usize ")
        if parent.count(worker_count + closure) != 1:
            raise ValueError(f"{target} {family} cached worker count or ticket initialization changed")
        signer = f"cache.{family}_ops.sign_parallel"
        check_collections(parent, signer, target)
        plan_args = (f"let weighted_jobs := alloc.vec.Vec.with_capacity (Std.U64 × {signer}.Job) i8 "
                     f"let weighted_jobs1 ← {signer}_loop1 {{ start := 0#usize, «end» := active_layers }} "
                     "p1.hp weighted_jobs")
        if parent.count(plan_args) != 1:
            raise ValueError(f"{target} {family} cached XMSS queue arguments changed")
        if family == "sha2":
            inputs_model = (lean / "Parallel/CacheSha2Inputs.lean").read_text()
            operations = inputs_model.split(" := do\n", 1)[1].split("  ok (fors_indices,", 1)[0]
            operations = " ".join(operations.replace("slhdsa.util.", "util.").split())
            if parent.count(operations + " " + plan_args) != 1:
                raise ValueError(f"{target} cached SHA-2 digest or allocation operands changed")
            queue_to_sort = (f"let small_end ← lift (core.cmp.impls.OrdU32.min p1.a 8#u32) "
                "let s := alloc.vec.Vec.deref fors_indices let i9 ← core.slice.Slice.iter s let iter ← "
                "core.iter.traits.iterator.Iterator.enumerate.trait_default "
                "(core.iter.traits.iterator.IteratorSliceIter Std.U32) i9 let weighted_jobs2 ← "
                f"{signer}_loop2 iter p1.a fors_stride weighted_jobs1 small_end "
                "let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weighted_jobs2) let s2 ← "
                f"core.slice.Slice.sort_unstable_by ({signer}.closure.Insts."
                "CoreOpsFunctionFnMutPairShared0PairU64JobShared1PairU64JobOrdering N) s1 () "
                "let weighted_jobs3 := deref_mut_back s2")
            if parent.count(queue_to_sort) != 1:
                raise ValueError(f"{target} cached SHA-2 FORS queue or sort input changed")
        else:
            inputs_model = (lean / "Parallel/CacheSha2Inputs.lean").read_text()
            inputs_body = inputs_model.split(" := do\n", 1)[1].split("  ok (fors_indices,", 1)[0]
            operations = " ".join(inputs_body.replace("slhdsa.util.", "util.").split())
            width_policy = ("let b1 ← cache.shake_ops.simd.available N let group_w ← if b1 "
                            "then shake256.parallel.WIDTH else ok 1#usize " if packed_target(target)
                            else "")
            before, after = operations.split("let i6 ← ", 1)
            if parent.count(before + width_policy + "let i6 ← " + after + " " + plan_args) != 1:
                raise ValueError(f"{target} cached SHAKE digest, width selection or allocation changed")
            iterator_width = "group_w" if packed_target(target) else "1#usize"
            group_arg = " group_w" if packed_target(target) else ""
            grouped_plan = ("let small_end ← lift (core.cmp.impls.OrdU32.min p1.a 7#u32) "
                "let i9 ← lift (UScalar.cast .Usize p1.k) let iter ← "
                "core.iter.traits.iterator.Iterator.step_by.trait_default "
                "(core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) "
                f"{{ start := 0#usize, «end» := i9 }} {iterator_width} "
                f"let weighted_jobs2 ← {signer}_loop2 iter p1.a p1.k{group_arg} weighted_jobs1 small_end "
                "let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weighted_jobs2) let s1 ← "
                f"core.slice.Slice.sort_unstable_by ({signer}.closure.Insts."
                "CoreOpsFunctionFnMutPairShared0PairU64JobShared1PairU64JobOrdering N) s () "
                "let weighted_jobs3 := deref_mut_back s1")
            if parent.count(grouped_plan) != 1:
                raise ValueError(f"{target} cached SHAKE FORS queue operands changed")
        layer_entry = ("let i1 ← lift (UScalar.cast .Usize p1.d) let layers := "
                       "alloc.vec.Vec.with_capacity (address.Adrs × Std.U32) i1 let layers1 ← "
                       f"{layers} {{ start := 0#u32, «end» := p1.d }} p1.hp tree leaf layers")
        if parent.count(layer_entry) != 1:
            raise ValueError(f"{target} {family} cached layer table arguments changed")
        fragment = parent.split("let i12 ← params.Params.sig_bytes p1 ", 1)[1].split(" let root ← ", 1)
        randomizer, forest = ("s3", "s4") if family == "sha2" else ("s2", "s3")
        recovery = (f"fors.fors_pk_from_sig p1 {forest} md seed fors_adrs" if family == "sha2" else
                    f"cache.shake_ops.fors_pk_from_sig p1 {forest} md pk_seed fors_adrs")
        if not fragment[1].startswith(recovery + " "):
            raise ValueError(f"{target} {family} cached FORS recovery arguments changed")
        layer_slice = "s5" if family == "sha2" else "s4"
        suffix = (f"let {layer_slice} := alloc.vec.Vec.deref layers1 "
                  f"let i13 ← core.slice.Slice.iter {layer_slice} let iter2 ← "
                  "core.iter.traits.iterator.Iterator.enumerate.trait_default "
                  "(core.iter.traits.iterator.IteratorSliceIter (address.Adrs × Std.U32)) i13 "
                  f"let sig3 ← {loop_name} iter2 p1.n p1.h p1.d p1.hp p1.a p1.k p1.m "
                  f"sk_seed {seed} top_tree layer_d2_hit layers1 xmss_slots sig2 root ok (some sig3)")
        if not fragment[1].startswith(recovery + " " + suffix):
            raise ValueError(f"{target} {family} cached hypertree entry or return changed")
        aliases = {"cap": "i12", "s": randomizer, "start": "fors_start", "iter": "iter1",
                   "slots": "fors_slots", "fors": forest, "copy": loop, "U8": "Std.U8"}
        # Keep the RangeFrom field name while renaming its local initializer.
        expected = pack_body.replace("{ start :=", "{ FIELD :=")
        expected = re.sub(r"\b\w+\b", lambda m: aliases.get(m[0], m[0]), expected)
        expected = expected.replace("FIELD", "start").replace("ParallelWorkerIterators.borrowed",
            "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter alloc.alloc.Global")
        if " ".join(expected.split()) != fragment[0]:
            raise ValueError(f"{target} {family} cached FORS prefix changed")




def audit():
    facade["run"](["lake", "build", "Parallel.WorkerMir", "Cachepath.PlatformPortable",
                   "Parallel.CacheArmResetLayout", "Parallel.CacheArmSingleReadback", "Parallel.CacheArmJoinedBytes", "Parallel.CacheArmWorkerRouting", "Parallel.CacheArmWorkerPath", "Parallel.CacheArmDispatchSites", "Parallel.CacheArmCoherence", "Parallel.CacheMessageEntry", "Parallel.CacheParallelNativeVerify", "Parallel.CacheRuntimeBounds",
                   "Parallel.CachePoolJoin", "Parallel.CacheAppleSourcePlan", "Parallel.CacheAppleCellInit", "Parallel.CacheTSOReadback", "Parallel.CacheCopyBytes", "Parallel.CacheAbsentPublication"], lean)
    facade["audit_theorems"]("Parallel.CacheHypertree", [f"{module}.hypertree_fips"])
    facade["audit_theorems"]("Parallel.CacheShakePlan", [
        f"{module}.shakePlan.{name}" for name in ("groups_spec", "grouped_ownership", "sorted_ownership")
    ])
    facade["audit_theorems"]("Parallel.CacheShakeValues", [
        f"{module}.shakePlan.{name}" for name in ("group_secrets_values", "group_level_values",
                                                  "scalar_secret_value", "scalar_level_value")
    ])
    facade["audit_theorems"]("Parallel.CacheShakeSchedule", [
        f"{module}.shakePlan.{name}" for name in ("ticket_writes", "digest_signature")
    ])
    facade["audit_theorems"]("Parallel.CacheShakeHosted", [
        f"{module}.shakePlan.{host}_digest_signature" for host in ("apple", "linux_arm", "linux_x86")
    ])
    facade["audit_theorems"]("Parallel.CachePrepared", [
        f"{module}.{name}" for name in ("sha2_prepare_fips", "shake_prepare_fips", "prepared_cache_indices",
                                       "prepared_signature_body")
    ])
    facade["audit_theorems"]("Parallel.CacheTickets", [
        "ParallelCached.Tickets.fair_maximal", "ParallelCached.Tickets.fair_join"
    ])
    facade["audit_theorems"]("Parallel.CacheRuntime", [
        f"{module}.{name}" for name in ("bounded_counter", "run_sorted_spec", "sha2_runtime_caller", "shake_runtime_caller")
    ])
    facade["audit_theorems"]("Parallel.CacheRuntimeBounds", [
        f"{module}.{name}" for name in ("fair_runtime_receipt", "cached_counter_fits")
    ])
    facade["audit_theorems"]("Parallel.PoolPackedLog", [
        "ParallelPool.Lease.Worker.MirLog.packed_exact",
        "ParallelPool.Lease.Worker.MirLog.readAt_complete",
        "ParallelPool.Lease.Worker.issued_packed_bound",
    ])
    facade["audit_theorems"]("Parallel.PoolCellLog", [
        "ParallelPool.Lease.CellLog.visible",
        "ParallelPool.Lease.CellLog.load_copy",
    ])
    facade["audit_theorems"]("Parallel.PoolFiniteExit", [
        "ParallelPool.Lease.Worker.WorkerClock.finite_exit",
        "ParallelPool.Lease.Worker.DispatchRecord.success",
    ])
    facade["audit_theorems"]("Parallel.CacheAbsentPublication", ["slhdsa.ParallelCachedRead.forest_unpublished"])
    facade["audit_theorems"]("Parallel.CacheMessageEntry", [
        f"{module}.message_entry", f"{module}.public_call", f"{module}.MessageFields.for_cache_entry",
    ])
    facade["audit_theorems"]("Parallel.CacheAppleCellInit", [
        f"{module}.AppleAllocator.{name}" for name in ("mem_initRows", "initRows_empty", "initRows_get", "captured_init_bytes")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleSourcePlan", [
        f"{module}.{name}" for name in ("SourcePlan.member_value", "SourcePlan.read_packed_lane", "SourcePlan.packed_owner", "sha2Plan.source_plan", "shakePlan.source_plan", "AppleAllocator.source_return", "AppleAllocator.source_chained_return", "AppleAllocator.generated_source_round_trip", "AppleAllocator.LayerCalls.of_scatter", "AppleAllocator.wots_scatter_readback", "AppleAllocator.ScatteredWots.of_linked_order", "AppleAllocator.packed_wots_batch", "AppleAllocator.selectedPrefix_endpoint", "AppleAllocator.LayerCalls.of_recovery", "AppleAllocator.LayerCalls.of_wide", "AppleAllocator.WideSign.scatter", "AppleAllocator.WideXmss.recovery", "AppleAllocator.observed_fors_root", "AppleAllocator.observed_xmss_root", "AppleAllocator.recoveryPrefix_eq",
            "CachePoolHeap.Replay.instruction_witness")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleCompletedLayers", [
        f"{module}.AppleAllocator.{name}" for name in ("completed_layers", "observed_layer", "chained_layers", "returned_signature")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleLayerRecords", [
        f"{module}.AppleAllocator.{name}" for name in ("machineLocation_spec", "buildLayerImage_byte", "layer_fields", "digest_layer_fields")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleTreeOutput", [
        f"{module}.AppleAllocator.{name}" for name in ("dense_parent_slices", "dense_subtree_nodes", "dense_sibling_range", "dense_worker_index", "dense_worker_root", "fors_ticket_index", "dense_fors_worker_root", "fors_dispatch_root", "xmss_dispatch_root", "dense_cache_tree", "stores_preserve_byte", "treeBytes_after_stores", "TreeView.ofMemory", "generated_tree_from_memory", "TreeView.load_node", "cached_height_step", "cached_xmss_layer", "cached_next_root", "generated_cache_round_trip", "layer_record_step")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleXmssOutput", [
        f"{module}.AppleAllocator.{name}" for name in ("walkAuth_complete", "physical_xmss_row", "execution_xmss_layer")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleForsOutput", [
        f"{module}.AppleAllocator.{name}" for name in ("end_pointer_step", "walkRows_complete",
            "execution_ledger", "physical_fors_row", "captured_fors_walk", "execution_fors_rows", "execution_fors_output", "prefix_readback", "prefix_recovery_bytes", "execution_fors_recovery")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleSignatureBuffer", [
        f"{module}.AppleAllocator.{name}" for name in ("Spare.commit_contains", "Appends.contents",
            "Appends.from_empty", "Appends.readback", "Appends.returned_readback", "SignatureBuffer.returned_bytes", "SignatureBuffer.suffix_bytes")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleCellHeader", [
        f"{module}.AppleAllocator.{name}" for name in ("readBytes_le", "WordStored.decode", "header_stable", "SavedHeader.fromStores", "SavedHeader.fields",
            "SavedHeader.release", "execution_stack_cleanup")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleCellDrop", [
        f"{module}.AppleAllocator.{name}" for name in ("dropCells_complete", "granted_drop",
            "captured_drops", "CleanupLoads.flags", "execution_drops")
    ])
    facade["audit_theorems"]("Parallel.CacheAppleAllocator", [
        f"{module}.AppleAllocator.{name}" for name in ("calls_malloc", "calls_free", "reservation_malloc")
    ])
    facade["audit_theorems"]("Parallel.CacheAllocationHistory", [
        f"{module}.{name}" for name in ("AllocatorRun.disjoint", "AllocatorRun.held_before_free",
            "Holds.at_issue", "address_reuse", "GrantAtRead.held", "checked_request", "split_request_guard",
            "CellReservation.vector", "CompiledReservation.vector", "CapturedReservations.geometry")
    ])
    facade["audit_theorems"]("Parallel.CacheRC11", [
        f"ParallelCached.RC11.{name}" for name in ("Retirement.to_final", "Guard.order_of_return",
            "Guard.race_free", "Publication.happens_before", "Read.after_publication")
    ])
    facade["audit_theorems"]("Parallel.CacheRC11Model", [
        f"ParallelCached.RC11.Events.{name}" for name in ("sw_of_sequence", "hb_of_fragment", "fragment_coherent")
    ])
    facade["audit_theorems"]("Parallel.CacheArmReadback", [
        f"ParallelCached.ArmReadback.{name}" for name in ("caller_fresh", "helper_fresh", "Projection.after_guard", "Visibility.after_guard")
    ])
    facade["audit_theorems"]("Parallel.CacheArmResetLayout", [
        f"ParallelCached.ArmCoherence.{name}" for name in ("layout_next", "layoutSlices", "layout_not_reset", "layout_covers",
            "Numbering.tickets_after_reset", "TicketIndices.packed_row", "TicketIndices.packed_targets", "TicketIndices.packed_cell_exclusive",
            "TicketIndices.packed_cell_owner",
            "TicketIndices.packed_flag_source", "TicketIndices.packed_claim_source", "Numbering.ordered_resets", "owner_reset_rank", "write_origin")
    ])
    facade["audit_theorems"]("Parallel.CacheArmEpochRouting", [
        f"ParallelCached.ArmCoherence.{name}" for name in ("EpochSlices.not_future", "EpochSlices.route",
            "EpochSlices.terminal_slot", "NextJob.distinct_publication", "EpochSlices.route_from_graph")
    ])
    facade["audit_theorems"]("Parallel.CacheArmSlot", [
        f"ParallelCached.ArmCoherence.{name}" for name in ("SlotRead.after_write", "SlotRead.before_clear",
            "SlotRead.parked_publication", "SlotRead.polled_publication", "SlotRead.fresh_after_clear",
            "Reuse.before_overwrite", "Numbering.copied_field")
    ])
    facade["audit_theorems"]("Parallel.CacheArmCompletionWord", [
        f"ParallelCached.ArmCoherence.Numbering.{name}" for name in ("local_position", "completion_trace", "guard_readback", "guard_release_sequences")
    ])
    facade["audit_theorems"]("Parallel.CacheArmCoherence", [
        f"ParallelCached.ArmCoherence.{name}" for name in ("number", "Numbering.rules", "Numbering.lse_source",
            "Numbering.first", "Numbering.busy", "Numbering.slice_source", "Numbering.ticketHistory", "Numbering.ticket_indices", "TicketIndices.cell_exclusive", "Numbering.retirement")
    ])
    facade["audit_theorems"]("Parallel.CacheArmSingleHelper", [
        f"ParallelCached.ArmWorkerPath.{name}" for name in ("single_history", "JoinedSlice.no_marks", "JoinedSlice.epoch_memory")
    ])
    facade["audit_theorems"]("Parallel.CacheArmSampleTrace", [
        f"{module}.CachePoolHeap.Replay.MachineFill.{name}" for name in ("SampleTrace.samples", "Issued.CellEvents.captured", "Issued.Classified.release_of_flag")
    ])
    facade["audit_theorems"]("Parallel.CacheArmIssuedClock", [
        f"{module}.CachePoolHeap.Replay.MachineFill.Issued.{name}" for name in ("Classified.program", "Classified.opened", "Classified.captured", "Classified.store", "Classified.fetch_store", "Classified.storeAt", "Classified.issued_store", "CapturedValues.sampleValues")
    ])
    facade["audit_theorems"]("Parallel.CacheArmCellStores", [
        f"{module}.CachePoolHeap.Replay.MachineFill.{name}" for name in ("ProgramClock.new_store", "ProgramClock.store_value", "ReadSamples.physical")
    ])
    facade["audit_theorems"]("Parallel.CacheArmSingleReadback", [
        f"{module}.CachePoolHeap.Replay.MachineFill.Execution.singleHelper"
    ])
    facade["audit_theorems"]("Parallel.CacheArmCallbackEntry", ["ParallelCached.CopyProgram.fetchCallback.word"])
    facade["audit_theorems"]("Parallel.CacheArmCallbackWords", [
        f"ParallelCached.CopyProgram.{name}" for name in ("CallbackWords.checked", "CallbackWords.store_word", "Emits.lane")
    ])
    facade["audit_theorems"]("Parallel.CacheArmCopyStores", [
        "ParallelCached.CopyProgram.armSites_sound", "ParallelCached.CopyProgram.accepted_lane_site"
    ])
    facade["audit_theorems"]("Parallel.CacheArmJoinedBytes", [
        f"ParallelCached.ArmWorkerPath.{name}" for name in ("JoinedSlice.byte_guard", "JoinedSlice.field_reuse", "joined_read_source", "read_callback_lane")
    ])
    facade["audit_theorems"]("Parallel.CacheArmWorkerRouting", [
        f"ParallelCached.ArmWorkerPath.{name}" for name in ("WorkerSlot.project_update", "WorkerSlot.nextJob", "route_workers")
    ])
    facade["audit_theorems"]("Parallel.CacheArmWorkerPath", [
        f"ParallelCached.ArmWorkerPath.{name}" for name in ("worker_evidence", "park_source", "parked_pending", "clear_between", "assignment_order", "update_assignment",
            "Assignment.unique", "Assignment.next_retirement", "Assignment.unwound")
    ])
    facade["audit_theorems"]("Parallel.CacheArmDispatchSites", [
        f"ParallelCached.ArmBusy.StackRun.{name}" for name in ("site_count", "unique_site", "publication_owner", "observed_publication")
    ])
    facade["audit_theorems"]("Parallel.CacheArmSlotPublication", [
        f"ParallelCached.ArmCoherence.SwapRun.{name}" for name in ("registers", "swap_address", "done", "helper_index", "observed_event")
    ])
    facade["audit_theorems"]("Parallel.CacheArmDispatchStack", [
        f"ParallelCached.ArmBusy.{name}" for name in ("StackRun.covered", "stack_ownership")
    ])
    facade["audit_theorems"]("Parallel.CacheArmDispatchWalk", [
        f"ParallelCached.ArmBusy.{name}" for name in ("FrameWalk.decode", "FrameWalk.positions", "Writes.frame_ownership")
    ])
    facade["audit_theorems"]("Parallel.CacheArmBusy", [
        f"ParallelCached.ArmBusy.Writes.{name}"
        for name in ("flagTrace", "ownership", "previous_unlock", "reset_order")
    ])
    facade["audit_theorems"]("Parallel.CacheArmGuardWindow", [
        f"ParallelCached.ArmReadback.{name}" for name in ("CounterOrderFacts.of_internal", "guard_before_reset", "guard_final_source")
    ])
    facade["audit_theorems"]("Parallel.CachePowerReadback", [
        f"ParallelCached.PowerReadback.{name}" for name in ("Handoff.path", "handoff_of_history", "Projection.after_guard")
    ])
    facade["audit_theorems"]("Parallel.CacheTSOReadback", [
        f"ParallelCached.TSOReadback.{name}" for name in ("edge_ghb", "visibility", "projection")
    ])
    facade["audit_theorems"]("Parallel.CacheArmEpoch", [f"{module}.epoch_final_helper", f"{module}.epoch_arm_guard", f"{module}.epoch_arm_guard_routed", f"{module}.epoch_arm_guard_lse", f"{module}.epoch_memory_of_arm_load", f"{module}.epoch_power_guard"])
    facade["audit_theorems"]("Parallel.CacheEpochMemory", [f"{module}.EpochMemory.guard"])
    facade["audit_theorems"]("Parallel.CacheFlagReadback", [
        f"{module}.{name}" for name in ("ArrayGeometry.flagAddress_injective", "AcquireFlags.sample", "AcquireFlags.reads_release", "AcquireFlags.writer")
    ])
    facade["audit_theorems"]("Parallel.CacheCopyBytes", [
        f"{module}.CachePoolHeap.Replay.MachineFill.{name}" for name in (
            "ByteClock.machine", "ByteClock.agrees", "ByteClock.after_join", "ByteClock.visible", "ByteClock.byte_persists", "PayloadReads.joined_byte",
            "MemoryReadback.flags", "MemoryReadback.payload", "OperandTick.project", "ProgramClock.bytes",
            "Exit.count", "Exit.retired", "Exit.source_return", "Recorded.returned",
        )
    ])
    facade["audit_theorems"]("Parallel.CacheMachineFill", [
        f"{module}.CachePoolHeap.Replay.MachineFill.{name}" for name in (
            "Step.coherent", "Step.projects", "Moves.owned", "Moves.slot_history", "Moves.sourceFill",
            "Moves.physical_return", "Readback.returned",
        )
    ])
    facade["audit_theorems"]("Parallel.CacheGuardReadback", [
        f"{module}.{name}" for name in ("ReturnLog.retired", "GuardFrames.retired", "GuardFrames.sourceFill",
            "GuardFrames.physical_return", "directSourceFill", "direct_physical_return")
    ])
    facade["audit_theorems"]("Parallel.CacheByteVisibility", [
        f"{module}.{name}" for name in ("ByteStore.copy_value", "ArrayGeometry.flag_ne_payload",
            "HeapByte.data_at", "SourceFill.terminal_slots_iff", "SourceFill.byte_sources", "SourceFill.returned_from_memory")
    ])
    facade["audit_theorems"]("Parallel.CacheFillProgress", [
        f"{module}.CachePoolHeap.Replay.OwnedMoves.{name}" for name in ("fair_callbacks", "progress_iff_return", "retire")
    ])
    facade["audit_theorems"]("Parallel.CacheOwnedRuntime", [
        f"{module}.SourceFill.joined", f"{module}.SourceReadback.returned",
        f"{module}.CacheRuntime.ofSourceFill", "CacheopsRust.Public.source_fill_signatures",
    ])
    facade["audit_theorems"]("Parallel.CacheFillFlags", [
        f"{module}.CachePoolHeap.Replay.{name}" for name in (
            "FillMoves.flag_order", "FillMoves.copy_before_release", "FillMoves.flag_observation",
        )
    ])
    facade["audit_theorems"]("Parallel.CacheFillOwner", [
        f"{module}.CachePoolHeap.Replay.{name}" for name in (
            "OwnedHistory.publication", "OwnedMoves.erase", "OwnedMoves.slot_history", "OwnedMoves.physical_return",
        )
    ])
    facade["audit_theorems"]("Parallel.CacheFillMicrosteps", [
        f"{module}.CachePoolHeap.Replay.{name}" for name in (
            "FillStep.projects", "FillMoves.project", "FillMoves.release_writer",
            "FillMoves.copy_history", "FillMoves.payload_read", "FillMoves.observation",
            "FillMoves.absolute_payload_read", "FillMoves.physical_return", "FillMoves.read_heap",
            "FillMoves.returned", "FillMoves.joined_readback", "retry_forever",
        )
    ])
    facade["audit_theorems"]("Parallel.CachePoolJoin", [
        f"{module}.CachePoolHeap.returned_join", f"{module}.CacheRuntime.ofReturned",
        f"{module}.CachePoolHeap.ObservedExecution.returned", f"{module}.CacheRuntime.ofObserved",
        f"{module}.CachePoolHeap.fair_returned", f"{module}.CachePoolHeap.fair_claimed_returned",
        f"{module}.CachePoolHeap.observed_zero_returned",
        f"{module}.CachePoolHeap.callback_guard_return",
        f"{module}.CachePoolHeap.Replay.fair_return",
        f"{module}.CachePoolHeap.terminal_publication",
        f"{module}.CachePoolHeap.clock_writer",
        f"{module}.CachePoolHeap.callback_publication",
        f"{module}.CachePoolHeap.ObservedExecution.of_guard_exit",
        f"{module}.CachePoolHeap.fair_observed_claimed_returned",
        f"{module}.CachePoolHeap.prefix_counter_fits"
    ])
    facade["audit_theorems"]("Parallel.WorkerJoinedPool", ["ParallelWorkerPool.Returned.of_observed_guard"])
    facade["audit_theorems"]("Cachepath.KeygenSession", ["CacheopsRust.Public.keygen_then_sign_many_with"])
    facade["audit_theorems"]("Cachepath.KeygenVerify", [
        "CacheopsRust.Public.keygen_sign_verify_with",
        "CacheopsRust.Public.scalar_keygen_sign_verify_using"
    ])
    facade["audit_theorems"]("Cachepath.RawProgram", [
        "CacheopsRust.Public.scalar_sign_internal_spec", "CacheopsRust.Public.scalar_sign_internal_mut_spec"
    ])
    facade["audit_theorems"]("Parallel.CachePublicRuntime", [
        f"CacheopsRust.Public.{name}" for name in ("parallel_digest_correct", "parallel_observed_digest_correct", "parallel_cache_session",
            "parallel_sign_cached", "parallel_sign_deterministic_cached", "parallel_sign_internal",
            "parallel_sign_internal_mut")
    ])
    facade["audit_theorems"]("Parallel.CacheParallelSession", [
        f"CacheopsRust.NativeSession.{host}_parallelSigningSessions"
        for host in ("apple", "linuxArm", "linuxX86", "portable")
    ] + ["CacheopsRust.NativeSession.portable_parallelSigningSessionsWith"])
    facade["audit_theorems"]("Parallel.CacheParallelNativeVerify", [
        f"CacheopsRust.NativeSession.{host}_parallelSigningNativeRoundTrip"
        for host in ("apple", "linuxArm", "linuxX86", "x86")
    ] + ["CacheopsRust.NativeSession." + name for name in
         ("x86_detected_digest_correct", "x86_detected_parallelSigningNativeRoundTrip")])
    facade["audit_theorems"]("Parallel.CacheLayerWots", ["slhdsa.ParallelCachedRead.copy_reserved", "slhdsa.ParallelCachedRead.layer_wots_fips"])
    facade["audit_theorems"]("Parallel.CacheHypertreeRead", ["slhdsa.ParallelCachedRead.recover_layer_fips"])
    facade["audit_theorems"]("Parallel.CacheSha2Inputs", [
        f"{module}.sha2Plan.{name}" for name in ("digest_root", "digest_signature", "cachedGuard_continues")
    ])
    facade["audit_theorems"]("Parallel.CacheSha2Schedule", [f"{module}.sha2Plan.published_root"])
    facade["audit_theorems"]("Parallel.CacheSha2Queue", [f"{module}.sha2Plan.sorted_ownership"])
    facade["audit_theorems"]("Parallel.CacheForsSmall", [f"{module}.small_secret_write", f"{module}.small_node_write", f"{module}.small_trace_fips"])
    facade["audit_theorems"]("Parallel.CacheForsNode", [f"{module}.fors_node_write"])
    facade["audit_theorems"]("Parallel.CachePhysicalReads", ["slhdsa.ParallelCachedRead.physical_root"])
    facade["audit_theorems"]("Parallel.CacheXmssPlanner", [f"{module}.plan.planned_writes"])
    facade["audit_theorems"]("Parallel.CacheXmssTicket", [f"{module}.xmss_ticket_fips"])
    facade["audit_theorems"]("Parallel.CacheLayerTable", [f"{module}.layer_table"])
    facade["audit_theorems"]("Parallel.CacheForestRoot", ["slhdsa.ParallelCachedRead.forest_root_fips"])
    facade["audit_theorems"]("Parallel.CacheForestPrefix", ["slhdsa.ParallelCachedRead.forest_prefix_fips"])
    facade["audit_theorems"]("Parallel.CacheJoinedReads", [
        "slhdsa.ParallelCachedRead.joined_fors", "slhdsa.ParallelCachedRead.joined_auth",
    ])
    facade["audit_theorems"]("Parallel.CacheAuthRead", ["slhdsa.ParallelCachedAuthRead.copy_auth"])
    facade["audit_theorems"]("Parallel.CacheForsRead", ["slhdsa.ParallelCachedRead.copy_fors"])
    facade["audit_theorems"]("Parallel.CacheWorkerGuard", [
        f"{module}.cachedGuard_declines", *(f"{module}.{f}_fallback" for f in families),
    ])
    facade["audit_theorems"]("Parallel.CacheDispatch", [f"{module}.{f}_dispatch" for f in families])
    facade["audit_theorems"]("Parallel.CacheAssembly", ["ParallelCached.complete_signature"])


if __name__ == "__main__":
    audit()
    check_owned_extension()
    public = runpy.run_path(str(Path(__file__).with_name("check-cache-public.py")))
    keygen = runpy.run_path(str(Path(__file__).with_name("check-cache-keygen.py")))
    fill = runpy.run_path(str(Path(__file__).with_name("check-cache-fill-workers.py")))
    targets = (*facade["TARGETS"], *extra_x86_hosts, *portable_hosts)
    with tempfile.TemporaryDirectory() as tmp:
        crate = endtoend["copy_rust_crate"](Path(tmp))
        fill["lift_workers"](crate)
        for target in targets:
            directory = Path(tmp) / target
            check(target, directory)
            check_worker_guards(target, directory / "guards")
            fill["check"](crate, target, directory / "fill")
            if packed_target(target):
                check_group_wrappers(target, directory / "groups")
            public["check"](target, directory / "public", features="parallel,platform-sha2")
            keygen["replay"](target, directory, features="parallel,platform-sha2")
    facade["audit_theorems"]("Parallel.CacheJoinedCaller", [
        f"{module}.published_extension", f"{module}.published_fips", *(f"{module}.{f}_joined" for f in families),
    ])
    print(f"Both parallel-enabled Rust signing callers match the Lean dispatch proofs on all {len(targets)} targets.")
