#!/usr/bin/env python3
"""Extract the cached fill workers after lifting their immutable captures into arguments."""
import argparse
import json
import re
import runpy
import tempfile
from pathlib import Path

tools = runpy.run_path(str(Path(__file__).with_name("check-cache-endtoend.py")))
mir = runpy.run_path(str(Path(__file__).parent / "parallel-proof/worker_mir.py"))
arms = runpy.run_path(str(Path(__file__).parent / "parallel-proof/cached_worker_arms.py"))
facade = tools["facade"]
portable = ("i686-unknown-linux-gnu", "powerpc64-unknown-linux-gnu")
targets = (*facade["TARGETS"], *facade["X86_HOSTS"][1:], *portable)

# The Rust helper receives shared references for owned vectors and the atomic.
# Existing references pass through; addresses and machine integers are Copy.
inputs = (
    ("next", "&AtomicUsize", "&"), ("jobs", "&Vec<Job>", "&"),
    ("layers", "&Vec<(Adrs,u32)>", "&"), ("sk_seed", "&[u8;N]", ""),
    ("seed", "&Seed<N>", ""), ("pk_seed", "&[u8;N]", ""),
    ("xmss_slots", "&Vec<OnceLock<[u8;N]>>", "&"), ("fors_adrs", "Adrs", ""),
    ("fors_slots", "&Vec<OnceLock<[u8;N]>>", "&"), ("fors_stride", "usize", ""),
    ("p", "&Params", ""), ("fors_indices", "&Vec<u32>", "&"),
)


def lift_workers(crate):
    path = crate / "src/cache.rs"
    source = path.read_text()
    start = "        let next = AtomicUsize::new(0);\n        let fill = || loop {"
    end = "\n        };\n\n        crate::pool::execute(active_workers, true, &fill);"
    for family in ("sha2", "shake"):
        region = source.index(start, source.index("fn sign_parallel<const N:", source.index(f"mod {family}_ops")))
        body_start = region + len(start)
        stop = source.index(end, body_start)
        body = source[body_start:stop]
        if "let fill =" in body:
            raise ValueError(f"ambiguous {family} worker boundary")
        args = [(name, ty, ref) for name, ty, ref in inputs if re.search(r"\b" + name + r"\b", body)]
        params = ", ".join(f"{n}: {ty}" for n, ty, _ in args)
        call = ", ".join(ref + n for n, _, ref in args)
        lifted = body.replace("&fors_indices,", "fors_indices,")
        source = (source[:region] + "        let next = AtomicUsize::new(0);\n"
                  f"        fn fill_worker<const N:usize>({params}) {{ loop {{" + lifted
                  + "\n        }}\n        let fill = || fill_worker(" + call + ");"
                  + end.split(";", 1)[1] + source[stop+len(end):])
    path.write_text(source)


def bind_externals(externals, bindings):
    definitions = []
    for name, implementation in bindings.items():
        signature = re.search(r"^axiom " + re.escape(name) + r"\s(.*?)(?=\n\n)", externals, re.M | re.S)[1]
        definitions.append(f"abbrev {name} {signature} := {implementation}")
    return definitions


def signature_evidence(signature, computed, arguments):
    """Keep one assembly proof for an observed return or a recorded machine execution."""
    header, body = signature.split(" := by\n  intro cells", 1)
    prefix, rest = header.split("(returned : ", 1)
    returned, suffix = rest.split(")\n    (reads : ", 1)
    record = ("CachePoolHeap.Replay.MachineFill.Recorded (" + computed + ") "
              "pool (requestedWorkers reported sorted.length) xmss.val total.val h")
    general = (prefix.replace("theorem returned_signature", "theorem execution_signature")
               + "(evidence : " + returned + " ∨ Nonempty (" + record + "))\n    (reads : " + suffix)
    normal = (header + " := by\n  exact execution_signature " + arguments +
              " captured h (.inl returned) reads")
    return general + " := by\n  intro cells" + body + "\n\n" + normal


def readback_signatures(header, source_name, arguments, computed, policy=""):
    """Specialize the extracted signature to each checked physical readback semantics."""
    before, run = header.split("    (h : CachePoolHeap N) (returned : ", 1)
    callback, after = run.split("      (callback ", 1)[1].split(" CachePoolHeap.start h)", 1)
    conclusion = after.split("    let P :=", 1)[1]
    results = []
    for proof_name, readback in (("physical_signature", "SourceReadback"),
                                 ("machine_signature", "CachePoolHeap.Replay.MachineFill.Readback")):
        results.append(before.replace("theorem " + source_name, "theorem " + proof_name)
                       + "    (h : CachePoolHeap N) (raw : " + readback + " (callback " + callback
                       + " pool (requestedWorkers reported sorted.length) xmss.val total.val h) :\n"
                       + "    let cells := h.cells\n    let P :=" + conclusion
                       + " := by\n  exact " + source_name + " " + arguments + " captured h raw.returned none")
    results.append(before.replace("theorem " + source_name, "theorem recorded_signature")
                   + "    (h : CachePoolHeap N) (record : CachePoolHeap.Replay.MachineFill.Recorded ("
                   + computed + ") pool (requestedWorkers reported sorted.length) xmss.val total.val h) :\n"
                   + "    let cells := h.cells\n    let P :=" + conclusion
                   + " := by\n  exact execution_signature " + policy + " " + arguments
                   + " captured h (.inr ⟨record⟩) none")
    results.append(before.replace("theorem " + source_name, "theorem observed_signature")
                   + "    (record : CachePoolHeap.Replay.MachineFill.Execution ("
                   + computed + ") pool (requestedWorkers reported sorted.length) xmss.val total.val) :\n"
                   + "    let cells := record.heap.cells\n    let P :=" + conclusion
                   + " := by\n  exact recorded_signature " + arguments
                   + " captured record.heap ⟨record,rfl⟩")
    results.append(public_observed_signature(results[-1], arguments, sha2=source_name == "returned_signature"))
    return "\n\n".join(results)


def public_observed_signature(observed, arguments, *, sha2):
    """Apply the public cache lookup to the same prepared operands as the assembly proof."""
    header, conclusion = observed.split("    let cells :=", 1)
    start, preparation = header.split("    (md : Slice U8)", 1)
    levels = "    (levels :" + preparation.split("    (levels :", 1)[1].split("    (topOk :", 1)[0]
    dispatch = "    (reported :" + preparation.split("    (reported :", 1)[1]
    sorting, observation = dispatch.split(" (perm : sorted.Perm weighted.val)", 1)
    _, observation = observation.split("    (record :", 1)
    dispatch = (sorting + "\n    (ordered : ParallelCached.SortDriver.Execution (fun a b => decide (b.1.val<a.1.val)) weighted.val sorted)\n"
                + "    (record :" + observation)
    public = (Path(__file__).parent / "cache-proof/FillPublicCall.lean.in").read_text()
    public = public.replace("@FAMILY@", ".Sha2" if sha2 else ".Shake")
    public = public.replace("@SEED@", ".sha2 seed" if sha2 else ".shake seed")
    seed = "(seed : CacheopsRust.hash.Seed N)" if sha2 else "(seed : Array U8 N)"
    bounds = "    let xmssRoom" if sha2 else "    let forsRoom"
    code = bounds + conclusion.split(bounds, 1)[1].split("      ⦃ out =>", 1)[0]
    code = code.replace(" top hit layers", " c.top_tree.deref hit layers")
    args = arguments.replace("digestSize", "ready.digestSize").replace(" hs ", " ready.seed ")
    args = args.replace("leafBound", "ready.leafBound").replace(" top ", " c.top_tree.deref ")
    args = args.replace("topOk hitOk", "ready.topTree ready.hitTree")
    return (start.replace("theorem observed_signature", "theorem public_observed_signature")
            + f"    (md : Slice U8) (sk : Array U8 N) {seed} (addr : CacheopsRust.address.Adrs)\n"
            + "    (tree : U64) (leaf : U32) (r : Array U8 N) (hit : Option (Nodes N)) (active : Usize)\n"
            + public + levels + dispatch + "    let cells := record.heap.cells\n" + code
            + "      ⦃ out => some (bytes out.val)=Spec.slhSign (CacheopsRust.Public.familyParams p c.family)\n"
            + "        (bytes msg.val) (bytes ctx.val) (bytes key.val) (bytes rnd.val) ⦄ := by\n"
            + "  obtain ⟨ready,answer⟩ := MessageFields.for_cache_entry _ p pn c msg ctx key rnd size room goodKey valid hit entered\n"
            + "  have perm := ordered.perm\n"
            + "  let captured := captureSorted sourceJob weighted sorted perm xmss total (N:=N)\n"
            + "  have assembly := observed_signature " + args + " captured record\n"
            + "  apply WP.spec_mono assembly\n  intro out result\n"
            + "  exact answer _ (family.symm ▸ result.2)")


def shake_publications(funs, types, externals, fetch, templates, target, feature_source):
    stem = "cache.shake_ops.sign_parallel"
    packed = re.search(r"^axiom cache.shake_ops.simd.fors_group_level\b[^/]*?Array\s+\(Array\s+Std\.U8 N\) (\d+#usize)",
                       externals, re.M | re.S)
    code = []
    bindings = {
        "cache.shake_ops.xmss_node": "@CacheopsRust.cache.shake_ops.xmss_node N",
        "cache.shake_ops.fors_sk_gen": "fun sk seed a i => slhdsa.shake.fors.fors_sk_gen sk seed (toSlhAdrs a) i",
        "cache.shake_ops.fors_node_portable": "fun sk i h seed a => slhdsa.shake.fors.fors_node sk i h seed (toSlhAdrs a)",
    }
    if packed:
        if target.startswith("x86_64"):
            machine, feature, correct = "slhdsa.Kxdispatch.machineWith cpu.feature", "cpu.feature", "slhdsa.Kxdispatch.machineWith_correct cpu.feature"
        elif target == "aarch64-apple-darwin":
            machine, feature, correct = "slhdsa.AppleHybrid.machine cpu.feature", "true", "fun _ => slhdsa.AppleHybrid.permutation_correct cpu.feature"
        elif target == "aarch64-unknown-linux-gnu":
            machine, feature, correct = "slhdsa.Kldisp.machine", "true", "fun _ => slhdsa.Kldisp.permutation_correct"
        else:
            raise ValueError(f"unrecognized packed SHAKE target {target}")
        hardware = (templates / "FillShakeMachine.lean.in").read_text()
        if "cpu.feature" in machine:
            hardware = "class Cpu where\n  feature : Bool\nvariable [cpu : Cpu]\n" + hardware
        if target.startswith("x86_64"):
            detector = "def sha256.x86.avx512_available : Result Bool := ok cpu.feature"
        else:
            detector = ""
        hardware = hardware.replace("@DETECTOR@", detector).replace("@FEATURE_SOURCE@", feature_source)
        code.append(hardware.replace("@WIDTH@", packed[1]).replace("@MACHINE@", machine)
                    .replace("@FEATURE@", feature).replace("@CORRECT@", correct))
        bindings.update({"cache.shake_ops.simd.available": "kernel.available N",
                         "cache.shake_ops.simd.fors_group_level": "@cache.parallelSign.shakePlan.groupLevel _ N",
                         "cache.shake_ops.simd.fors_group_secrets": "@cache.parallelSign.shakePlan.groupSecrets _ N"})
    code.extend(bind_externals(externals, bindings))
    code.append(re.search(r"inductive " + re.escape(stem) + r"\.Job where.*?(?=\n/--)", types, re.S)[0])
    code.extend(re.findall(r"^def " + re.escape(stem) + r"\.fill_worker(?:_loop\d+)*(?:\.body)?\s.*?(?=\n/--)",
                           funs, re.M | re.S))
    code.extend(fill_effects(funs, stem, fetch, templates, physical=True))
    code.append(f"namespace {stem}.Effects")
    if packed:
        for kind, auth, loop, primitive, values, message in (
            ("level_column", True, "0", "fors_group_level", "group_level_values", "unique FORS slot"),
            ("secret_column", False, "2", "fors_group_secrets", "group_secrets_values", "unique FORS sk slot"),
            ("small_auth_column", True, "3_loop0", "fors_group_level", "group_level_values", "unique FORS small slot"),
        ):
            proof = (templates / "FillShakeColumns.lean.in").read_text()
            fields = {"KIND": kind, "WIDTH": packed[1], "LOOP": "fill_worker_loop0_loop" + loop, "PRIMITIVE": primitive,
                      "VALUES": values, "MESSAGE": message, "HEIGHT": "(height : U32) (below : height.val<p.a.val)" if auth else "",
                      "COL": "+1+height.val" if auth else "", "ARG": "height" if auth else "",
                      "HEIGHTPROOF": "height below" if auth else ""}
            for key, value in fields.items():
                proof = proof.replace("@" + key + "@", value)
            code.append(proof)
        code.append((templates / "FillShakeGroup.lean.in").read_text().replace("@WIDTH@", packed[1]))
    scalar = (templates / "FillShakeScalar.lean.in").read_text()
    scalar = scalar.replace("@SCALAR@", "(scalar : kernel.available N = ok false)" if packed else "")
    scalar = scalar.replace("@DECISION@", "cache.shake_ops.simd.available,scalar," if packed else "")
    small = "fill_worker_loop0_loop" + ("4" if packed else "1")
    scalar = scalar.replace("@SMALL@", small).replace("@INNER@", small + "_loop0")
    code.append(scalar.replace("@LEVEL@", "fill_worker_loop0_loop" + ("1" if packed else "0")))
    for mode in (("scalar", "packed") if packed else ("scalar",)):
        simd = mode == "packed"
        feature = "(permutes : slhdsa.ShakeBatch.PermutationCorrect) (enabled : kernel.available N = ok true)" if simd else (
            "(scalar : kernel.available N = ok false)" if packed else "")
        fields = {"MODE": mode, "CALC": "packedLevel" if simd else "scalarLevelWrites",
                  "BOUNDS": f"(positive : 0<active.val) (width : active.val≤({packed[1]}).val)" if simd else "",
                  "FEATURE": feature, "DISPATCH": "permutes enabled" if simd else ("scalar" if packed else ""),
                  "WIDTHARGS": "positive width" if simd else "", "PERMUTES": "permutes" if simd else ""}
        proof = (templates / "FillShakeLevelTicket.lean.in").read_text()
        for key, value in fields.items():
            proof = proof.replace("@" + key + "@", value)
        code.append(proof)
    small_ticket = (templates / "FillShakeSmallScalar.lean.in").read_text()
    code.append(small_ticket.replace("@SCALAR@", "(scalar : kernel.available N = ok false)" if packed else "")
                .replace("@FEATUREARG@", "scalar" if packed else ""))
    if packed:
        code.append((templates / "FillShakeSmallPacked.lean.in").read_text().replace("@WIDTH@", packed[1]))
    queue = (templates / "FillShakeQueue.lean.in").read_text()
    dispatch = "(mode : Bool) (decision : kernel.available N = ok mode) (permutes : mode=true → slhdsa.ShakeBatch.PermutationCorrect)"
    queue = queue.replace("@MACHINE@", "" if packed else "[slhdsa.ShakeBatch.Machine]")
    queue = queue.replace("@MODE@", "mode" if packed else "false").replace("@DISPATCH@", dispatch if packed else "")
    for kind, field in (("level", "height"), ("small", "stop")):
        def claim(mode):
            bounds = "pos (by exact within) " if mode == "packed" else ""
            choice = "(permutes rfl) decision" if mode == "packed" else ("decision" if packed else "")
            return (f"obtain ⟨other,ticket,step⟩ := {mode}_{kind}_ticket p pn sk seed a md digits count decode "
                    f"first lanes {bounds}size {field} below {choice} stride strideEq cells xmss base target h jobs layers room actual"
                    "\n        have eq : other=ws := by\n          simp only [shakePlan.ticket,ite_true,ite_false,Bool.false_eq_true] at computed\n          rw [show _ = ok other from ticket] at computed\n          simpa using computed"
                    "\n        exact eq ▸ step")
        proof = ("cases mode with\n      | false =>\n        " + claim("scalar") +
                 "\n      | true =>\n        " + claim("packed")) if packed else claim("scalar").replace("\n        ", "\n      ")
        queue = queue.replace("@" + kind.upper() + "@", proof)
    code.append(queue)
    signature = (templates / "FillShakeSignature.lean.in").read_text()
    fields = {"MACHINE": "" if packed else "[slhdsa.ShakeBatch.Machine]", "MODE": "mode" if packed else "false",
              "DISPATCH": dispatch if packed else "", "DISPATCHARGS": "mode decision permutes" if packed else "",
              "WIDTHPOS": f"cases mode with | false => exact (by decide : 0<1) | true => exact (by decide : 0<({packed[1]}).val)" if packed else "exact (by decide : 0<1)",
              "PERMPROOF": "permutes" if packed else "(by simp)"}
    for key, value in fields.items():
        signature = signature.replace("@" + key + "@", value)
    arguments = ("p pn md digestSize sk seed addr tree leaf leafBound r top hit active levels topOk hitOk "
                "reported many pool layers built digits stride xmss total cap inputs weighted planned sorted perm")
    def shake_traces(mode):
        return f"sha2Plan.traces (shakePlan.ticket {mode} p digits.deref (active.val*p.hp.val) layers sk seed addr) sorted"
    code.append(signature_evidence(signature, shake_traces(fields["MODE"]), fields["DISPATCHARGS"] + " " + arguments))
    native = (templates / "FillShakeSignature.lean.in").read_text().split(" := by\n  intro cells", 1)[0]
    native = native.replace("theorem returned_signature", "theorem target_signature")
    if not packed:
        code.append("local instance : slhdsa.ShakeBatch.Machine := ⟨1#usize, fun _ => fail .panic⟩")
    native = native.replace("@MACHINE@", "").replace("@DISPATCH@", "").replace("@MODE@", "nativeMode" if packed else "false")
    policy = "nativeMode (native_decision _ pn) native_permutation" if packed else ""
    code.append(native + " := by\n  exact returned_signature " + policy +
                " p pn md digestSize sk seed addr tree leaf leafBound r top hit active levels topOk hitOk "
                "reported many pool layers built digits stride xmss total cap inputs weighted planned sorted perm captured h returned reads")

    code.append(readback_signatures(native, "target_signature", arguments,
                                    shake_traces("nativeMode" if packed else "false"), policy))
    code.append(f"end {stem}.Effects")
    names = [f"WorkerSource.{stem}.Effects.{name}" for name in (
        "complete_extraction", "opaque_counter_insufficient", "opaque_return_readback", "xmss_heap_fips", "scalar_level_lane_fips", "scalar_level_claim_fips",
        "scalar_small_lane_fips", "scalar_small_claim_fips", "pending_trees", "pending_columns",
        "scalar_level_ticket", "scalar_small_ticket", "queue_claims", "returned_signature", "target_signature", "physical_signature", "machine_signature", "recorded_signature", "observed_signature", "public_observed_signature",
    )]
    if packed:
        names.extend(f"WorkerSource.{stem}.Effects.{name}" for name in ("packed_level_ticket", "packed_small_ticket"))
        names.extend(f"WorkerSource.{stem}.Effects.{kind}_fips" for kind in
                     ("level_column", "secret_column", "small_auth_column", "packed_level_claim", "packed_small_claim"))
    return code, names


def check_worker_publications(scratch, funs, externals, stem, step_signature, result, suffix, fetch, target, feature_source):
    """Check both concrete workers using the same shared heap and verified hash functions."""
    templates = Path(__file__).parent / "cache-proof"
    code = [(templates / "FillSha2Bindings.lean.in").read_text()]
    bindings = {
        "std.sync.once_lock.OnceLock.set": "@pub.set T",
        "fors.fors_node": "fun sk i h seed a => slhdsa.fors.fors_node sk i h (toSlhSeed seed) (toSlhAdrs a)",
        "fors.fors_sk_gen": "fun sk seed a i => slhdsa.fors.fors_sk_gen sk (toSlhSeed seed) (toSlhAdrs a) i",
        "xmss.xmss_node": "fun sk i h seed a => slhdsa.xmss.xmss_node sk i h (toSlhSeed seed) (toSlhAdrs a)",
    }
    code.extend(bind_externals(externals, bindings))
    types = (scratch / "Types.lean").read_text()
    ordering = re.search(r"inductive core\.sync\.atomic\.Ordering where.*?(?=\n/--)", types, re.S)[0]
    align = re.search(r"private\.(Align\d+)", step_signature)[1]
    code.extend([ordering, "class Claims where\n  Counter : Type\n  fetch : Counter → Usize → core.sync.atomic.Ordering → Result Usize",
                 "variable [claims : Claims]", f"abbrev core.sync.atomic.private.{align} (_ : Type) := Unit",
                 "abbrev core.sync.atomic.Atomic (_ _ : Type) := claims.Counter", f"abbrev {fetch} := claims.fetch"])
    job = re.search(r"inductive " + re.escape(stem) + r"\.Job where.*?(?=\n/--)",
                    types, re.S)[0]
    code.append(job)
    for name in ("fill_worker_loop0_loop0.body", "fill_worker_loop0_loop0", "fill_worker_loop0.body",
                 "fill_worker_loop0", "fill_worker"):
        code.append(re.search(r"\bdef " + re.escape(f"{stem}.{name}") + r"\s.*?(?=\n/--)", funs, re.S)[0])
    signature, count = re.subn(r"\(next : .*?\)\) \(jobs :", "(id : Std.Usize) (jobs :",
                               step_signature, count=1, flags=re.S)
    if count != 1:
        raise ValueError("missing SHA-2 worker atomic argument")
    code.append(f"def {stem}.afterClaim {signature} :\n  Result {result.strip()} := do\n"
                + "  let s := alloc.vec.Vec.deref jobs" + suffix)
    heap = (templates / "FillSha2Heap.lean.in").read_text()
    header = "theorem returned_signature" + heap.split("theorem returned_signature", 1)[1].split(" := by\n  intro cells", 1)[0]
    arguments = ("p pn md digestSize sk seed hs addr tree leaf leafBound r top hit active levels topOk hitOk "
                 "reported many pool layers built digits stride xmss total cap inputs weighted planned sorted perm")
    computed = "sha2Plan.traces (sha2Plan.ticket p layers sk seed addr stride xmss.val) sorted"
    prefix, signature = heap.split("theorem returned_signature", 1)
    heap = prefix + signature_evidence("theorem returned_signature" + signature, computed, arguments)
    byte_signature = readback_signatures(header, "returned_signature", arguments, computed)
    code.extend([f"namespace {stem}", (templates / "FillSha2Writes.lean.in").read_text(),
                 f"end {stem}", (templates / "FillRange.lean.in").read_text(),
                 *fill_effects(funs, stem, fetch, templates, physical=True), f"namespace {stem}.Effects",
                 heap, byte_signature, f"end {stem}.Effects"])
    shake_code, shake_names = shake_publications(funs, types, externals, fetch, templates, target, feature_source)
    code.extend([*shake_code, "end WorkerSource"])
    names = [f"WorkerSource.{stem}.{name}" for name in (
        "small_writes", "xmss_writes", "fors_node_writes", "Effects.complete_extraction", "Effects.opaque_counter_insufficient", "Effects.opaque_return_readback", "Effects.fors_heap_fips",
        "Effects.small_heap_node", "Effects.small_heap_range", "Effects.small_job_heap_fips",
        "Effects.xmss_heap_fips", "Effects.small_heap_fips", "Effects.joined_from_claim", "Effects.ClaimMatches.fair_return", "Effects.small_claim_ticket", "Effects.queue_claims", "Effects.queue_return", "Effects.returned_signature", "Effects.physical_signature", "Effects.machine_signature", "Effects.recorded_signature", "Effects.observed_signature", "Effects.public_observed_signature",
    )]
    arms["audit_proofs"](scratch / "WorkerPublications.lean", code, names + shake_names, [], facade["run"], tools["LEAN"])


def range_sequence(name, params, body, loop_params, cell, templates):
    """Factor the lane or height action out of one extracted range iteration."""
    pattern = (r"  let \(o, iter1\) ←\s+core.iter.range.IteratorRange.next core.iter.range.Step(U32|Usize) iter\n"
               r"  match o with\n  \| none => ok \(done (p|\(\))\)\n  \| some (\w+) =>\n"
               r"(.*?)    ok \(cont iter1\)\s*")
    word, finish, index, action = re.fullmatch(pattern, body, re.S).groups()
    loop = name.removesuffix(".body")
    signature = params.replace(cell, "ParallelWorkerCells.Ref H")
    params, count = re.subn(r"\(iter : core.ops.range.Range Std\.\w+\)", f"({index} : {word})", params.replace(cell, "Cell"))
    if count != 1:
        raise ValueError(f"unexpected iterator signature for {name}")
    one = f"{loop}_action"
    args = re.findall(r"\(([a-z_]+) :", params)
    loopargs = re.findall(r"\(([a-z_]+) :", loop_params)
    if args[-1] != index:
        raise ValueError(f"unexpected lane argument position for {name}")
    code = (f"def {one} {{Cell M : Type → Type}} {{Counter : Type}} [Monad M] [MonadLiftT Result M] "
            f"(ops : FillOps Cell Counter M) {params} : M Unit := do\n{action}    ok ()")
    proof = (templates / "FillRangeProof.lean.in").read_text()
    fields = {"BODY": name, "LOOP": loop, "SIGNATURE": signature, "WORD": word, "FINISH": finish,
              "LOOPARGS": " ".join(loopargs), "ACTARGS": " ".join(args[:-1]), "ACTION": one}
    for key, value in fields.items():
        proof = proof.replace("@" + key + "@", value)
    if not re.search(r"\((?:vals|secs) : Array \(Array Std\.U8 N\)", params):
        return [code, proof]
    width = re.search(r"Array \(Array Std\.U8 N\) (\d+#usize)", params)[1]
    auth = "(height :" in params or "(h :" in params
    packed = (templates / "FillPackedLane.lean.in").read_text()
    fields = {"NAME": loop, "WIDTH": width, "HEIGHT": "(height : U32)" if auth else "",
              "HEIGHTARG": "height" if auth else "", "COL": "+1+height.val" if auth else "",
              "MESSAGE": re.search(r'toStr "(unique FORS [^"]*slot)"', action)[1],
              "EXTRA": "plus,offset,off," if auth else "",
              "OFFSET": ("obtain ⟨start,slot,plus,offset,off⟩ := WorkerRanges.auth_offset base height "
                         "(by simpa [b,t] using room)") if auth else ""}
    for key, value in fields.items():
        packed = packed.replace("@" + key + "@", value)
    return [code, proof, packed]


def fill_effects(funs, stem, fetch, templates, *, physical=False):
    """Parameterize only the shared operations and loop driver, checking the complete specialization."""
    cell = "std.sync.once_lock.OnceLock"
    counter_pattern = r"core\.sync\.atomic\.Atomic Std\.Usize \(core\.sync\.atomic\.private\.Align\d+\s+Std\.Usize\)"
    counter, = set(re.findall(counter_pattern, funs))
    code = [f"namespace {stem}.Effects", (templates / "FillEffects.lean.in").read_text()
            .replace("@COUNTER@", counter).replace("@FETCH@", fetch)]
    pattern = (r"^def " + re.escape(stem) + r"\.(fill_worker(?:_loop\d+)*(?:\.body)?)\n"
               r"(.*?) :\n  Result (.*?)\n  := do\n(.*?)(?=\n/--)")
    declarations = re.findall(pattern, funs, re.M | re.S)
    names = [name for name, _, _, _ in declarations]
    if "fill_worker" not in names or "fill_worker_loop0.body" not in names:
        raise ValueError(f"missing extracted fill definitions for {stem}")
    sibling = re.compile(re.escape(stem) + r"\.(" + "|".join(map(re.escape, sorted(names, key=len, reverse=True)))
                         + r")(?![\w.])")
    ranges = []
    signatures = {name: params for name, params, _, _ in declarations}
    for name, params, result, body in declarations:
        signature = re.sub(counter_pattern, "Counter", params).replace(cell, "Cell")
        body = sibling.sub(lambda match: "program." + match[1] + " ops", body)
        body = body.replace(fetch, "ops.fetch").replace(cell + ".set", "ops.set").replace(cell, "Cell")
        body = re.sub(r"^  loop$", "  ops.runLoop", body, flags=re.M)
        code.append(f"def program.{name} {{Cell M : Type → Type}} {{Counter : Type}} [Monad M] [MonadLiftT Result M] "
                    f"(ops : FillOps Cell Counter M)\n{signature} :\n  M {result}\n  := do\n{body}")
        if name.startswith("fill_worker_loop0_loop") and name.endswith(".body"):
            ranges.extend(range_sequence(name, params, body, signatures[name.removesuffix(".body")], cell, templates))
    name, params, _, _ = next(item for item in declarations if item[0] == "fill_worker")
    args = " ".join(re.findall(r"\(([a-z_]+) :", params))
    code.append(f"theorem complete_extraction {params} : program.{name} extractedFillOps {args} = "
                f"{stem}.{name} {args} := rfl")
    runtime = re.sub(counter_pattern, "CounterRef H", params).replace(cell, "ParallelWorkerCells.Ref H")
    proofs = (templates / "FillClaim.lean.in").read_text()
    sha2 = stem == "cache.sha2_ops.sign_parallel"
    xmss = (templates / "FillScheduledXmss.lean.in").read_text()
    proofs += xmss.replace("@XMSS@", "xmss.xmss_node" if sha2 else "cache.shake_ops.xmss_node").replace(
        "@SEED@", "seed" if sha2 else "pk_seed")
    if sha2:
        proofs += (templates / "FillScheduledFors.lean.in").read_text()
    code.append(proofs.replace("@PARAMS@", runtime).replace("@WITHOUT_COUNTER@", runtime.replace("(next : CounterRef H)", ""))
                .replace("@ARGS@", args))
    if physical:
        heap_args = runtime.replace("(next : CounterRef H)", "").replace("Ref H", "Ref (CachePoolHeap N)")
        counterexample = (templates / "FillAbsentPublication.lean.in").read_text()
        code.append(counterexample.replace("@HEAP_ARGS@", heap_args).replace("@ARGS@", args)
                    .replace("@FOREST_SEED@", "(.sha2 seed)" if sha2 else "(.shake pk_seed)"))
    return [*code, *ranges, f"end {stem}.Effects"]


def check_worker_proofs(scratch, target, feature_source):
    parser = facade["common"]
    ns = "CacheopsRust"
    funs = parser["body"](scratch / "Funs.lean", ns)
    types = (scratch / "TypesExternal_Template.lean").read_text()
    externals = (scratch / "FunsExternal_Template.lean").read_text()
    code = ["import Parallel.WorkerInterleave", "open Aeneas Aeneas.Std Result ControlFlow Error",
            "set_option linter.unusedVariables false", "noncomputable section",
            (Path(__file__).parent / "cache-proof/FillRange.lean.in").read_text(), types[types.index("/--"):],
            f"namespace {ns}", parser["body"](scratch / "Types.lean", ns), f"end {ns}",
            externals[externals.index("open CacheopsRust"):], f"namespace {ns}"]
    for item in parser["declarations"](funs):
        if re.search(r"\bdef\s+cache\.\w+_ops\.sign_parallel\.(?:fill_worker\b|fill_worker_loop\w*|"
                     r"closure_4\.Insts\.CoreOpsFunctionFnTupleTuple\.call\b)", item):
            code.append(item)
    for family in ("sha2", "shake"):
        stem = f"cache.{family}_ops.sign_parallel"
        signature = re.search(r"def " + re.escape(stem) + r"\.fill_worker\n(.*?) :\n  Result Unit\n", funs, re.S)[1]
        names = re.findall(r"\(([a-z_]+) :", signature)
        expected = [name for name, _, _ in inputs
                    if name not in (("pk_seed", "fors_indices") if family == "sha2" else ("seed",))]
        if names != expected:
            raise ValueError(f"{family} worker argument order changed")
        fetch = re.search(r"axiom (core\.sync\.atomic\.AtomicUsizeAlign\d+Usize\.fetch_add)\b", externals)[1]
        step_signature = re.search(r"def " + re.escape(stem) + r"\.fill_worker_loop0.body\s+(.*?) :\n  Result", funs, re.S)[1]
        step_args = " ".join(re.findall(r"\(([a-z_]+) :", step_signature))
        step = re.search(r"def " + re.escape(stem) + r"\.fill_worker_loop0.body\s+(.*?)(?=\n/--)", funs, re.S)[1]
        result, computation = step.split(":\n  Result ", 1)[1].split("  := do\n", 1)
        # Split at the return of the atomic instruction. Lean verifies that
        # reattaching the bind yields exactly the freshly translated iteration.
        claim_source, suffix = computation.split("  let s := alloc.vec.Vec.deref jobs", 1)
        if " ".join(claim_source.split()) != f"let id ← {fetch} next 1#usize core.sync.atomic.Ordering.Relaxed":
            raise ValueError(f"{family} worker no longer starts by claiming one relaxed ticket")
        templates = Path(__file__).parent / "cache-proof"
        code.extend(fill_effects(funs, stem, fetch, templates))
        proof = (templates / "FillWorker.lean.in").read_text()
        if family == "sha2":
            proof += (templates / "FillForsNode.lean.in").read_text()
            check_worker_publications(scratch, funs, externals, stem, step_signature, result, suffix, fetch, target, feature_source)
        code.append(proof.format(stem=stem, signature=signature, step_signature=step_signature,
                                 result=result.strip(), suffix=suffix.rstrip(), fetch=fetch, step_args=step_args,
                                 captures=", ".join(names), arguments=" ".join(names),
                                 xmss="xmss.xmss_node" if family == "sha2" else "cache.shake_ops.xmss_node",
                                 seed="seed" if family == "sha2" else "pk_seed", state="()" if family == "sha2" else "p"))

    code.append(f"end {ns}")
    names = [f"{ns}.cache.{family}_ops.sign_parallel.{name}" for family in ("sha2", "shake")
             for name in ("Effects.complete_extraction", "Effects.scheduled_claim", "Effects.scheduled_exhaustion",
                          "Effects.scheduled_xmss", "Effects.xmss_two_steps", "step_claim", "exhausted",
                          "after_claim_exit", "iteration_exit", "xmss_write")]
    names.extend(f"{ns}.cache.sha2_ops.sign_parallel.{name}" for name in
                 ("fors_node_write", "Effects.scheduled_fors_node", "Effects.fors_node_two_steps"))
    names.extend(f"{ns}.{stem}.Effects.{loop}_sequence" for stem, loop in re.findall(
        r"^def (cache\.\w+_ops\.sign_parallel)\.(fill_worker_loop0_loop[\w]+)\.body\b", funs, re.M))
    packed = [match[1] for item in code if (match := re.match(r"theorem (fill_worker_loop\w+_publication)\b", item))]
    expected = 3 if "cache.shake_ops.simd.fors_group_level p" in funs else 0
    if len(packed) != expected:
        raise ValueError(f"expected {expected} packed FORS publication proofs, generated {len(packed)}")
    names.extend(f"{ns}.cache.shake_ops.sign_parallel.Effects.{name}" for name in packed)
    names.extend(f"{ns}.cache.shake_ops.sign_parallel.Effects.{name.removesuffix('_publication')}_column"
                 for name in packed)
    external = [fetch, "std.sync.once_lock.OnceLock.set", "fors.fors_node", "fors.fors_sk_gen", "xmss.xmss_node",
                "cache.shake_ops.xmss_node", "cache.shake_ops.fors_node_portable", "cache.shake_ops.fors_sk_gen",
                "cache.shake_ops.simd.available", "cache.shake_ops.simd.fors_group_level",
                "cache.shake_ops.simd.fors_group_secrets"]
    arms["audit_proofs"](scratch / "WorkerReturns.lean", code, names, external, facade["run"], tools["LEAN"])


def check_worker_operands(llbc, target):
    """Check the lifted arms against the same capture operands as the original worker."""
    data = json.loads(llbc.read_bytes())
    if data["has_errors"]:
        raise ValueError(f"Charon reported errors for {target}")
    translated = data["translated"]
    packed = target not in portable
    for family in ("sha2", "shake"):
        name = ["slhdsa", "cache", family + "_ops", "sign_parallel", "fill_worker"]
        worker, = [f for f in translated["fun_decls"] if f and
                   [p.get("Ident", [None])[0] for p in f["item_meta"]["name"]] == name]
        locals_ = worker["body"]["Structured"]["locals"]
        fields = ["next", "jobs", "layers", "sk_seed", "seed" if family == "sha2" else "pk_seed", "xmss_slots"]
        if family == "sha2":
            fields += ["fors_adrs", "fors_slots", "fors_stride", "p"]
            variants = ("Xmss", "ForsNode", "ForsSmall")
        else:
            fields += (["p", "fors_indices"] if packed else ["fors_indices", "p"]) + ["fors_adrs", "fors_stride", "fors_slots"]
            variants = ("Xmss", "ForsGroupLevel", "ForsGroupSmall")
        args = {arg["index"]: ("field", "closure", fields.index(arg["name"]))
                for arg in locals_["locals"][1:1 + locals_["arg_count"]]}
        for variant in variants:
            arms["check_arm"](translated, worker, family, variant, packed_enabled=packed,
                              arguments=args)


def capture_install(parent, worker):
    """Resolve each constructed field to the caller local supplied to execute."""
    fields = {int(i): n for n, i in re.findall(r"debug (\w+) => \(\*\(\(\*_1\)\.(\d+):", worker)}
    block, = [lines for lines in mir["block_map"](parent).values()
              if any("{closure@" in line and "next: " in line for line in lines)]
    aliases = {}
    bindings = {}
    closure = None
    for line in block[:-1]:
        line = line.strip()
        if ref := re.fullmatch(r"(_\d+) = &(_\d+);", line):
            aliases[ref[1]] = ref[2]
            continue
        definition = re.fullmatch(r"(_\d+) = (\{closure@[^}]+\}) \{ (.+) \};", line)
        if not definition or closure:
            raise ValueError(f"unexpected worker capture construction: {line}")
        closure = definition[1]
        kind = definition[2]
        for index, item in enumerate(definition[3].split(", ")):
            name, mode, place = re.fullmatch(r"(\w+): (copy|move) (_\d+)", item).groups()
            if mode == "move" and place in aliases:
                mode, place = "shared", aliases[place]
            if fields[index] != name or f"debug {name} => {place};" not in parent:
                raise ValueError(f"worker capture {name} does not refer to its declared caller local")
            bindings[name] = (mode, place)
    if len(bindings) != len(fields) or closure is None:
        raise ValueError("incomplete worker capture construction")
    call = re.fullmatch(r"_\d+ = (?:pool::)?execute::<" + re.escape(kind) +
                        r">\(copy (_\d+), const true, copy (_\d+)\) -> (.+);", block[-1].strip())
    if not call or aliases.get(call[2]) != closure or f"debug active_workers => {call[1]};" not in parent:
        raise ValueError("pool execute no longer receives the constructed fill closure and worker limit")
    return bindings, call[1], call[3]


def check_capture_call(wrapper, stem, names):
    fields = dict(re.findall(r"debug (\w+) => \(\*\(\(\*_1\)\.(\d+):", wrapper))
    by_index = {index: name for name, index in fields.items()}
    origins = {}
    blocks = mir["block_map"](wrapper)
    if set(blocks) != {0, 1} or [s.strip() for s in blocks[1]] != ["return;"]:
        raise ValueError(f"{stem} capture adapter control flow changed")
    for line in blocks[0][:-1]:
        dest, source = line.strip().removesuffix(";").split(" = ")
        capture = re.fullmatch(r"(?:no_retag )?copy (.+)", source)
        if capture and (field := mir["CAPTURE"].fullmatch(capture[1])):
            origins[dest] = by_index[field[1]]
        elif load := re.fullmatch(r"copy \(\*(_\d+)\)", source):
            origins[dest] = origins[load[1]]
        else:
            raise ValueError(f"unexpected {stem} capture operation: {line}")
    call = re.fullmatch(r"_0 = " + re.escape(stem) +
                        r"::fill_worker::<N>\(([^()]*)\) -> \[return: bb1, unwind continue\];",
                        blocks[0][-1].strip())
    if not call:
        raise ValueError(f"{stem} capture adapter no longer calls the lifted worker")
    actual = [origins[re.fullmatch(r"(?:copy|move) (_\d+)", arg)[1]] for arg in call[1].split(", ")]
    if actual != names:
        raise ValueError(f"{stem} capture adapter supplied {actual}, expected {names}")


def compare_mir(crate, target, scratch):
    pair = []
    for label, source in (("production", tools["ROOT"] / "rust"), ("lifted", crate)):
        output = scratch / (label + ".mir")
        facade["run"](["cargo", "+nightly-2026-09-17", "rustc", "--locked", "--lib", "--features",
                       "parallel,platform-sha2", "--target-dir", scratch / label, "--target", target, "--", "--emit=mir=" + str(output)], source)
        pair.append(output.read_text())
    original, lifted = pair
    code = ["import Parallel.WorkerMir", "open ParallelWorkerMir", "set_option maxRecDepth 16384"]
    for family in ("sha2", "shake"):
        stem = family + "_ops::sign_parallel"
        wrapper = mir["function"](lifted, stem + "::{closure#4}")
        helper = mir["function"](lifted, stem + "::fill_worker")
        locals_ = dict(re.findall(r"^    debug (\w+) => (_\d+);", helper, re.MULTILINE))
        arguments = re.findall(r"(_\d+): ", helper.split(") ->", 1)[0])
        by_local = {v: k for k, v in locals_.items()}
        check_capture_call(wrapper, stem, [by_local[v] for v in arguments])
        source = mir["function"](original, stem + "::{closure#4}")
        if capture_install(mir["function"](original, stem), source) != capture_install(mir["function"](lifted, stem), wrapper):
            raise ValueError(f"{target} {family} capture origins or pool call successors changed after lifting")
        left, left_calls = mir["normal_graph"](source, False, region="cached_fill")
        right, right_calls = mir["normal_graph"](helper, True, region="cached_fill")
        if left_calls or right_calls or left != right:
            raise ValueError(f"{target} {family} compiled worker blocks differ after lifting")
        code.append(mir["graph_witness"](left, right, family).removesuffix(f"#print axioms {family}_runs\n"))
    # Both graphs share one literal dictionary per pair and the checked trace theorem.
    audit = scratch / "WorkerGraphs.lean"
    arms["audit_proofs"](audit, code, ["sha2_runs", "shake_runs"], [], facade["run"], tools["LEAN"])


def extract_feature_source(crate, target, scratch):
    """Translate the CPU and digest-width checks that guard the packed worker."""
    if target in portable:
        return ""
    scratch.mkdir()
    roots = ("crate::cache::shake_ops::simd::available", "crate::shake256::parallel::available")
    llbc = scratch / "features.llbc"
    facade["run"]([tools["CHARON"], "cargo", "--preset=aeneas",
                   *(arg for root in roots for arg in ("--start-from", root, "--include", root)),
                   "--opaque", "crate", "--dest-file", llbc,
                   "--", "--locked", "--features", "parallel,platform-sha2", "--target", target], crate)
    facade["run"]([tools["AENEAS"], "-backend", "lean", "-abort-on-error", "-no-progress-bar", "-split-files",
                   "-namespace", "CacheopsRust", "-dest", scratch, llbc], tools["ROOT"])
    return facade["common"]["body"](scratch / "Funs.lean", "CacheopsRust")


def check(crate, target, scratch):
    scratch.mkdir()
    compare_mir(crate, target, scratch)
    llbc = scratch / "worker.llbc"
    roots = [f"crate::cache::{family}_ops::sign_parallel" for family in ("sha2", "shake")]
    facade["run"]([tools["CHARON"], "cargo", "--preset=aeneas", "--no-dedup-serialized-ast",
                   *(arg for root in roots for arg in ("--start-from", root, "--include", root)),
                   "--opaque", "crate", "--include", "crate::params::Params", "--dest-file", llbc,
                   "--", "--locked", "--features", "parallel,platform-sha2", "--target", target], crate)
    check_worker_operands(llbc, target)
    facade["run"]([tools["AENEAS"], "-backend", "lean", "-abort-on-error", "-no-progress-bar", "-split-files",
                   "-namespace", "CacheopsRust", "-dest", scratch, llbc], tools["ROOT"])
    feature_source = extract_feature_source(crate, target, scratch / "feature")
    check_worker_proofs(scratch, target, feature_source)
    print(f"{target}: Lean checked both extracted workers, their target dispatch and their returned signatures.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", action="append", choices=targets)
    args = parser.parse_args()
    bindings = (Path(__file__).parent / "cache-proof/FillSha2Bindings.lean.in").read_text()
    modules = re.findall(r"^import ([\w.]+)$", bindings, re.M)
    facade["run"](["lake", "build", "Parallel.WorkerMir", *modules], tools["LEAN"])
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        crate = tools["copy_rust_crate"](root)
        lift_workers(crate)
        for target in args.target or targets:
            check(crate, target, root / target)


if __name__ == "__main__":
    main()
