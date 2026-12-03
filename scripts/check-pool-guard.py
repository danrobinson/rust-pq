#!/usr/bin/env python3
"""Check pinned rustc MIR for pool slot routing, wakeup and guard cleanup."""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
FACADE = runpy.run_path(str(ROOT / "scripts/check-platform-facade.py"))
CHECK_SLOT_ROUTING = runpy.run_path(str(ROOT / "scripts/parallel-proof/pool_slots.py"))["check_slot_routing"]


def one(pattern, text):
    matches = list(re.finditer(pattern, text))
    if len(matches) != 1:
        raise ValueError(f"expected one MIR match for {pattern}; found {len(matches)}")
    return matches[0]


def graph_from_mir(mir, source, *, branch_graph=False):
    # MIR projects fields by ordinal. Recover these from the same crate, and
    # verify the address-producing instructions, not just the atomic call names.
    struct = source.split("struct Pool {", 1)[1].split("\n}", 1)[0]
    fields = re.findall(r"(?m)^    (\w+):", struct)
    busy, job, remaining = (fields.index(k) for k in ("busy", "job", "remaining"))
    body = one(r"(?ms)^fn pool::<impl at src/pool.rs:[^\n]+>::drop\(_1: &mut PoolGuard<'_>\) -> \(\) \{(.*?)^\}", mir)[1]
    blocks = {int(k): " ".join(v.split()) for k, v in re.findall(r"    bb(\d+)(?: \(cleanup\))?: \{(.*?)\n    \}", body, re.S)}
    var = r"(_\d+)"
    def locate(pattern):
        [(k, match)] = [(k, match) for k, text in blocks.items() for match in re.finditer(pattern, text)]
        return k, match
    field = lambda i, ty: rf"{var} = no_retag copy \(\(\*_1\)\.0: &pool::Pool\); {var} = &\(\(\*\1\)\.{i}: {ty}\); "
    read, load = locate(field(remaining, r"core::sync::atomic::Atomic<usize>") +
                        rf"{var} = core::sync::atomic::Ordering::Acquire; {var} = Atomic::<usize>::load\(move \2, move \3\) -> \[return: bb(\d+), unwind continue\];")
    test = int(load[5])
    compare = re.fullmatch(rf"{var} = Lt\(copy {load[4]}, const 2_usize\); switchInt\(move \1\) -> \[0: bb(\d+), otherwise: bb(\d+)\];", blocks[test])
    if not compare:
        raise ValueError("changed low-count exit condition")
    low = int(compare[3])
    if [i for i, body in blocks.items() if test in map(int, re.findall(r"\bbb(\d+)\b", body))] != [read]:
        raise ValueError("low check bypasses the acquire load")
    get, pointee = locate(field(job, r"core::cell::UnsafeCell<core::option::Option<pool::Job>>") +
                          rf"{var} = UnsafeCell::<Option<pool::Job>>::get\(move \2\)")
    none = one(r"(_\d+) = Option::<pool::Job>::None;", blocks[get])[1]
    for local in (pointee[3], none):
        one(rf"(?m)^        {local} = ", body)
    clear, _ = locate(rf"^\(\*{pointee[3]}\) = move {none};")
    if len(re.findall(r"\(\*_\d+\) = ", body)) != 1:
        raise ValueError("unexpected raw write in the destructor")
    release, store = locate(field(busy, r"core::sync::atomic::Atomic<bool>") +
                            rf"{var} = core::sync::atomic::Ordering::Release; _\d+ = Atomic::<bool>::store\(move \2, const false, move \3\) -> \[return: bb(\d+), unwind continue\];")
    ret, _ = locate(r"^return;$")
    panic, _ = locate(r"panic_fmt\([^;]+\) -> unwind continue;")
    # Follow the acquire result through the low-word block and the two
    # post-release switches. The reachability certificate below establishes
    # that the release follows that low-word observation on every exit path.
    failed = one(rf"^{var} = Eq\(copy {load[4]}, const 1_usize\);", blocks[low])[1]
    one(rf"(?m)^        {failed} = ", body)
    switch = re.fullmatch(rf"switchInt\(copy {failed}\) -> \[0: bb{ret}, otherwise: bb(\d+)\];",
                          blocks[int(store[4])])
    if not switch:
        raise ValueError("release does not select the worker failure path")
    current = re.fullmatch(rf"{var} = panicking\(\) -> \[return: bb(\d+), unwind continue\];",
                           blocks[int(switch[1])])
    if not current:
        raise ValueError("missing caller unwind check")
    branch = re.fullmatch(rf"switchInt\(move {current[1]}\) -> \[0: bb(\d+), otherwise: bb{ret}\];",
                          blocks[int(current[2])])
    if not branch:
        raise ValueError("caller unwind check does not suppress the second panic")
    message = re.fullmatch(rf'{var} = Arguments::[^;]+from_str\(const "SLH-DSA worker panicked"\) -> '
                           rf'\[return: bb{panic}, unwind continue\];', blocks[int(branch[1])])
    if not message or not re.search(rf"panic_fmt\(move {message[1]}\)", blocks[panic]):
        raise ValueError("worker panic path does not reach panic_fmt")
    if branch_graph:
        tests = {
            (test, low): "low",
            (int(store[4]), ret): "clean",
            (int(store[4]), int(switch[1])): "failed",
            (int(current[2]), ret): "unwinding",
            (int(current[2]), int(branch[1])): "running",
        }
        edges = [(pc, tests.get((pc, dest), "always"), dest)
                 for pc, text in blocks.items() for dest in map(int, re.findall(r"\bbb(\d+)\b", text))]
        return edges, ret, panic
    edges = []
    synthetic = max(blocks) + 1
    # Exceptional calls can leave before returning. Such unwind suffixes, and
    # compiler-inserted aborts, are deliberately not labeled completed drops.
    for pc, text in blocks.items():
        targets = list(map(int, re.findall(r"\bbb(\d+)\b", text)))
        if any(dst not in blocks for dst in targets):
            raise ValueError("unknown MIR successor")
        if pc in (ret, panic):
            edges.append((pc, "finish", synthetic))
            synthetic += 1
        origin = pc
        if pc == clear:
            edges.append((pc, "clearJob", synthetic))
            origin, synthetic = synthetic, synthetic + 1
        for dst in targets:
            name = "other"
            if pc == test and dst == low:
                name = "acquiredLow"
            if pc == release and dst == int(store[4]):
                name = "releaseBusy"
            edges.append((origin, name, dst))
    return edges, read, low, ret


def check_join_wake(mir, source):
    """Bind the final-worker handshake to the actual operands and normal MIR edges."""
    fields = re.findall(r"(?m)^    (\w+):", source.split("struct Pool {", 1)[1].split("\n}", 1)[0])
    remaining, parked, lock, cv = (fields.index(k) for k in ("remaining", "caller_parked", "done_lock", "done_cv"))

    def blocks(header):
        body = one(r"(?ms)^fn " + header + r" \{(.*?)^\}", mir)[1]
        return {int(i): " ".join(text.split()) for i, text in
                re.findall(r"    bb(\d+)(?: \(cleanup\))?: \{(.*?)\n    \}", body, re.S)}

    def checked(graph, pc, pattern):
        match = re.fullmatch(pattern, graph[pc])
        if match is None:
            raise ValueError(f"changed join wakeup MIR in bb{pc}: {graph[pc]}")
        return match

    def locate(graph, pattern):
        matches = [(pc, m) for pc, text in graph.items() if (m := re.fullmatch(pattern, text))]
        if len(matches) != 1:
            raise ValueError(f"expected one join wakeup operation for {pattern}")
        return matches[0]

    def incoming(graph, target, *expected):
        predecessors = {pc for pc, text in graph.items()
                        if target in map(int, re.findall(r"\bbb(\d+)\b", text))}
        if predecessors != set(expected):
            raise ValueError(f"unexpected incoming edges to wait protocol block bb{target}")

    def field(i, ty, caller):
        receiver = r"(?P<pool>_\d+) = no_retag copy \(\(\*_1\)\.0: &pool::Pool\); " if caller else ""
        pool = "(?P=pool)" if caller else "_1"
        return receiver + rf"(?P<address>_\d+) = &\(\(\*{pool}\)\.{i}: {re.escape(ty)}\); "

    def atom(i, ty, order, call, caller, prefix="", unwind=" continue"):
        return (field(i, f"core::sync::atomic::Atomic<{ty}>", caller) +
                rf"(?P<order>_\d+) = core::sync::atomic::Ordering::{order}; "
                rf"(?P<result>_\d+) = Atomic::<{ty}>::{call}\(move (?P=address), {prefix}move (?P=order)\)"
                rf" -> \[return: bb(?P<next>\d+), unwind{unwind}\];")

    def branch(graph, value, op, threshold):
        return checked(graph, int(value["next"]),
                       rf"(_\d+) = {op}\(move {value['result']}, const {threshold}_usize\); "
                       r"switchInt\(move \1\) -> \[0: bb(\d+), otherwise: bb(\d+)\];")

    def recover_guard(graph, pc, result, unwind):
        recovered = checked(graph, pc,
            rf"(?P<value>_\d+) = Result::[^;]+::unwrap_or_else::<(?P<closure>\{{closure@src/pool.rs:[^}}]+\}})>"
            rf"\(move {result}, const ZeroSized: (?P=closure)\)"
            rf" -> \[return: bb(?P<next>\d+), unwind{unwind}\];")
        closure = blocks(r"[^\n]+\(_1: " + re.escape(recovered["closure"]) +
                         r", _2: PoisonError<std::sync::MutexGuard<'_, \(\)>>\) -> std::sync::MutexGuard<'_, \(\)>")
        consumes = checked(closure, 0,
            r"_0 = PoisonError::<std::sync::MutexGuard<'_, \(\)>>::into_inner\((?:copy|move) _2\)"
            r" -> \[return: bb(\d+), unwind continue\];")
        checked(closure, int(consumes[1]), "return;")
        return recovered

    def lock_guard(graph, pc, caller):
        call = checked(graph, pc, field(lock, "std::sync::Mutex<()>", caller) +
                       r"(?P<locked>_\d+) = std::sync::Mutex::<\(\)>::lock\(move (?P=address)\)"
                       r" -> \[return: bb(?P<next>\d+), unwind continue\];")
        return recover_guard(graph, int(call["next"]), call["locked"], " continue")

    drop = blocks(r"pool::<impl at src/pool.rs:[^\n]+>::drop\(_1: &mut PoolGuard<'_>\) -> \(\)")
    announce_pc, announce = locate(drop, atom(parked, "bool", "SeqCst", "store", True, "const true, "))
    sc = checked(drop, int(announce["next"]), atom(remaining, "usize", "SeqCst", "load", True))
    sc_branch = branch(drop, sc, "Ge", 2)
    withdraw = checked(drop, int(sc_branch[2]), atom(parked, "bool", "Relaxed", "store", True, "const false, "))
    guard = lock_guard(drop, int(sc_branch[3]), True)
    inner = checked(drop, int(guard["next"]), r"_\d+ = const true; goto -> bb(\d+);")
    acquire = checked(drop, int(inner[1]), atom(remaining, "usize", "Acquire", "load", True, unwind=r": bb\d+"))
    wait_branch = branch(drop, acquire, "Ge", 2)
    wait = checked(drop, int(wait_branch[3]), field(cv, "std::sync::Condvar", True) +
                   rf"_\d+ = const false; (?P<guard>_\d+) = move {guard['value']}; "
                   r"(?P<waited>_\d+) = std::sync::Condvar::wait::<\(\)>\(move (?P=address), move (?P=guard)\)"
                   r" -> \[return: bb(?P<next>\d+), unwind: bb\d+\];")
    reacquire = recover_guard(drop, int(wait["next"]), wait["waited"], r": bb\d+")
    checked(drop, int(reacquire["next"]),
            rf"_\d+ = const true; {guard['value']} = move {reacquire['value']}; goto -> bb{inner[1]};")
    release = checked(drop, int(wait_branch[2]),
                      rf"drop\({guard['value']}\) -> \[return: bb(\d+), unwind continue\];")
    checked(drop, int(release[1]), rf"_\d+ = const false; goto -> bb{sc_branch[2]};")
    checked(drop, int(withdraw["next"]), atom(remaining, "usize", "Acquire", "load", True))
    incoming(drop, int(announce["next"]), announce_pc)
    incoming(drop, int(inner[1]), int(guard["next"]), int(reacquire["next"]))
    incoming(drop, int(wait_branch[3]), int(acquire["next"]))
    incoming(drop, int(release[1]), int(wait_branch[2]))
    incoming(drop, int(sc_branch[2]), int(sc["next"]), int(release[1]))

    worker = blocks(r"worker_once\(_1: &Pool, _2: &WorkerSlot\) -> \(\)")
    _, retire = locate(worker, atom(remaining, "usize", "SeqCst", "fetch_sub", False, "const 2_usize, "))
    retires_last = branch(worker, retire, "Lt", 4)
    flag = checked(worker, int(retires_last[3]), atom(parked, "bool", "SeqCst", "load", False))
    armed = checked(worker, int(flag["next"]),
                    rf"switchInt\(move {flag['result']}\) -> \[0: bb{retires_last[2]}, otherwise: bb(\d+)\];")
    guard = lock_guard(worker, int(armed[1]), False)
    notify = checked(worker, int(guard["next"]), field(cv, "std::sync::Condvar", False) +
                     r"_\d+ = std::sync::Condvar::notify_one\(move (?P=address)\)"
                     r" -> \[return: bb(?P<next>\d+), unwind: bb\d+\];")
    checked(worker, int(notify["next"]),
            rf"drop\({guard['value']}\) -> \[return: bb{retires_last[2]}, unwind continue\];")
    checked(worker, int(retires_last[2]), "return;")
    incoming(worker, int(retires_last[3]), int(retire["next"]))
    incoming(worker, int(armed[1]), int(flag["next"]))
    incoming(worker, int(notify["next"]), int(guard["next"]))
    return int(withdraw["next"])


def certificate(edges):
    # Synthesize a convenient overapproximation; Lean checks the certificate.
    sequence = ("waiting", "joined", "cleared", "released", "finished")
    actions = ("acquiredLow", "clearJob", "releaseBusy", "finish")
    states, todo = {(0, "waiting")}, [(0, "waiting")]
    while todo:
        pc, phase = todo.pop()
        for origin, action, dst in edges:
            if pc != origin:
                continue
            nxt = phase if action == "other" else "bad"
            if action in actions and phase == sequence[actions.index(action)]:
                nxt = sequence[actions.index(action) + 1]
            if (dst, nxt) not in states:
                states.add((dst, nxt))
                todo.append((dst, nxt))
    return sorted(states)


def check_exit_paths(mir, source, scratch):
    edges, ret, panic = graph_from_mir(mir, source, branch_graph=True)
    graph = ",".join(f"({pc},.{label},{dest})" for pc,label,dest in edges)
    lines = ["import Parallel.PoolGuardExit", "open ParallelPool.GuardExit",
             f"def graph : List Edge := [{graph}]",
             "set_option maxRecDepth 10000", "set_option maxHeartbeats 2000000"]
    for word in (0, 1, 2):
        for unwinding in (False, True):
            unwind = str(unwinding).lower()
            permits = {"always": True, "low": word < 2, "clean": word != 1, "failed": word == 1,
                       "unwinding": unwinding, "running": not unwinding}
            parents = {0: None}
            todo = [0]
            while todo:
                pc = todo.pop()
                for src, label, dest in edges:
                    if src == pc and permits[label] and dest not in parents:
                        parents[dest] = (pc, label)
                        todo.append(dest)
            name = f"s{word}{unwind}"
            lines.append(f"def {name} : List Nat := {sorted(parents)}")
            if word < 2:
                dest = ret if word == 0 or unwinding else panic
                steps = []
                pc = dest
                while pc != 0:
                    src, label = parents[pc]
                    steps.append((src, label, pc))
                    pc = src
                lines += [f"theorem path{word}{unwind} : Path graph {word} {unwind} {dest} := by",
                          f"  have h0 : Path graph {word} {unwind} 0 := .start"]
                for i, (src, label, dst) in enumerate(reversed(steps)):
                    lines.append(f"  have h{i+1} := h{i}.step (show ({src},.{label},{dst}) ∈ graph by decide) (by decide)")
                lines.append(f"  exact h{len(steps)}")
    lines += [f"theorem exits : Exits graph {ret} {panic} := by",
              "  constructor",
              "  · intro u; cases u",
              "    · exact ⟨s2false,by decide,by decide,by decide⟩",
              "    · exact ⟨s2true,by decide,by decide,by decide⟩",
              "  · intro u; cases u",
              "    · exact ⟨s0false,by decide,by decide⟩",
              "    · exact ⟨s0true,by decide,by decide⟩",
              "  · exact ⟨s1false,by decide,by decide⟩",
              "  · exact ⟨s1true,by decide,by decide⟩",
              f"example {{word}} (p : Path graph word false {ret}) : word = 0 :=",
              f"  NormalExit.zero ⟨⟨graph,{ret},{panic},exits,p⟩⟩"]
    path = scratch / "GuardExitPaths.lean"
    path.write_text("\n".join(lines) + "\n")
    subprocess.run(["lake", "env", "lean", path], cwd=ROOT / "lean-hw", check=True)


def check_instance(edges, path, *, rejected=False):
    graph = ",".join(f"({x},.{a},{y})" for x, a, y in edges)
    states = ",".join(f"({x},.{p})" for x, p in certificate(edges))
    path.write_text(f"""import Parallel.PoolGuard
open ParallelPool.Guard
def cfg : List Edge := [{graph}]
def invariant : Certificate := [{states}]
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem valid : check cfg invariant = true := by decide
theorem order {{pc p history}} (path : Walk cfg pc p history) :
    p ≠ .bad ∧ history.filter (· != .other) = events p := walk_order valid path
def workers := @clears_after_workers cfg invariant valid
def workerOutcomes {{workers workerGraph workerCert mods}} :=
  @clear_worker_outcomes workers workerGraph workerCert mods cfg invariant valid
theorem complete {{pc p history dst}} (path : Walk cfg pc p history) (exitEdge : (pc,.finish,dst) ∈ cfg) :
    history.filter (· != .other) = [.releaseBusy,.clearJob,.acquiredLow] := exit_order valid path exitEdge
""")
    result = subprocess.run(["lake", "env", "lean", path], cwd=ROOT / "lean-hw", text=True, capture_output=True)
    if rejected:
        if not result.returncode or "proved that the proposition" not in result.stdout.lower():
            raise ValueError(f"expected kernel rejection of a bypass: {result.stdout}{result.stderr}")
    elif result.returncode:
        raise ValueError(result.stdout + result.stderr)


def check(mir, source, scratch):
    CHECK_SLOT_ROUTING(mir, source)
    for old, changed in (
        ("RangeTo::<usize> { end: copy _2 }", "RangeTo::<usize> { end: const 0_usize }"),
        ("_32 = const false;\n        goto -> bb20;", "_32 = const false;\n        goto -> bb2;"),
        ("MulWithOverflow(copy _2, const 2_usize)", "MulWithOverflow(copy _2, const 1_usize)"),
        ("worker_once(copy _1, copy _4)", "worker_once(copy _1, const WorkerSlot)"),
        ("::compare_exchange(move _13, const pool::IDLE_SPIN, const pool::IDLE_PARKED, move _14, move _15)",
         "::compare_exchange(move _13, const pool::IDLE_SPIN, const pool::IDLE_PARKED, move _14, move _14)"),
    ):
        if old not in mir:
            raise ValueError(f"missing slot routing mutation site: {old}")
        try:
            CHECK_SLOT_ROUTING(mir.replace(old, changed), source)
        except ValueError:
            pass
        else:
            raise ValueError(f"slot routing mutant survived: {changed}")
    edges, read, low, ret = graph_from_mir(mir, source)
    if check_join_wake(mir, source) != read:
        raise ValueError("the wakeup loop does not reenter the guard's checked acquire")
    # Change the decrement operand for the final worker, leaving the
    # branch and notification call visibly present.
    start = mir.index("\nfn worker_once(")
    stop = mir.index("\n}\n", start)
    changed, edits = re.subn(r"(::fetch_sub\(move _\d+, const )2_usize", r"\g<1>1_usize", mir[start:stop])
    if edits != 1:
        raise ValueError("expected one retirement operand to mutate")
    try:
        check_join_wake(mir[:start] + changed + mir[stop:], source)
    except ValueError:
        pass
    else:
        raise ValueError("wrong retirement operand survived")
    # A Condvar return may be spurious. It must recheck while holding
    # the returned guard, even if the next path looks like normal cleanup.
    guard_body = one(r"(?ms)^fn pool::<impl at src/pool.rs:[^\n]+>::drop\(_1: &mut PoolGuard<'_>\) -> \(\) \{(.*?)^\}", mir)
    body = guard_body[1]
    reentry = one(r"(?m)^        (_\d+) = const true;\n        _\d+ = move _\d+;\n        goto -> bb(\d+);$", body)
    bad_body = body[:reentry.start(2)] + "0" + body[reentry.end(2):]
    try:
        check_join_wake(mir[:guard_body.start(1)] + bad_body + mir[guard_body.end(1):], source)
    except ValueError:
        pass
    else:
        raise ValueError("spurious wakeup bypassed the locked recheck")
    wait_recovery = one(
        r"(?ms)^fn pool::<impl at src/pool.rs:[^\n]+>::drop::\{closure#1\}[^\n]+\{(.*?)^\}", mir)
    into_inner = one(r"::(into_inner)\((?:copy|move) _2\)", wait_recovery[1])
    method = wait_recovery.start(1) + into_inner.start(1)
    try:
        check_join_wake(mir[:method] + "unrelated_guard" + mir[method+len("into_inner"):], source)
    except ValueError:
        pass
    else:
        raise ValueError("a different poisoned-wait guard recovery survived")
    # A changed failure-bit comparison must not pass the source binding.
    broken, edits = re.subn(r"(= Eq\(copy _\d+, const )1_usize(\);\n        _\d+ = Option::<pool::Job>::None;)",
                            r"\g<1>0_usize\2", mir)
    if edits != 1:
        raise ValueError("unexpected worker failure comparison mutation count")
    try:
        graph_from_mir(broken, source)
    except ValueError:
        pass
    else:
        raise ValueError("inverted packed join result survived")
    check_exit_paths(mir, source, scratch)
    check_instance(edges, scratch / "GuardCertificate.lean")
    for name, origin, target in (("BypassJoin", read, low), ("ReturnBeforeRelease", low, ret)):
        check_instance(edges + [(origin, "other", target)], scratch / (name + ".lean"), rejected=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", default="nightly-2026-09-17")
    parser.add_argument("--target", action="append", help="Rust target for MIR replay (repeatable)")
    args = parser.parse_args()
    FACADE["run"](["lake", "build", "Parallel.PoolGuard", "Parallel.PoolJoinHandoff",
                   "Parallel.PoolSlotRouting", "Parallel.PoolThreadId", "Parallel.PoolGuardExit"], ROOT / "lean-hw")
    FACADE["audit_theorems"]("Parallel.PoolGuardExit", ["ParallelPool.GuardExit.Exits.normal",
        "ParallelPool.GuardExit.Exits.panic_exit", "ParallelPool.GuardExit.NormalExit.zero"])
    FACADE["audit_theorems"]("Parallel.PoolGuard", ["ParallelPool.Guard.walk_order", "ParallelPool.Guard.exit_order",
                                                  "ParallelPool.Guard.clears_after_workers",
                                                  "ParallelPool.Guard.clear_worker_outcomes"])
    FACADE["audit_theorems"]("Parallel.PoolJoinWake", [
        "ParallelPool.JoinWake.blocking_join", "ParallelPool.JoinWake.outer_acquire_after_low",
    ])
    FACADE["audit_theorems"]("Parallel.PoolJoinProgress", ["ParallelPool.JoinWake.fair_guard_acquire"])
    FACADE["audit_theorems"]("Parallel.PoolJoinOrder", ["ParallelPool.JoinWake." + name for name in (
        "MutexChain.ordered", "NextCounterReset.ordered", "EpochRead.lower", "EpochRead.upper",
        "LockedObservation.observes_retirement",
        "OuterObservation.same_reset", "OuterObservation.read_order",
    )])
    FACADE["audit_theorems"]("Parallel.PoolJoinSC", [
        "ParallelPool.JoinWake.pending_flag_upper",
        "ParallelPool.JoinWake.SCHandshake.final_poll_armed",
        "ParallelPool.JoinWake.SCHandshake.false_poll_after_withdrawal",
    ])
    FACADE["audit_theorems"]("Parallel.PoolJoinHandoff", [
        "ParallelPool.JoinWake.futex_sequence_changed",
        "ParallelPool.JoinWake.HighCheck.notifier_armed",
        "ParallelPool.JoinWake.fair_guard_tail",
        "ParallelPool.JoinWake.fair_guard_completion",
        "ParallelPool.JoinWake.fair_worker_guard_completion",
    ])
    FACADE["audit_theorems"]("Parallel.PoolThreadId", ["ParallelPool.ThreadId.assigned",
                                                      "ParallelPool.ThreadId.unique_returns"])
    FACADE["audit_theorems"]("Parallel.PoolSlotRouting", ["ParallelPool.SlotRouting." + name for name in
        ("issued_prefix", "issued_identities", "callback_slot")])
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        source = (ROOT / "rust/src/pool.rs").read_text()
        for target in args.target or [None]:
            mir = scratch / "pool.mir"
            target_arg = ["--target", target] if target else []
            subprocess.run(["cargo", "+" + args.toolchain, "rustc", "--locked", "--features", "parallel",
                            "--lib", *target_arg, "--", "-C", "panic=unwind", "--emit=mir=" + str(mir)],
                           cwd=ROOT / "rust",
                           env={**os.environ, "CARGO_TARGET_DIR": str(scratch / "target")}, check=True)
            check(mir.read_text(), source, scratch)
            print(f"{target or 'host'}: slot routing, guard paths and wakeup operands checked; mutants rejected.")


if __name__ == "__main__":
    main()
