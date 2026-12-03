#!/usr/bin/env python3
"""Enumerate finite pool event projections in herdtools7's RC11 model."""
import argparse
import re
import runpy
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUITE = ROOT / "scripts/parallel-proof/pool"
# Each C atomic event is copied from the corresponding operation on the Rust
# fast path. job and used are relaxed observation markers: observing stale
# values indicates a missing happens-before edge without introducing C data races.
BINDINGS = {
    "atomic_store_explicit(remaining, 2,": "pool.remaining.store(n_workers*2,Ordering::Relaxed)",
    "atomic_exchange_explicit(slot, 2,": "slot.state.swap(WORK_PENDING,Ordering::AcqRel)",
    "atomic_load_explicit(remaining, memory_order_acquire": "self.pool.remaining.load(Ordering::Acquire)",
    "atomic_load_explicit(remaining, memory_order_seq_cst": "self.pool.remaining.load(Ordering::SeqCst)",
    "atomic_store_explicit(armed, 1,": "self.pool.caller_parked.store(true,Ordering::SeqCst)",
    "atomic_store_explicit(armed, 0,": "self.pool.caller_parked.store(false,Ordering::Relaxed)",
    "atomic_load_explicit(armed,": "pool.caller_parked.load(Ordering::SeqCst)",
    "atomic_store_explicit(busy, 0,": "self.pool.busy.store(false,Ordering::Release)",
    "atomic_load_explicit(slot,": "slot.state.load(Ordering::Acquire)",
    "atomic_store_explicit(slot, 0,": "slot.state.store(IDLE_SPIN,Ordering::Release)",
    "atomic_fetch_sub_explicit(remaining, 2,": "pool.remaining.fetch_sub(2,Ordering::SeqCst)",
    "atomic_fetch_or_explicit(remaining, 1,": "pool.remaining.fetch_or(1,Ordering::Relaxed)",
    "atomic_compare_exchange_strong_explicit(busy, expected, 1,":
        ".compare_exchange(false,true,Ordering::Acquire,Ordering::Relaxed)",
}
ORDER = {"Relaxed": "relaxed", "Release": "release", "Acquire": "acquire",
         "AcqRel": "acq_rel", "SeqCst": "seq_cst"}

SUCCESSES = {
    "reuse": "1:first=1 /\\ 1:second=2 /\\ 2:seen=1",
    "reset-publish": "1:value=1 /\\ 0:join=0 /\\ 0:done=1",
    "panic-release-sequence": "0:old=4 /\\ 1:before=2 /\\ 1:old=3 /\\ 2:join=1 /\\ 2:a=1 /\\ 2:b=1",
    "join-wakeup": "0:checked=3 /\\ 1:old=3 /\\ 1:flag=1",
    "join-withdrawal": "0:checked=2 /\\ 0:locked=0 /\\ 1:old=2 /\\ 1:flag=0",
}
HANDSHAKE_ORDERS = [(event, event.replace("seq_cst", "relaxed")) for event in (
    "atomic_store_explicit(armed, 1, memory_order_seq_cst)",
    "atomic_load_explicit(remaining, memory_order_seq_cst)",
    "atomic_fetch_sub_explicit(remaining, 2, memory_order_seq_cst)",
    "atomic_load_explicit(armed, memory_order_seq_cst)",
)]
MUTANTS = {
    "reuse": [
        ("atomic_store_explicit(busy, 0, memory_order_release)", "atomic_store_explicit(busy, 0, memory_order_relaxed)"),
        ("atomic_store_explicit(slot, 0, memory_order_release);", ""),
    ],
    "reset-publish": [
        ("atomic_store_explicit(remaining, 2, memory_order_relaxed);", ""),
        ("atomic_exchange_explicit(slot, 2, memory_order_acq_rel)", "atomic_exchange_explicit(slot, 2, memory_order_relaxed)"),
    ],
    "panic-release-sequence": [
        ("atomic_load_explicit(remaining, memory_order_acquire)", "atomic_load_explicit(remaining, memory_order_relaxed)"),
    ],
    "join-wakeup": HANDSHAKE_ORDERS,
    "join-withdrawal": [*HANDSHAKE_ORDERS, ("if (word < 2)", "if (word >= 2)")],
}


def run(binary, libdir, path, content, want, *, undefined=None, model="rc11.cat"):
    path.write_text(content)
    args = [binary] + (["-I", libdir] if libdir else []) + ["-model", model, str(path)]
    output = subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=120).stdout
    if not re.search(r"^Observation \w+ " + want + r" \d+ \d+$", output, re.M):
        raise ValueError(f"expected {want} for {path.name}\n{output}")
    if undefined is not None and bool(re.search(r"^Flag \*undef\*$", output, re.M)) != undefined:
        raise ValueError(f"unexpected RC11 data-race result for {path.name}\n{output}")


def signing_phase(binary, libdir, folder):
    # Relaxed observation markers isolate the edge contributed by the phase
    # protocol. Production OnceLock operations have additional guarantees.
    rust = re.sub(r"//[^\n]*|\s+", "", (ROOT / "rust/src/slh/parallel.rs").read_text())
    sites = ["ifphase1_done.fetch_add(1,Ordering::AcqRel)+1==total_phase1{",
             "let_=roots_cell.set(roots);", "phase2_state.store(PHASE2_READY,Ordering::Release);",
             "letst=phase2_state.load(Ordering::Acquire);ifst==PHASE2_READY{break;}",
             'letroots=roots_cell.get().expect("rootsready");']
    if any(rust.count(site) != 1 for site in sites) or [rust.index(s) for s in sites] != sorted(rust.index(s) for s in sites):
        raise ValueError("review phase-one reduction and phase-two publication order")
    path = folder / "signing-phase.litmus"
    model = (SUITE / path.name).read_text()
    run(binary, libdir, path, model, "Never")
    good = r"exists (0:first=0 /\ 1:last=1 /\ 1:reduced=1 /\ 2:seen=1 /\ 2:input=1)"
    run(binary, libdir, path, model.split("exists (")[0] + good + "\n", "Sometimes")
    for line in ("first = atomic_fetch_add_explicit(done, 1, memory_order_acq_rel)",
                 "last = atomic_fetch_add_explicit(done, 1, memory_order_acq_rel)",
                 "atomic_store_explicit(ready, 1, memory_order_release)",
                 "atomic_load_explicit(ready, memory_order_acquire)"):
        if model.count(line) != 1:
            raise ValueError(f"missing phase event {line}")
        mutant = re.sub(r"memory_order_\w+", "memory_order_relaxed", line)
        run(binary, libdir, path, model.replace(line, mutant), "Sometimes")
    print("signing phases: stale reads excluded, successful path and four weakened-order controls witnessed", flush=True)


def cached_publication_join(binary, libdir, folder, pool):
    cache = re.sub(r"//[^\n]*|\s+", "", (ROOT / "rust/src/cache.rs").read_text())
    signers = cache.split("fnsign_parallel<constN:usize>(")[1:]
    if len(signers) != 2:
        raise ValueError("expected a SHA-2 and SHAKE cached signer")
    for signer in signers:
        fill, readback = signer.split("crate::pool::execute(active_workers,true,&fill);", 1)
        if (".set(" not in fill or 'slot.get().expect("allFORSjobsjoined")' not in readback
                or 'xmss_slots[slot].get().expect("allXMSSjobsjoined")' not in readback):
            raise ValueError("cached signer no longer reads the published cells after pool return")
    retire = "pool.remaining.fetch_sub(2,Ordering::SeqCst)"
    if pool.index("run_worker_job(job.call,job.data)") >= pool.index(retire):
        raise ValueError("cached publication must precede the helper retirement decrement")
    path = folder / "cached-publication-join.litmus"
    source = (SUITE / path.name).read_text()
    reader = "atomic_load_explicit(remaining, memory_order_acquire)"
    worker = "atomic_fetch_sub_explicit(remaining, 2, memory_order_seq_cst)"
    for load_order in ("Acquire", "SeqCst"):
        if f"self.pool.remaining.load(Ordering::{load_order})" not in pool:
            raise ValueError("cached publication join no longer uses the checked load")
        read = reader.replace("acquire", ORDER[load_order])
        for exchange_order in ("release", "acq_rel"):
            model = source.replace(reader, read).replace(", 0, memory_order_release", f", 0, memory_order_{exchange_order}")
            run(binary, libdir, path, model, "Never")
            setup = model.split("exists (")[0]
            success = r"exists (2:joined=0 /\ 2:f0=0 /\ 2:f1=0 /\ 2:v0=1 /\ 2:v1=1)"
            run(binary, libdir, path, setup + success + "\n", "Sometimes")
            stale_flag = setup + r"exists (2:joined=0 /\ 2:f0=3)" + "\n"
            run(binary, libdir, path, stale_flag.replace(read, reader.replace("acquire", "relaxed")), "Sometimes")
            run(binary, libdir, path, stale_flag.replace(worker, worker.replace("seq_cst", "relaxed"), 1), "Sometimes")
    print("cached publication join: zero counter excludes stale flags and values for both helpers", flush=True)


def cached_arm64_readback(binary, libdir, folder):
    path = folder / "cached-arm64-readback.litmus"
    source = (SUITE / path.name).read_text()
    program, stale = source.split("exists (")
    def check(program, outcome, want):
        run(binary, libdir, path, program + "exists (" + outcome, want, model="aarch64.cat")

    for guard in ("LDAPR", "LDAR"):
        code = program.replace("LDAPR X5", guard + " X5")
        check(code, stale, "Never")
        for first, second in ((4, 2), (2, 4)):
            check(code, rf"0:X4={first} /\ 1:X4={second} /\ 2:X5=0 /\ 2:X6=0 /\ "
                        r"2:X8=0 /\ 2:X7=1 /\ 2:X9=2)", "Sometimes")
    check(program.replace("LDAPR X6", "LDR X6").replace("LDAPR X8", "LDR X8"), stale, "Never")
    check(program.replace("LDAPR X5", "LDR X5"), r"2:X5=0 /\ 2:X6=1)", "Sometimes")
    check(program.replace("LDAPR", "LDR"),
          r"2:X5=0 /\ 2:X6=0 /\ 2:X8=0 /\ (2:X7=0 \/ 2:X9=0))", "Sometimes")
    print("Apple Arm pool readback: both retirement orders and both guard loads checked", flush=True)


def cached_payload_fragments(binary, libdir, folder):
    path = folder / "cached-payload-fragments.litmus"
    source = (SUITE / path.name).read_text()
    run(binary, libdir, path, source, "Never", undefined=False)
    success = r"exists (2:joined=0 /\ 2:f0=0 /\ 2:f1=0 /\ 2:v0=1 /\ 2:v1=1 /\ 2:v2=2 /\ 2:v3=2)"
    run(binary, libdir, path, source.split("exists (")[0] + success, "Sometimes", undefined=False)
    # The join by itself orders both ordinary fragments. With only the
    # per-cell acquires, stale flags are possible but a read of a published
    # cell still sees all its bytes. Removing both permits a data race.
    relaxed_flags = source.replace("first, memory_order_acquire", "first, memory_order_relaxed").replace(
        "second, memory_order_acquire", "second, memory_order_relaxed")
    run(binary, libdir, path, relaxed_flags, "Never", undefined=False)
    relaxed_join = source.replace("remaining, memory_order_acquire", "remaining, memory_order_relaxed")
    run(binary, libdir, path, relaxed_join, "Sometimes", undefined=False)
    stale_data = r"exists (2:joined=0 /\ 2:f0=0 /\ 2:f1=0 /\ (2:v0!=1 \/ 2:v1!=1 \/ 2:v2!=2 \/ 2:v3!=2))"
    run(binary, libdir, path, relaxed_join.split("exists (")[0] + stale_data, "Never", undefined=False)
    run(binary, libdir, path, source.replace("memory_order_acquire", "memory_order_relaxed"),
        "Sometimes", undefined=True)
    print("cached ordinary payloads: both publication paths and the data-race control checked", flush=True)


def mutex_handoff(binary, libdir, folder):
    # Distinct unlocked words force each successful acquire to read the
    # preceding owner's release. These are witnesses for the mutex contract.
    path = folder / "join-mutex-handoff.litmus"
    model = (SUITE / path.name).read_text()
    run(binary, libdir, path, model, "Never")
    header = model.split("exists (")[0]
    good = r"exists (2:acquired=1 /\ 2:inner=0 /\ 2:outer=0)"
    run(binary, libdir, path, header + good + "\n", "Sometimes")
    backward = r"exists (2:acquired=1 /\ 2:inner=0 /\ 2:outer=2)"
    for line in (
        "atomic_store_explicit(mutex, 0, memory_order_release)",
        "atomic_compare_exchange_strong_explicit(mutex, expected0, 1, memory_order_acquire, memory_order_relaxed)",
        "atomic_store_explicit(mutex, 2, memory_order_release)",
        "atomic_compare_exchange_strong_explicit(mutex, expected2, 1, memory_order_acquire, memory_order_relaxed)",
    ):
        if model.count(line) != 1:
            raise ValueError(f"ambiguous mutex event: {line}")
        weaker = model.replace(line, re.sub(r"memory_order_(release|acquire)", "memory_order_relaxed", line))
        run(binary, libdir, path, weaker, "Sometimes")
        run(binary, libdir, path, weaker.split("exists (")[0] + backward + "\n", "Never")
    print("guard mutex handoff: stale reads require a broken handoff, and read-read coherence still holds", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--herd", default="herd7", help="herdtools7 executable (tested on 7.58)")
    parser.add_argument("--libdir", help="model directory for an uninstalled build")
    args = parser.parse_args()
    rust = re.sub(r"//[^\n]*|\s+", "", (ROOT / "rust/src/pool.rs").read_text().split("#[cfg(test)]")[0])
    seen = set()
    with tempfile.TemporaryDirectory() as tmp:
        runpy.run_path(str(ROOT / "scripts/check-parallel-once-publish.py"))["check"](args.herd, args.libdir, Path(tmp), run)
        signing_phase(args.herd, args.libdir, Path(tmp))
        cached_publication_join(args.herd, args.libdir, Path(tmp), rust)
        cached_arm64_readback(args.herd, args.libdir, Path(tmp))
        cached_payload_fragments(args.herd, args.libdir, Path(tmp))
        mutex_handoff(args.herd, args.libdir, Path(tmp))
        for name, positive in SUCCESSES.items():
            base = (SUITE / (name + ".litmus")).read_text()
            for event in re.findall(r"atomic_\w+_explicit\([^);]+\)", base):
                if event.startswith(("atomic_store_explicit(job,", "atomic_load_explicit(job,",
                                     "atomic_store_explicit(used", "atomic_load_explicit(used")):
                    if not event.endswith("memory_order_relaxed)"):
                        raise ValueError(f"observation marker provides synchronization: {event}")
                    continue
                [start] = [key for key in BINDINGS if event.startswith(key)]
                site = BINDINGS[start]
                orders = [ORDER[i] for i in re.findall(r"Ordering::(\w+)", site)]
                if site not in rust or orders != re.findall(r"memory_order_(\w+)", event):
                    raise ValueError(f"atomic order differs from production: {event}")
                seen.add(start)
            path = Path(tmp) / (name + ".litmus")
            run(args.herd, args.libdir, path, base, "Never")
            run(args.herd, args.libdir, path, base.split("exists (")[0] + f"exists ({positive})\n", "Sometimes")
            for before, after in MUTANTS[name]:
                if base.count(before) != 1:
                    raise ValueError(f"ambiguous mutant: {before}")
                run(args.herd, args.libdir, path, base.replace(before, after), "Sometimes")
            print(f"{name}: forbidden outcomes excluded, successful path and negative controls witnessed", flush=True)
    if seen != BINDINGS.keys():
        raise ValueError("unexercised production atomic bindings")


if __name__ == "__main__":
    main()
