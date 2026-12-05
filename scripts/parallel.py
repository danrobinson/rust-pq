#!/usr/bin/env python3
"""Run independent checks at the same time.

usage: parallel.py [--jobs N] [--frozen DIR]... LOGS < list

Each line of the list is NAME<TAB>COMMAND. The commands run through `sh -c` from the
current directory, at most N at once, starting in the order listed: list the slow
ones first. N is $CHECK_JOBS, or one per processor. A command's output goes to
LOGS/NAME.log. As each command ends this prints its name and how long it took, and
for one that failed the end of its log. Every command runs even after another has
failed. The exit status is 1 if any failed.

--frozen DIR  Fail if a file under DIR was written while the commands ran.
              Lake does not stop two `lake build`s from compiling the same module
              at once, so a caller builds every Lean module first and names its
              build directories here. A command that still had something to
              build is then reported by the files it wrote, every time, instead
              of failing one run in several.
"""
import argparse
import os
import re
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

running = set()
lock = threading.Lock()
stopping = False


def run(name, command, logs):
    start = time.monotonic()
    with open(logs / f"{name}.log", "wb") as log:
        with lock:
            if stopping:
                return name, None, 0.0
            # Its own process group, so that stopping this script stops what it started.
            child = subprocess.Popen(["sh", "-c", command], stdin=subprocess.DEVNULL, stdout=log,
                                     stderr=subprocess.STDOUT, start_new_session=True)
            running.add(child)
        code = child.wait()
        with lock:
            running.discard(child)
    return name, code, time.monotonic() - start


def stop(*_):
    global stopping
    with lock:
        stopping = True
        for child in running:
            try:
                os.killpg(child.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass


def written_since(directories, stamp):
    limit = stamp.stat().st_mtime_ns
    return sorted(str(path) for directory in directories for path in Path(directory).rglob("*")
                  if path.is_file() and path.stat().st_mtime_ns > limit)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("logs", type=Path)
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("CHECK_JOBS") or os.cpu_count() or 1))
    parser.add_argument("--frozen", action="append", default=[], metavar="DIR")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    jobs = []
    for line in sys.stdin.read().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        name, tab, command = line.partition("\t")
        if not tab or not re.fullmatch(r"[A-Za-z0-9._-]+", name) or not command.strip():
            sys.exit(f"parallel.py: expected NAME<TAB>COMMAND, got: {line!r}")
        jobs.append((name, command))
    if len({name for name, _ in jobs}) != len(jobs):
        sys.exit("parallel.py: two commands have the same name")
    args.logs.mkdir(parents=True, exist_ok=True)
    stamp = args.logs / ".started"
    stamp.write_text("")
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    start = time.monotonic()
    failed, work = [], 0.0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for future in as_completed([pool.submit(run, name, command, args.logs) for name, command in jobs]):
            name, code, seconds = future.result()
            work += seconds
            if code is None:
                failed.append(name)
                continue
            print(f"{'ok  ' if code == 0 else 'FAIL'} {seconds:6.0f}s  {name}", flush=True)
            if code:
                failed.append(name)
                tail = (args.logs / f"{name}.log").read_text(errors="replace").splitlines()[-40:]
                print("\n".join("      " + text for text in tail), flush=True)
    if stopping:
        sys.exit("parallel.py: stopped")
    written = written_since(args.frozen, stamp)
    if written:
        print(f"FAIL: {len(written)} files were written under {' '.join(args.frozen)} while the checks ran, "
              "so two checks may have built the same module at once. Build these beforehand:")
        print("\n".join("      " + path for path in written[:20]))
    summary = f"{len(jobs)} checks in {time.monotonic() - start:.0f}s ({work:.0f}s of work, {args.jobs} at once)"
    if failed:
        print(f"FAILED: {' '.join(sorted(failed))} ({summary})")
    else:
        print(f"All passed: {summary}" if not written else summary)
    sys.exit(1 if failed or written else 0)


if __name__ == "__main__":
    main()
