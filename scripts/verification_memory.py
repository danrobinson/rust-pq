"""Run one macOS verification process group at a time and sample its physical footprint."""
import ctypes
import errno
import fcntl
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


class Usage(ctypes.Structure):
    # Darwin sys/resource.h, rusage_info_v0
    _fields_ = [('uuid', ctypes.c_ubyte * 16)] + [
        (field, ctypes.c_uint64) for field in
        ('user', 'system', 'idle_wakeups', 'interrupt_wakeups', 'pageins', 'wired',
         'resident', 'footprint', 'start_time', 'exit_time')
    ]


def group_bytes(lib, group):
    capacity = 32
    while True:
        pids = (ctypes.c_int * capacity)()
        size = ctypes.sizeof(pids)
        count = lib.proc_listpids(2, group, pids, size)  # PROC_PGRP_ONLY
        if count <= 0:
            raise RuntimeError('cannot enumerate verification process group')
        if count < size:
            break
        capacity *= 2
    total = 0
    members = pids[:count // ctypes.sizeof(ctypes.c_int)]
    if group not in members:
        raise RuntimeError('verification group leader missing from memory sample')
    for pid in members:
        usage = Usage()
        if lib.proc_pid_rusage(pid, 0, ctypes.byref(usage)) != 0:
            if ctypes.get_errno() == errno.ESRCH:
                continue
            raise OSError(ctypes.get_errno(), 'cannot measure verification worker')
        total += usage.footprint
    return total


def supervise(command, limit=48_000_000_000):
    # confstr chooses the user's private Darwin temp directory across shells.
    lock = Path(subprocess.check_output(['/usr/bin/getconf', 'DARWIN_USER_TEMP_DIR'], text=True).strip()) / 'formal-sig-verification.lock'
    lib = ctypes.CDLL('/usr/lib/libproc.dylib', use_errno=True)
    with lock.open('a') as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit('Another memory-supervised verification is running.')
        def interrupted(signum, frame):
            raise SystemExit(128 + signum)

        child = subprocess.Popen(command, start_new_session=True, pass_fds=(handle.fileno(),),
                                 env=dict(os.environ, LEAN_NUM_THREADS='2', CARGO_BUILD_JOBS='2',
                                          RAYON_NUM_THREADS='2'))
        handlers = {s: signal.signal(s, interrupted) for s in (signal.SIGTERM, signal.SIGHUP)}
        peak = 0
        try:
            while child.poll() is None:
                try:
                    used = group_bytes(lib, child.pid)
                except (OSError, RuntimeError):
                    if child.poll() is not None:
                        break
                    raise
                peak = max(peak, used)
                if used >= limit:
                    raise SystemExit(f'Verification memory cutoff reached ({used:,} bytes).')
                time.sleep(0.25)
            return child.returncode
        finally:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
            for sig, handler in handlers.items():
                signal.signal(sig, handler)
            print(f'Peak sampled verification footprint {peak / 1e9:.3f} GB', file=sys.stderr)


if __name__ == '__main__':
    sys.exit(supervise(sys.argv[1:]))
