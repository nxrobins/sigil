"""External deadline and publication boundary for the trusted POSIX replay.

Only endpoint.py publishes a research report. The worker has one anonymous
result file, never inherited by Cargo, Lean or the compiler examples.
"""

import json
import os
import resource
import signal
import stat
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

WALL_SECONDS = 3000
CPU_SECONDS = 2400
MAX_FILE = 1 << 30
MAX_RESULT = 16 << 10
MAX_EVIDENCE = 8 << 20


def bounded(path, limit=MAX_EVIDENCE):
    """Read a regular file in the supervisor's private output directory."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb", buffering=0) as f:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
            raise ValueError(f"invalid replay file {path.name}")
        data = f.read(limit + 1)
        if len(data) != info.st_size:
            raise ValueError(f"changed replay file {path.name}")
        return data


def encode(value):
    return json.dumps(
        value, allow_nan=False, sort_keys=True, separators=(",", ":")
    ).encode()


def receive(fd):
    size = os.fstat(fd).st_size
    if not 0 < size <= MAX_RESULT:
        raise ValueError("invalid worker response size")
    raw = os.pread(fd, size + 1, 0)
    value = json.loads(raw)
    if len(raw) != size or encode(value) != raw:
        raise ValueError("noncanonical worker response")
    return value


@contextmanager
def deadline(seconds):
    """Defer cancellation until the isolated group can be safely cleaned up."""
    end = time.monotonic() + seconds
    cancelled = None

    def cancel(signum, _frame):
        nonlocal cancelled
        cancelled = signum

    def check():
        if cancelled is not None:
            raise InterruptedError(f"replay interrupted by signal {cancelled}")
        if time.monotonic() >= end:
            raise TimeoutError("replay deadline exceeded")

    previous = {}
    try:
        for sig in (signal.SIGHUP, signal.SIGTERM, signal.SIGINT):
            previous[sig] = signal.signal(sig, cancel)
        yield check
    finally:
        for sig, action in previous.items():
            signal.signal(sig, action)


def supervise(command, check, root):
    # This single-threaded supervisor has one child. Hold the leader's PID
    # until group cleanup so it cannot be reused for an unrelated process.
    # SIGCHLD wakes the loop without reaping, including on older macOS Python.
    changed = False

    def notify(_sig, _frame):
        nonlocal changed
        changed = True

    with tempfile.TemporaryFile(dir=root) as result:
        fd = result.fileno()
        check()
        previous = signal.signal(signal.SIGCHLD, notify)
        try:
            worker = subprocess.Popen(
                [*command, str(fd)],
                stdin=subprocess.DEVNULL,
                pass_fds=(fd,),
                start_new_session=True,
            )
            try:
                while not changed:
                    check()
                    time.sleep(0.05)
                check()
            finally:
                try:
                    os.killpg(worker.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                except PermissionError:
                    # Darwin reports EPERM for a group containing only the
                    # exited leader. Still require a normal zero exit below.
                    if sys.platform != "darwin" or not changed:
                        raise
                finally:
                    status = worker.wait(timeout=5)
        finally:
            signal.signal(signal.SIGCHLD, previous)
        check()
        if status != 0:
            raise RuntimeError(f"replay worker failed ({status})")
        return receive(fd)


def publish(root, data, check):
    """Only complete, validated output may acquire the final name."""
    with tempfile.NamedTemporaryFile(dir=root) as f:
        f.write(json.dumps(data, allow_nan=False, indent=2).encode() + b"\n")
        f.flush()
        os.fsync(f.fileno())
        # This final successful check commits the decision. A cancellation
        # arriving during the atomic link cannot revoke a completed check.
        check()
        os.link(f.name, root / "report.json")


def worker(root, fd):
    os.set_inheritable(fd, False)
    for key, ceiling in (
        (resource.RLIMIT_CPU, CPU_SECONDS),
        (resource.RLIMIT_FSIZE, MAX_FILE),
        (resource.RLIMIT_CORE, 0),
    ):
        soft, hard = resource.getrlimit(key)
        limit = min(n for n in (soft, hard, ceiling) if n != resource.RLIM_INFINITY)
        resource.setrlimit(key, (limit, limit))

    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import endpoint as model

    raw = encode(model.replay(root))
    if len(raw) > MAX_RESULT or os.write(fd, raw) != len(raw):
        raise ValueError("incomplete replay result")


if __name__ == "__main__":
    worker(Path(sys.argv[1]), int(sys.argv[2]))
