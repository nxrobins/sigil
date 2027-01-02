"""Measure the actual Linux worker's kernel limits before sending any source."""

import hashlib
import os
import platform
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[2] / "target/release/protected/sigil-protected-worker"
SOURCE = HERE.parent / "guest/qualification/D1.source"
# Stable v9 certificate for the same D1 source and ephemeral host on both platforms.
D1 = b"ccfdfba0d9f98a880edd44060727bde07eb0c205f348f56df1265165b79d2f12"
CAPS = {"CORE": 0, "FSIZE": 0, "CPU": 8, "NOFILE": 64}


def observe(address_space, start_smaller):
    # Set only a *lower* inherited soft limit for the second control. The worker
    # must reduce the hard limit to the same value, even when the parent did not.
    def inherit_smaller():
        _, hard = resource.getrlimit(resource.RLIMIT_AS)
        resource.setrlimit(resource.RLIMIT_AS, (address_space, hard))

    caps = dict(CAPS, AS=address_space)
    expected = {name: (cap, cap) for name, cap in caps.items()}
    with tempfile.TemporaryDirectory() as directory:
        deadline = time.monotonic() + 10
        with subprocess.Popen(
            [WORKER, "--describe"],
            cwd=directory,
            env={"RAYON_NUM_THREADS": "1"},
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            preexec_fn=inherit_smaller if start_smaller else None,
        ) as proc:
            try:
                # Keep stdin open and empty. The worker installs its limits and then
                # waits for source. Require every soft and hard limit on that PID.
                while proc.poll() is None and time.monotonic() < deadline:
                    actual = {
                        name: resource.prlimit(
                            proc.pid, getattr(resource, "RLIMIT_" + name)
                        )
                        for name in caps
                    }
                    if actual == expected:
                        break
                    time.sleep(0.005)
                else:
                    raise ValueError(
                        f"worker missing required kernel limits {expected}"
                    )
                if not WORKER.samefile(f"/proc/{proc.pid}/exe"):
                    raise ValueError("wrong process image")
                result, error = proc.communicate(
                    SOURCE.read_bytes(), timeout=deadline - time.monotonic()
                )
                if proc.returncode or error or result != D1:
                    raise ValueError("limited worker did not reproduce D1")
                print("Linux worker", actual, "D1", result.decode())
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()


def main():
    if (
        sys.platform != "linux"
        or platform.machine() != "x86_64"
        or not os.confstr("CS_GNU_LIBC_VERSION").startswith("glibc ")
    ):
        raise ValueError("Linux x86_64 GNU worker required")
    if WORKER.is_symlink() or not WORKER.is_file():
        raise ValueError("missing worker")
    with WORKER.open("rb") as f:
        print(
            "Linux x86_64 GNU worker SHA256",
            hashlib.file_digest(f, "sha256").hexdigest(),
        )
    if any(
        n != resource.RLIM_INFINITY and n < 16 << 30
        for n in resource.getrlimit(resource.RLIMIT_AS)
    ):
        raise ValueError("cannot observe full address-space ceiling on this host")
    observe(16 << 30, False)
    observe(8 << 30, True)


if __name__ == "__main__":
    main()
