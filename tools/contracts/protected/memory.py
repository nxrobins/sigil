"""Build and qualify the Darwin worker's separate kernel-limit bridge."""

import hashlib
import platform
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def probe(test, mode, code, expected, env):
    proc = subprocess.run(
        [test, mode], env=env, capture_output=True, timeout=10, input=b""
    )
    if proc.returncode != code or proc.stdout != expected or proc.stderr:
        raise ValueError(f"Darwin footprint check {mode} failed: {proc!r}")
    print("Darwin footprint", mode, proc.returncode, expected.decode().strip())


def build(dest, tests):
    if sys.platform == "linux":
        return []
    if sys.platform != "darwin" or platform.machine() != "arm64":
        raise ValueError("unsupported worker platform")
    cc = ["/usr/bin/clang", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]
    obj = dest / "memory.o"
    lib = dest / "libsigil_darwin_memory.rlib"
    subprocess.run([*cc, "-c", HERE / "memory.c", "-o", obj], check=True, timeout=60)
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "--crate-type=rlib",
            "--crate-name=sigil_darwin_memory",
            "-Dwarnings",
            "-O",
            HERE / "memory.rs",
            "-o",
            lib,
        ],
        check=True,
        timeout=60,
    )
    if tests:
        test = dest / "test-memory"
        subprocess.run(
            [*cc, HERE / "memory_test.c", "-o", test], check=True, timeout=60
        )
        # The supervisor owns one PID and one process group until it reaps
        # the child. Re-exec must preserve both, including on timeout.
        with subprocess.Popen(
            [test, "worker"],
            env={},
            start_new_session=True,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        ) as child:
            try:
                out, err = child.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
                raise
            if (
                child.returncode
                or err
                or out != f"{child.pid} {child.pid} 512\n".encode()
            ):
                raise ValueError("Darwin worker footprint or process identity")
            print("Darwin worker retained PID and group with 512 MiB footprint")
        for mode, code, expected, env in [
            ("mismatch", 0, b"", {}),
            ("worker", 3, b"", {"SIGIL_G_FOOTPRINT_REEXEC": "1"}),
            ("smaller", 0, b"", {}),
            ("higher", 0, b"enforced 64 MiB\n", {}),
            ("lower", -signal.SIGKILL, b"enforced 32 MiB\n", {}),
        ]:
            probe(test, mode, code, expected, env)
    return ["--extern", f"sigil_darwin_memory={lib}", "-C", f"link-arg={obj}"]


if __name__ == "__main__":
    # Run explicitly on a disposable host with room for one 528 MiB child.
    if sys.argv[1:] != ["--qualify"] or sys.platform != "darwin":
        raise SystemExit("expected --qualify on Apple Silicon macOS")
    print(platform.platform(), "kernel", platform.release())
    print("memory.c", hashlib.sha256((HERE / "memory.c").read_bytes()).hexdigest())
    with tempfile.TemporaryDirectory() as folder:
        dest = Path(folder).resolve()
        build(dest, True)
        print("Darwin worker qualification with matched 528 MiB allocation")
        probe(dest / "test-memory", "control", 0, b"enforced 544 MiB\n", {})
        probe(
            dest / "test-memory",
            "production",
            -signal.SIGKILL,
            b"enforced 512 MiB\n",
            {},
        )
