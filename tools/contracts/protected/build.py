"""Build the separate contract launcher against the workspace's locked artifacts."""

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import memory  # noqa: E402

ROOT = HERE.parents[2]
TARGET = ROOT / "target/release"
BIN = TARGET / "protected"


def build(enabled, tests):
    dest = BIN if enabled else TARGET / "protected-disabled"
    dest.mkdir(parents=True, exist_ok=True)
    args = ["rustc", "--edition=2024", "-Dwarnings", "-O", "-Coverflow-checks=yes"]

    def compile_file(source, name, *flags):
        subprocess.run(
            [*args, *flags, HERE / source, "-o", dest / name],
            cwd=ROOT,
            check=True,
            timeout=240,
        )

    if not enabled:
        compile_file("disabled.rs", "sigil-protected")
        return
    result = subprocess.check_output(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--release",
            "-p",
            "sigil-runtime",
            "--lib",
            "--features",
            "functional-pilot",
            "--message-format=json",
        ],
        cwd=ROOT,
        env=dict(os.environ, CARGO_TARGET_DIR=str(TARGET.parent)),
        timeout=2400,
    )
    args.extend(["-L", f"dependency={TARGET / 'deps'}"])
    # The single-use worker starts with an empty environment.
    if os.environ.get("Z3_SYS_Z3_HEADER") and os.uname().sysname == "Linux":
        solver = Path(os.environ["Z3_SYS_Z3_HEADER"]).resolve().parents[1] / "bin"
        if (solver / "libz3.so").is_file():
            args.extend(["-L", str(solver), "-C", f"link-arg=-Wl,-rpath,{solver}"])
    artifacts = []
    for record in map(json.loads, result.splitlines()):
        for link in record.get("linked_paths", []):
            args.extend(["-L", link])
        if (
            record["reason"] == "compiler-artifact"
            and record["profile"]["opt_level"] == "3"
        ):
            artifacts.append(record)
    for name in (
        "sigil_runtime",
        "sigil_compiler",
        "sigil_formal_bridge",
        "sigil_abi",
        "rustix",
        "getrandom",
        "ring",
        "libc",
        "sha2",
        "serde",
        "serde_json",
        "tempfile",
        "wasmparser",
    ):
        version = {"getrandom": "@0.2.17", "wasmparser": "@0.246.2"}.get(name, "")
        (item,) = [
            entry
            for entry in artifacts
            if entry["target"]["name"] == name and entry["package_id"].endswith(version)
        ]
        if name == "sigil_runtime" and set(item["features"]) != {
            "default",
            "functional-pilot",
            "solver",
        }:
            raise ValueError("runtime feature drift")
        if name == "sigil_compiler" and set(item["features"]) != {
            "json",
            "solver",
            "functional-capture",
            "z3",
        }:
            raise ValueError("compiler feature drift")
        (path,) = [Path(f) for f in item["filenames"] if f.endswith(".rlib")]
        if (
            path.parent not in (TARGET, TARGET / "deps")
            or path.is_symlink()
            or not path.is_file()
        ):
            raise ValueError("unexpected dependency")
        args.extend(["--extern", f"{name}={path}"])
    compile_file(
        "lib.rs",
        "libsigil_protected.rlib",
        "--crate-type=rlib",
        "--crate-name=sigil_protected",
    )
    if tests:
        compile_file("lib.rs", "test-library", "--test")
    args.extend(["--extern", f"sigil_protected={dest / 'libsigil_protected.rlib'}"])
    compile_file(
        "lib.rs",
        "sigil-protected-worker",
        "--crate-name=sigil_protected_worker",
        "--cfg",
        "sigil_protected_worker",
        *memory.build(dest, tests),
    )
    compile_file(
        "lib.rs",
        "sigil-protected-floor",
        "--crate-name=sigil_protected_floor",
        "--cfg",
        "sigil_protected_floor",
    )
    (dest / "sigil-protected-floor").chmod(0o700)
    (dest / "sigil-protected-worker").chmod(0o700)
    compile_file("routes/main.rs", "sigil-protected")
    if tests:
        compile_file("routes/main.rs", "test-routes", "--test")
        compile_file("test_client.rs", "test-client")
        compile_file("test_worker.rs", "test-worker")
        for name in ("test-library", "test-routes"):
            subprocess.run(
                [dest / name, "--test-threads=1"], cwd=ROOT, check=True, timeout=180
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--enable", action="store_true")
    parser.add_argument("--test", action="store_true")
    opts = parser.parse_args()
    if opts.test and not opts.enable:
        parser.error("tests require --enable")
    build(opts.enable, opts.test)
