"""Build the isolated broad-program capture against the existing locked libraries."""

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TARGET = ROOT / "target" / "release"
EXE = TARGET / "sigil-broad-capture"


def build(test=False):
    env = dict(os.environ, CARGO_TARGET_DIR=str(TARGET.parent))
    raw = subprocess.check_output(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--release",
            "-p",
            "sigil-compiler",
            "--lib",
            "--features",
            "functional-capture",
            "--message-format=json",
        ],
        cwd=ROOT,
        env=env,
        timeout=1800,
    )
    records = list(map(json.loads, raw.splitlines()))
    args = [
        "rustc",
        "--edition=2024",
        "-Dwarnings",
        "-O",
        "-L",
        f"dependency={TARGET / 'deps'}",
    ]
    for record in records:
        for path in record.get("linked_paths", []):
            args.extend(["-L", path])
    for name in [
        "sigil_compiler",
        "sigil_formal_bridge",
        "serde_json",
        "sha2",
        "wasmparser",
    ]:
        (item,) = [
            x
            for x in records
            if x["reason"] == "compiler-artifact"
            and x["target"]["name"] == name
            and x["profile"]["opt_level"] == "3"
        ]
        if name == "sigil_compiler" and set(item["features"]) != {
            "default",
            "solver",
            "json",
            "functional-capture",
            "z3",
        }:
            raise ValueError("unexpected compiler profile")
        (path,) = [
            Path(p).with_suffix(".rlib")
            for p in item["filenames"]
            if p.endswith(".rmeta")
        ]
        if path.parent != TARGET / "deps" or path.is_symlink() or not path.is_file():
            raise ValueError("selected dependency")
        args.extend(["--extern", f"{name}={path}"])
    if test:
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp) / "decoder-tests"
            subprocess.run(
                [*args, "--test", HERE / "capture.rs", "-o", binary],
                cwd=ROOT,
                env=env,
                check=True,
                timeout=180,
            )
            subprocess.run([binary], cwd=ROOT, env=env, check=True, timeout=90)
        return
    subprocess.run(
        [*args, HERE / "capture.rs", "-o", EXE],
        cwd=ROOT,
        env=env,
        check=True,
        timeout=180,
    )
    print(EXE)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--test", action="store_true", help="test the decoder in isolation"
    )
    build(test=parser.parse_args().test)
