"""Shared offline build and probe operations."""

import os
import re
import subprocess
from pathlib import Path

from baseline import require

ROOT = Path(__file__).resolve().parents[3]
CLI = ROOT / "target/release/sigil"
DEMO = ROOT / "tools/effects/demo.py"


def command(args, cwd=ROOT, status=0):
    run = subprocess.run(
        args,
        cwd=cwd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=300,
        env={
            **os.environ,
            "SIGIL_Z3_CACHE": "off",
            "LEAN_PATH": str(cwd),
            "CARGO_TARGET_DIR": str(ROOT / "target"),
            "CARGO_NET_OFFLINE": "true",
        },
    )
    require(
        run.returncode == status,
        f"{args[0]} exited {run.returncode}: {run.stdout[-512:]!r}",
    )
    return run.stdout


def library(records, name, features=None):
    choices = [
        item
        for item in records
        if item["reason"] == "compiler-artifact" and item["target"]["name"] == name
    ]
    require(
        len(choices) == 1 and choices[0]["profile"]["opt_level"] == "3",
        "wrong Rust selection",
    )
    item = choices[0]
    if features is not None:
        require(set(item["features"]) == features, "runtime features")
    # Cargo's top-level library alias is shared across feature sets.
    # Use the disambiguated sibling of the selected metadata instead.
    candidates = [Path(k) for k in item["filenames"] if k.endswith(".rmeta")]
    deps = CLI.parent / "deps"
    require(
        len(candidates) == 1
        and candidates[0].parent == deps
        and re.fullmatch(r"lib" + name + r"-[a-f0-9]{16}\.rmeta", candidates[0].name),
        "missing tagged metadata",
    )
    lib = candidates[0].with_suffix(".rlib")
    require(lib.is_file() and not lib.is_symlink(), "missing feature library")
    return lib
