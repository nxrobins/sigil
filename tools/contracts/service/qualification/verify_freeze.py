"""Verify the pre-reveal Stage F sources, dependencies and three commitments."""

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SERVICE = HERE.parent
CONTRACTS = SERVICE.parent
ROOT = CONTRACTS.parents[1]
PACKETS = ("F1.json", "F2.json", "F3.json")


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or indirect input {path.name}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot():
    paths = set()
    for directory in (SERVICE, CONTRACTS / "broad"):
        for path in directory.rglob("*"):
            if (
                HERE in path.parents
                or "__pycache__" in path.parts
                or path.name.startswith(".")
            ):
                continue
            if path.is_file():
                paths.add(path)
    paths.update(
        [
            Path(__file__).resolve(),
            CONTRACTS / "qualification.sha256",
            CONTRACTS / "contract.py",
            CONTRACTS / "guest/wire.py",
            ROOT / "proofs/lean/lean-toolchain",
            ROOT / "proofs/lean/m6-hosts.json",
            ROOT / "proofs/lean/m7-actors.json",
        ]
    )
    return {str(path.relative_to(ROOT)): digest(path) for path in sorted(paths)}


def verify():
    expected = json.loads((HERE / "freeze.json").read_bytes())
    if snapshot() != expected:
        raise ValueError("changed Stage F inputs")
    print(f"Checked {len(expected)} frozen inputs")
    pins = {
        name: sha
        for sha, name in (
            line.split()
            for line in (CONTRACTS / "qualification.sha256").read_text().splitlines()
        )
    }
    for packet in PACKETS:
        if pins[packet] != digest(HERE / packet):
            raise ValueError(f"changed {packet}")
    print("All three Stage F commitments match")


if __name__ == "__main__":
    verify()
