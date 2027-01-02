"""Recompute the frozen verifier and development fixtures on either checkout."""

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parent
CONTRACTS = BROAD.parent
PACKETS = ("R2.json", "R4.json", "R5.json", "R6.json")


def fingerprint(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or indirect input {path.name}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot():
    original = json.loads((BROAD / "qualification/freeze.json").read_bytes())["files"]
    paths = {CONTRACTS / k for k in original}
    if len(paths) != 14 or any(
        fingerprint(CONTRACTS / k) != v for k, v in original.items()
    ):
        raise ValueError("original Stage E verifier changed")
    for name in ("component", "observation", "stream", "qualification"):
        paths.update(
            p
            for p in (BROAD / name).rglob("*")
            if p.is_file()
            and "__pycache__" not in p.parts
            and not p.name.startswith(".")
            and p.suffix in (".in", ".source", ".py", ".json", ".rs", ".md")
        )
    paths.update(
        [
            BROAD / "requalification.sha256",
            CONTRACTS / "qualification.sha256",
            Path(__file__),
        ]
    )
    return {str(p.relative_to(CONTRACTS)): fingerprint(p) for p in sorted(paths)}


def check():
    fixed = json.loads((HERE / "freeze.json").read_bytes())
    if snapshot() != fixed:
        raise ValueError("Stage E verifier, binding or development fixture changed")
    print(
        f"Recomputed {len(fixed)} frozen files, including all original verifier pins."
    )


def opened():
    actual = [f"{fingerprint(HERE / k)}  {k}" for k in PACKETS]
    if (BROAD / "requalification.sha256").read_text() != "\n".join(actual) + "\n":
        raise ValueError("replacement commitment mismatch")
    for k in PACKETS:
        if json.loads((HERE / k).read_bytes())["id"] != Path(k).stem:
            raise ValueError("replacement identity")
    print("All four packet commitments match.")


if __name__ == "__main__":
    check()
    opened()
