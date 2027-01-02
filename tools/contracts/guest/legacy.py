"""Freshly replay the fixed M1-M4 subjects under the guest evidence boundary.

These certificates predate the general source grammar. Never reinterpret a
diagnostic record as a module or change the old subject to fit that grammar.
"""

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "functional"))
import model
import wasm
from baseline import require

ROOT = Path(__file__).resolve().parents[3]
PROVED = ("echo", "line", "advance")
REFUTED = ("omit", "empty", "stuck", "error", "trap")
TAGS = (
    "name",
    "source",
    "profile",
    "typed",
    "desugared",
    "a0",
    "a1",
    "a2",
    "csir",
    "security",
    "entry",
    "inner",
    "outer",
)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def record(out, result):
    # Only after a successful proof replay. An output directory cannot be
    # supplied as a substitute for that replay on the command line.
    pins = wasm.manifest()
    original = out / "m2"
    images = wasm.extract(original, pins["images"])
    require(
        result["images"] == pins["images"] and result["evidence"] == pins["outputs"],
        "wasm evidence",
    )
    for root, files in (
        (original, model.AUDIT_HASHES),
        (out / "wasm", pins["outputs"]),
    ):
        for name, digest in files.items():
            require(sha((root / name).read_bytes()) == digest, "legacy proof output")
    require(
        set(PROVED + REFUTED) == set(model.SUBJECTS) and PROVED == wasm.WASM,
        "legacy population",
    )
    items = {}
    for name in PROVED + REFUTED:
        diagnostic = name in model.DIAGNOSTICS
        form = "rejected" if diagnostic else "bundle"
        raw = subprocess.check_output(
            [ROOT / "target/release/examples/functional_export", name, form],
            timeout=180,
        )
        require(raw == images[f"{name}.{form}"], "stale legacy subject")
        row = {"verdict": "proved" if name in PROVED else "refuted", "record": sha(raw)}
        if diagnostic:
            row["scope"] = "diagnostic-only"
        else:
            parts = model.fields(raw)
            require(
                parts[4] == parts[5]
                and parts[6] == parts[7]
                and parts[9]
                and parts[11][:2] == bytes([0, 8])
                and not parts[13],
                "legacy linkage",
            )
            row.update(
                scope="fixed-modeled-guest" if name in PROVED else "negative-control",
                sections={key: sha(parts[i]) for i, key in enumerate(TAGS, 1)},
            )
        items[name] = row
    return {
        "version": 1,
        "kind": "legacy-replay",
        "authority": False,
        "pilot_manifest": wasm.MANIFEST_SHA,
        "subjects": items,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    out = parser.parse_args().output.resolve()
    require(Path.cwd() == ROOT and not out.exists(), "fresh workspace output required")
    result = wasm.run(out, 2)
    bundle = record(out, result)
    with (out / "guest-legacy.json").open("x") as f:
        json.dump(bundle, f, sort_keys=True, indent=2)
        f.write("\n")
    print("Replayed three legacy guests and five refutations. No execution authority.")


if __name__ == "__main__":
    main()
