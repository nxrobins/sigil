"""Prove or replay an inert SIGIL guest translation. No input is a launch request."""

import argparse
import hashlib
import json
import os
import platform
import stat
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import build
import contract as c
import front
import proof
import slices
import wire

LIMIT = 5 * 1024 * 1024
FILES = (
    "contract.py",
    "verify.py",
    "Kernel.lean",
    "guest/build.py",
    "guest/capture.rs",
    "guest/front.py",
    "guest/wire.py",
    "guest/proof.py",
    "guest/Guest.lean.in",
    "guest/prove.py",
    "guest/slices.py",
)
FIELDS = (
    "source",
    "typed",
    "desugared",
    "a0",
    "a1",
    "a2",
    "inner",
    "outer",
    "csir",
    "checker",
    "lean",
    "fuel_budget",
)


def fingerprint(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def tools(cli):
    return {
        "ordinary": fingerprint(cli),
        "observer": fingerprint(build.EXE),
        "sources": {name: c.sha(c.read(c.HERE / name)) for name in FILES},
        "lean": proof.LEAN_REVISION,
        "cargo_lock": fingerprint(c.ROOT / "Cargo.lock"),
        "observer_features": ["default", "functional-capture", "json", "solver", "z3"],
        "system": sys.platform,
        "architecture": platform.machine(),
        "python": list(sys.version_info[:3]),
    }


def read_evidence(path):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as f:
        info = os.fstat(fd)
        c.need(
            stat.S_ISREG(info.st_mode) and 0 < info.st_size <= LIMIT,
            "evidence file or size",
        )
        raw = f.read(LIMIT + 1)
    c.need(len(raw) <= LIMIT, "evidence size")
    result = json.loads(raw.decode("ascii"))
    c.need(c.canonical(result) + b"\n" == raw, "noncanonical evidence")
    return result


def collect(source):
    proc = subprocess.run(
        [build.EXE], cwd=c.ROOT, input=source, capture_output=True, timeout=45
    )
    c.need(
        proc.returncode == 0 and 0 < len(proc.stdout) <= 4 * 1024 * 1024,
        "ordinary capture refused",
    )
    obs = json.loads(proc.stdout)
    c.exact(obs, FIELDS)
    return obs


def validate(p, obs, binding):
    c.exact(obs, FIELDS)
    front.validate(p, obs)
    c.need(
        obs["lean"] == "leanprover/lean4:v4.32.0-rc1"
        and obs["checker"] == binding["security_checker"]
        and c.sha(bytes.fromhex(obs["csir"])) == binding["csir"],
        "linked v9 mismatch",
    )
    images = wire.decode(p, obs)
    c.need(c.sha(images[-1]["module"]) == binding["inner"], "ordinary module mismatch")
    return images


def header(p, binding, inputs, inv):
    return dict(
        kind="sigil-guest",
        version=1,
        authority=False,
        scope="modeled-wasm",
        entry=dict(
            export="tool__" + p["entry"],
            index=8 + len(p["helpers"]),
            module="tool",
            abi="i64" if p["kind"] == "scalar" else p["output"],
        ),
        host=dict(
            identity="sigil-ephemeral-solver",
            revision=1,
            profile=wire.PROFILE.hex(),
            grants=[],
            page_bytes=65536,
            cooperative="unit-before-direct-call-and-loop-branch",
            engine="conditional-finite-model",
            ring="inner",
            outer=False,
        ),
        binding=binding,
        checker=inputs,
        invariant=inv,
    )


def envelope(head, obs, theorem, audit):
    payload = dict(header=head, capture=obs, theorem=theorem, axioms=audit)
    return dict(payload=payload, sha256=c.sha(c.canonical(payload)))


def validate_inputs(bundle, head, p, fresh):
    """Check the input transitions. Only process() also verifies the proof."""
    c.exact(bundle, ("payload", "sha256"))
    payload = bundle["payload"]
    c.exact(payload, ("header", "capture", "theorem", "axioms"))
    c.need(bundle["sha256"] == c.sha(c.canonical(payload)), "evidence checksum")
    front.same(payload["header"], head, "entry, policy or checker mismatch")
    # Check transition semantics first. A valid transport digest is never a proof.
    validate(p, payload["capture"], head["binding"])
    front.same(payload["capture"], fresh, "changed observation")


def process(args):
    inputs = tools(args.cli)
    s, p, binding = slices.load_files(args)
    src = slices.render(p)
    fresh = collect(src)
    images = validate(p, fresh, binding)
    head = header(p, binding, inputs, args.invariant)
    if args.wasm is not None:
        c.need(c.read(args.wasm) == images[-1]["module"], "submitted guest differs")
    bundle = None
    if args.evidence is not None:
        bundle = read_evidence(args.evidence)
        validate_inputs(bundle, head, p, fresh)
    # Generate Lean exclusively from locally reconstructed, closed terms.
    program = proof.script(s, p, images, args.invariant)
    if args.statement:
        return dict(authority=False, scope="inspection-only", script=program.decode())
    audit = proof.check(program)
    c.need(inputs == tools(args.cli), "tool identity changed")
    result = envelope(head, fresh, c.sha(program), audit)
    c.need(len(c.canonical(result)) < LIMIT, "evidence limit")
    if bundle is not None:
        front.same(result, bundle, "guest proof identity")
    if args.emit:
        return result
    return dict(
        authority=False,
        scope=head["scope"],
        entry=head["entry"],
        cooperative_fuel="all budgets",
        binding=binding,
        axioms=audit,
        theorem=c.sha(program),
        evidence=result["sha256"],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("program", "spec", "source", "review"):
        parser.add_argument(key, type=Path)
    parser.add_argument(
        "--invariant", choices=("count", "bytes", "sum", "signedSum"), default="count"
    )
    parser.add_argument("--wasm", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--emit", action="store_true")
    group.add_argument("--statement", action="store_true")
    group.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    args.cli = c.ROOT / "target/release/sigil"
    os.environ["SIGIL_Z3_CACHE_VERIFY"] = "always"
    try:
        print(c.canonical(process(args)).decode())
    except c.Refused as exc:
        raise SystemExit(str(exc)) from None
    except subprocess.TimeoutExpired:
        raise SystemExit("unverified (timeout)") from None
    except (
        KeyError,
        IndexError,
        TypeError,
        ValueError,
        RecursionError,
        OverflowError,
        OSError,
        subprocess.SubprocessError,
    ):
        raise SystemExit(
            "unverified (unsupported or invalid evidence, unavailable checker or exhausted resource)"
        ) from None


if __name__ == "__main__":
    main()
