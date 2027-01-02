"""Construct an unsigned, deployment-specific proposal. Never reads a signing key."""

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import contract as c  # noqa: E402

BIN = c.ROOT / "target/release/protected"
MAGIC = b"SIGIL-PROTECTED-SCAN\x02"
TARGETS = {
    ("darwin", "arm64"): "darwin-arm64-jetsam512",
    ("linux", "x86_64"): "linux-x86_64-address-space",
}


def domain(operator, floor_key):
    return c.sha(
        b"SIGIL-FLOOR-DOMAIN\x01" + bytes.fromhex(operator) + bytes.fromhex(floor_key)
    )


def approval(cfg, raw):
    return (
        MAGIC
        + bytes.fromhex(cfg["domain"])
        + bytes.fromhex(cfg["floor_key"])
        + cfg["minimum"].to_bytes(8, "big")
        + cfg["generation"].to_bytes(8, "big")
        + hashlib.sha256(raw).digest()
    )


def fingerprint(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def parser():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for field in ("program", "spec", "source", "review", "deployment", "state"):
        p.add_argument(field, type=Path)
    p.add_argument(
        "--invariant", required=True, choices=("count", "bytes", "sum", "signedSum")
    )
    p.add_argument(
        "--route", required=True, choices=("library", "forge", "mcp", "serve")
    )
    p.add_argument("--floor", type=Path, required=True)
    for name in ("key", "domain", "floor-key"):
        p.add_argument("--" + name, required=True)
    for name in ("generation", "minimum", "limit", "low", "high", "budget"):
        p.add_argument("--" + name, required=True, type=int)
    p.add_argument("--launcher", type=Path, default=BIN / "sigil-protected")
    return p


def prepare(a):
    for value in (a.key, a.domain, a.floor_key):
        c.need(
            len(value) == 64
            and bytes.fromhex(value).hex() == value
            and int(value, 16) > 0,
            "identifier",
        )
    c.need(
        0 <= a.minimum < a.generation < 2**64
        and 0 < a.limit <= 4096
        and 0 <= a.low <= a.high <= 255
        and 0 < a.budget <= 4097,
        "deployment bounds",
    )
    c.need(
        a.domain == domain(a.key, a.floor_key)
        and a.floor.name == "floor"
        and len(os.fsencode(a.floor.resolve().parent)) <= 72,
        "witness identity or path",
    )
    target = TARGETS[sys.platform, platform.machine()]
    deployment = a.deployment.resolve()
    state = a.state.resolve()
    deployment.mkdir(mode=0o700)
    release = deployment / "release"
    staging = deployment / "staging"
    for d in (release, staging):
        d.mkdir(mode=0o700)
    worker = BIN / "sigil-protected-worker"
    python = Path(sys.executable).resolve(strict=True)
    lean = Path(
        subprocess.check_output(
            ["elan", "which", "lean"], cwd=c.ROOT / "proofs/lean", timeout=15, text=True
        ).strip()
    ).resolve(strict=True)
    # Use the same pinned solver distribution as the compiler build.
    solver = (
        Path(os.environ["Z3_SYS_Z3_HEADER"]).resolve(strict=True).parents[1]
        / ("bin/libz3.so" if sys.platform == "linux" else "lib/libz3.dylib")
    ).resolve(strict=True)
    pins = {}
    files = []
    for k, name in (
        ("program", "program.json"),
        ("spec", "spec.json"),
        ("source", "subject.sigil"),
        ("review", "review.json"),
    ):
        raw = c.read(getattr(a, k))
        c.need(len(raw) <= (4096 if k == "spec" else 65536), "artifact size")
        pins[k] = c.sha(raw)
        files.append(release / name)
        files[-1].write_bytes(raw)
    report = subprocess.check_output(
        [
            python,
            "-ISB",
            HERE.parent / "guest/prove.py",
            *files,
            "--invariant",
            a.invariant,
            "--emit",
        ],
        cwd=c.ROOT,
        env=dict(os.environ, SIGIL_Z3_CACHE="off"),
        timeout=180,
    )
    c.need(0 < len(report) <= 512 * 1024, "proof size")
    payload = json.loads(report)["payload"]
    binding = payload["header"]["binding"]
    (release / "proof.json").write_bytes(report)
    cert = subprocess.check_output(
        [worker, "--describe"],
        input=files[2].read_bytes(),
        timeout=10,
        env=dict(os.environ, SIGIL_Z3_CACHE="off"),
    ).decode("ascii")
    cfg = dict(
        profile="signed-public-scan-v2",
        label="Public",
        host="9e91afc1add69d84af577110ccc02c50f661e81887df977c386c959761b7743b",
        entry="tool__tool_main",
        target=target,
        route=a.route,
        key=a.key,
        domain=a.domain,
        floor=str(a.floor.resolve()),
        floor_key=a.floor_key,
        generation=a.generation,
        minimum=a.minimum,
        limit=a.limit,
        low=a.low,
        high=a.high,
        budget=a.budget,
        anchor=str(state / "anchor/state"),
        ledger=str(state / "ledger/state"),
        staging=str(staging),
        root=str(c.ROOT),
        release=str(release),
        worker=str(worker),
        python=str(python),
        lean=str(lean),
        solver=str(solver),
        solver_sha256=fingerprint(solver),
        model_sha256=fingerprint(HERE / "Admission.lean.in"),
        python_sha256=fingerprint(python),
        lean_sha256=fingerprint(lean),
        worker_sha256=fingerprint(worker),
        launcher_sha256=fingerprint(a.launcher),
        observer_sha256=fingerprint(BIN.parent / "sigil-contract-capture"),
        cli_sha256=fingerprint(BIN.parent / "sigil"),
        report=c.sha(report),
        theorem=payload["theorem"],
        certificate=cert,
        wasm=binding["inner"],
        csir=binding["csir"],
        checker=binding["security_checker"],
        invariant=a.invariant,
        **pins,
    )
    raw = c.canonical(cfg) + b"\n"
    c.need(len(raw) <= 16384, "descriptor size")
    (deployment / "config.json").write_bytes(raw)
    (deployment / "approval.message").write_bytes(approval(cfg, raw))
    return cfg


if __name__ == "__main__":
    os.umask(0o077)
    prepare(parser().parse_args())
