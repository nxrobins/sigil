"""Inspect, prove or fully replay a Stage E offline component. Never runs it."""

import argparse
import hashlib
import json
import os
import platform
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import binary
import contract as c
import derive
import packages

HERE = Path(__file__).resolve().parent
LIMIT = 5 * 1024 * 1024
FILES = (
    "contract.py",
    "guest/wire.py",
    *(
        "broad/" + p
        for p in (
            "capture.rs",
            "build.py",
            "packages.py",
            "binary.py",
            "logic.py",
            "reference.py",
            "machine.py",
            "derive.py",
            "generate.py",
            "Simulation.lean.in",
            "Encoding.lean.in",
            "prove.py",
        )
    ),
)
FIELDS = [
    "source",
    "modules",
    "interfaces",
    "effects",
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
    "wasm",
]


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def tools():
    return dict(
        files={k: c.sha(c.read(c.HERE / k)) for k in FILES},
        cli=digest(packages.CLI),
        observer=digest(packages.OBSERVER),
        lock=digest(c.ROOT / "Cargo.lock"),
        result=digest(c.ROOT / "stdlib/sigil/result.sigil"),
        platform=sys.platform,
        cpu=platform.machine(),
        python=list(sys.version_info[:3]),
        lean=derive.REVISION,
    )


def evidence(path):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as f:
        meta = os.fstat(fd)
        c.need(
            stat.S_ISREG(meta.st_mode) and 0 < meta.st_size <= LIMIT, "evidence file"
        )
        data = f.read(LIMIT + 1)
    c.need(
        len(data) <= LIMIT
        and c.canonical(json.loads(data.decode("ascii"))) + b"\n" == data,
        "evidence framing",
    )
    return data


def ordinary(src, obs):
    with tempfile.TemporaryDirectory() as tmp:
        wd = Path(tmp)
        (wd / "subject.sigil").write_bytes(src)
        r = packages.command(
            wd,
            "check",
            "subject.sigil",
            "--host-profile",
            "ephemeral",
            "--emit-wasm",
            "ordinary.wasm",
        )
        raw = c.read(wd / "ordinary.wasm")
    cert = r["certificate"]
    formal = cert["formal"]
    c.need(
        r["source_name"] == "subject.sigil"
        and obs["source"] == c.sha(src)
        and cert["source_fingerprint"]["hash"] == c.sha(b"\x00subject.sigil\x00" + src)
        and cert["module_names"] == obs["modules"]
        and cert["effects_required"] == obs["effects"]
        and r["fuel_budget"] == obs["fuel_budget"],
        "ordinary source, effect or budget mismatch",
    )
    c.need(
        cert["schema_version"] == formal["model_version"] == 9
        and formal["checked_releases"] == 0
        and r["solver_verified"] is True
        and cert["capability"]["solver_verified"] is True
        and r["entry_caps"] in (None, [])
        and formal["checker_source_fingerprint"] == obs["checker"]
        and formal["lean_toolchain"] == obs["lean"]
        and formal["csir_fingerprint"] == c.sha(bytes.fromhex(obs["csir"])),
        "ordinary v9 mismatch",
    )
    c.need(
        cert["wasm_outer_fingerprint"] is None
        and r["wasm_outer_bytes"] is None
        and cert["wasm_inner_fingerprint"]["hash"] == c.sha(raw)
        and r["wasm_inner_bytes"] == len(raw)
        and raw.hex() == obs["inner"],
        "ordinary guest mismatch",
    )
    return raw


def generate(spec, hints, obs, i):
    # Do not let expression expansion consume an unbounded amount of CPU
    # or hold up replay. Only fixed local code can generate a proof.
    data = c.canonical([spec, hints, obs["wasm"], i, obs["inner"]])
    with tempfile.TemporaryFile() as out:
        result = subprocess.run(
            [sys.executable, "-ISB", HERE / "generate.py"],
            cwd=c.ROOT,
            input=data,
            stdout=out,
            stderr=subprocess.DEVNULL,
            timeout=30,
        )
        out.seek(0)
        payload = out.read(LIMIT + 1)
    c.need(len(payload) <= LIMIT, "generator output limit")
    if result.returncode == 2:
        raise c.Refused("unsupported: " + payload[:128].decode("ascii"))
    c.need(result.returncode == 0, "generator failure or resource limit")
    script, report = json.loads(payload)
    return script.encode(), report


def process(a):
    snapshot = tools()
    if a.package:
        doc = packages.load(a.program)
        src, binding = packages.check(doc)
        c.need(a.entry == packages.ENTRY, "package entry")
    else:
        src = c.read(a.program)
        binding = None
    obs = packages.observe(src)
    c.exact(obs, FIELDS)
    if binding is not None:
        packages.match(binding, obs)
    index = binary.check(obs, a.entry)
    raw = ordinary(src, obs)
    if a.wasm:
        c.need(c.read(a.wasm) == raw, "supplied guest mismatch")
    if a.inspect:
        return c.canonical(dict(entry=index, wasm=obs["wasm"], authority=False))
    spec = c.decode(c.read(a.contract))
    hints = c.decode(c.read(a.hints))
    c.need((a.entry == packages.ENTRY) == (spec["abi"] == "tool"), "entry ABI")
    review = dict(
        version=1,
        entry=a.entry,
        source=c.sha(src),
        guest=c.sha(raw),
        contract=c.sha(c.canonical(spec)),
        hints=c.sha(c.canonical(hints)),
        package=c.sha(c.canonical(doc)) if a.package else "none",
    )
    if a.propose:
        return c.canonical(review)
    c.need(
        a.review and c.canonical(c.decode(c.read(a.review))) == c.canonical(review),
        "review mismatch",
    )
    statement, stats = generate(spec, hints, obs, index)
    if a.statement:
        return statement.rstrip(b"\n")
    axioms = derive.check(statement)
    c.need(snapshot == tools(), "checker changed during verification")
    payload = dict(
        version=1,
        scope="conditional-guest-paths",
        authority=False,
        tools=snapshot,
        package=binding,
        capture=obs,
        review=review,
        proof=c.sha(statement),
        proof_bytes=len(statement),
        summary=stats,
        axioms=axioms,
    )
    bundle = dict(payload=payload, sha256=c.sha(c.canonical(payload)))
    wire = c.canonical(bundle)
    c.need(len(wire) < LIMIT, "evidence limit")
    if a.evidence:
        c.need(evidence(a.evidence) == wire + b"\n", "stale or invalid evidence")
    if a.emit:
        return wire
    return c.canonical(
        {
            k: payload[k]
            for k in (
                "scope",
                "authority",
                "review",
                "proof",
                "proof_bytes",
                "summary",
                "axioms",
            )
        }
    )


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("program", type=Path)
    for name in ("contract", "hints", "review"):
        p.add_argument(name, type=Path, nargs="?")
    p.add_argument("--entry", required=True)
    p.add_argument("--package", action="store_true")
    p.add_argument("--wasm", type=Path)
    mode = p.add_mutually_exclusive_group()
    for name in ("inspect", "propose", "statement", "emit"):
        mode.add_argument("--" + name, action="store_true")
    mode.add_argument("--evidence", type=Path)
    a = p.parse_args()
    c.need(
        (a.inspect and not (a.contract or a.hints or a.review))
        or (not a.inspect and a.contract and a.hints and bool(a.review) != a.propose),
        "input selection",
    )
    sys.stdout.buffer.write(process(a) + b"\n")


if __name__ == "__main__":
    try:
        main()
    except c.Refused as exc:
        sys.exit("Refused: " + str(exc))
    except subprocess.TimeoutExpired:
        sys.exit("Refused: timeout")
    except packages.FAILURES:
        sys.exit("Refused: invalid input or compiler failure")
