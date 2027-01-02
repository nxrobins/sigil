"""Review, prove and replay offline Public slice components. Never executes a guest."""

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import prove  # noqa: E402
from prove import binary, c, derive, packages  # noqa: E402


def tools():
    return dict(
        prove.tools(),
        component={
            k: c.sha(c.read(HERE / k))
            for k in ("check.py", "render.py", "region.py", "Trace.lean.in")
        },
    )


def generate(spec, hints, obs, index):
    data = c.canonical([spec, hints, obs["wasm"], index, obs["inner"]])
    with tempfile.TemporaryFile() as out:
        r = subprocess.run(
            [sys.executable, "-ISB", HERE / "render.py"],
            input=data,
            cwd=c.ROOT,
            stdout=out,
            stderr=subprocess.DEVNULL,
            timeout=30,
        )
        out.seek(0)
        payload = out.read(prove.LIMIT + 1)
    c.need(len(payload) <= prove.LIMIT, "generator output limit")
    if r.returncode == 2:
        raise c.Refused("unsupported: " + payload[:128].decode("ascii"))
    c.need(r.returncode == 0, "generator failure or resource limit")
    script, stats = json.loads(payload)
    return script.encode(), stats


def process(a):
    snapshot = tools()
    src = c.read(a.source)
    spec, hints = (c.decode(c.read(p)) for p in (a.contract, a.hints))
    obs = packages.observe(src)
    c.exact(obs, prove.FIELDS)
    c.need(
        a.entry != packages.ENTRY and not a.entry.endswith("__tool_main"),
        "component entry only",
    )
    index = binary.check(obs, a.entry)
    raw = prove.ordinary(src, obs)
    review = dict(
        version=1,
        entry=a.entry,
        source=c.sha(src),
        guest=c.sha(raw),
        contract=c.sha(c.canonical(spec)),
        hints=c.sha(c.canonical(hints)),
    )
    if a.propose:
        return c.canonical(review)
    c.need(c.decode(c.read(a.review)) == review, "review mismatch")
    statement, summary = generate(spec, hints, obs, index)
    if a.statement:
        return statement.rstrip(b"\n")
    axioms = derive.check(statement)
    c.need(snapshot == tools(), "checker changed during verification")
    data = dict(
        version=1,
        scope="conditional-component",
        authority=False,
        tools=snapshot,
        capture=obs,
        review=review,
        proof=c.sha(statement),
        proof_bytes=len(statement),
        summary=summary,
        axioms=axioms,
    )
    wire = c.canonical(dict(payload=data, sha256=c.sha(c.canonical(data))))
    c.need(len(wire) < prove.LIMIT, "evidence limit")
    if a.evidence:
        c.need(prove.evidence(a.evidence) == wire + b"\n", "stale or invalid evidence")
    if a.emit:
        return wire
    return c.canonical({k: v for k, v in data.items() if k not in ("tools", "capture")})


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("source", "contract", "hints"):
        p.add_argument(name, type=Path)
    p.add_argument("review", nargs="?", type=Path)
    p.add_argument("--entry", required=True)
    mode = p.add_mutually_exclusive_group()
    for name in ("propose", "statement", "emit", "evidence"):
        mode.add_argument(
            "--" + name,
            **({"type": Path} if name == "evidence" else {"action": "store_true"}),
        )
    a = p.parse_args()
    c.need(bool(a.review) != a.propose, "review required except for proposal")
    sys.stdout.buffer.write(process(a) + b"\n")


if __name__ == "__main__":
    try:
        main()
    except c.Refused as e:
        sys.exit("Refused: " + str(e))
    except subprocess.TimeoutExpired:
        sys.exit("Refused: timeout")
    except packages.FAILURES:
        sys.exit("Refused: invalid input or compiler failure")
