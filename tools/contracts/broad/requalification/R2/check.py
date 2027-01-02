"""R2 dispatch, fresh operational and observation proofs plus no-grant controls."""

import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parents[1]
OBS = BROAD / "observation"
BASE = BROAD / "qualification/stability"
sys.path.insert(0, str(OBS))
import observe  # noqa: E402
from observe import ROOT, c  # noqa: E402

sys.path.insert(0, str(ROOT / "tools/functional"))
from pilot import invoke  # noqa: E402

ORDER = (3, 4, 2, 5, 1, 6, 0, 7)
MUTANTS = {
    "wrong": ([(4, 1), (2, 3)], [(2, 3), (4, 1)]),
    "boundary": ([(7, 255), (7, 0)], [(7, 0), (7, 255)]),
}


def reference(rows):
    return [row for lane in ORDER for row in rows if row[0] == lane]


def wire(rows):
    return b"".join(bytes(pair) for pair in rows).hex()


def cases():
    yield []
    yield [(2, 3), (4, 1), (3, 9), (2, 1)]
    yield [(7, 255), (7, 0), (0, 4), (0, 4)]
    yield [(6, 2), (1, 0), (5, 0), (4, 255)]
    yield [(k, 0) for k in reversed(ORDER)]
    for rows, _ in MUTANTS.values():
        yield rows
    for k in range(8):
        yield [(k, 255)] * 256
    for n in (1, 7, 8, 9, 63, 127, 128, 254, 255, 256):
        yield [((i * 3 + i // 8) % 8, (i * 193 + n) % 256) for i in range(n)]


def runtime(name):
    with tempfile.TemporaryDirectory() as tmp:
        src = HERE / f"{name}.source"
        cli = ROOT / "target/release/sigil"
        cert = Path(tmp) / "ordinary.json"
        check = invoke(cli, "check", src, cert)
        c.need(
            check["solver_verified"] is True and check["entry_caps"] == [],
            "ordinary v9",
        )
        vectors = list(cases())
        if name in MUTANTS:
            rows, bad = MUTANTS[name]
            c.need(bad != reference(rows), "mistaken semantic counterexample")
            vectors = [rows]
        for rows in vectors:
            cost = 4 * len(rows) + 28 if name == "histogram" else 16 * len(rows) + 17
            args = [cli, "forge", src, cert, "--input-hex", wire(rows), "--fuel"]
            actual = invoke(*args, str(cost))
            expected = bad if name in MUTANTS else reference(rows)
            c.need(
                actual["output_hex"] == wire(expected)
                and actual["fuel_consumed"] == cost
                and actual["entry_caps"] == [],
                "returned bytes, charges or grant mismatch",
            )
            invoke(*args, str(cost - 1), error="R801")
        print(name, len(vectors), "exact and one-short pairs", flush=True)


def dependency():
    def parts(name):
        return c.read(HERE / f"{name}.source").split(b"module tool;")

    lane, caller = parts("selection")
    c.need(
        parts("histogram")[0] == lane
        and parts("wrong")[1] == caller
        and parts("wrong")[0] != lane,
        "projection or unchanged-caller control",
    )
    stale = subprocess.run(
        [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            HERE / "wrong.source",
            HERE / "selection.contract.json",
            HERE / "selection.hints.json",
            HERE / "selection.review.json",
            "--entry",
            "tool__tool_main",
        ],
        capture_output=True,
        cwd=ROOT,
        timeout=180,
    )
    c.need(
        stale.returncode != 0 and stale.stderr.strip() == b"Refused: review mismatch",
        "stale dependency binding",
    )


def proof(name, root):
    files = [
        BASE / "Stable.lean.in",
        BASE / "Reach.lean.in",
        HERE / "Protocol.lean.in",
        OBS / "Records.lean.in",
        HERE / "Common.lean.in",
    ]
    if name in MUTANTS:
        files.append(HERE / "Counterexample.lean.in")
    files.append(HERE / f"{name}.lean.in")
    roots = [
        "Stable.agree",
        "Stable.preserved",
        "Stable.capacity",
        "Dispatch.permutation",
        f"Dispatch.{root}",
    ]
    start = time.monotonic()
    evidence = observe.check(HERE, name, files, roots)
    c.need(evidence["capture"]["modules"] == ["lane", "tool"], "imported projection")
    print(
        name,
        evidence["proof_bytes"],
        "operational bytes",
        evidence["summary"]["segments"],
        "paths",
        f"{time.monotonic() - start:.3f}s total",
        flush=True,
    )


def main():
    dependency()
    for name, root in (
        ("selection", "selection"),
        ("histogram", "histogram"),
        ("wrong", "bypass"),
        ("boundary", "lastReversed"),
    ):
        proof(name, root)
        runtime(name)


if __name__ == "__main__":
    main()
