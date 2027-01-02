"""Reprove both E2 operational references plus their mathematical agreement."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parents[1]
ROOT = BROAD.parents[2]
sys.path.insert(0, str(BROAD))
from prove import c  # noqa: E402

sys.path.insert(0, str(ROOT / "tools/functional"))
from pilot import invoke  # noqa: E402


def verify(src, name, *args):
    result = subprocess.run(
        [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            src,
            HERE / (name + ".contract.json"),
            HERE / (name + ".hints.json"),
            *args,
            "--entry",
            "tool__tool_main",
        ],
        cwd=ROOT,
        capture_output=True,
        timeout=180,
    )
    if result.returncode:
        raise c.Refused(result.stderr.decode())
    return result.stdout


def trials():
    with tempfile.TemporaryDirectory() as tmp:
        for name in ("scatter", "insertion"):
            src = HERE / (name + ".source")
            cli = ROOT / "target/release/sigil"
            cert = Path(tmp) / (name + ".json")
            info = invoke(cli, "check", src, cert)
            c.need(
                info["solver_verified"] is True and info["entry_caps"] == [],
                "ordinary profile",
            )
            rows = [
                [(2, 7), (1, 1), (2, 2)],
                [(0, 0), (0, 0)],
                [(7, 255)] * 256,
                [(7 - i % 8, 255 - i) for i in range(256)],
            ]
            for n in (0, 1, 7, 8, 9, 23, 31, 127, 255, 256):
                rows.append(
                    [((j * 17 + j // 5) % 8, (j * 181) % 256) for j in range(n)]
                )
            for pairs in rows:
                inversions = sum(
                    u[0] > v[0] for i, u in enumerate(pairs) for v in pairs[i + 1 :]
                )
                cost = 3 * len(pairs) + (35 if name == "scatter" else 1 + inversions)
                encoded = b"".join(bytes(r) for r in pairs)
                expected = b"".join(bytes(r) for r in sorted(pairs, key=lambda r: r[0]))
                args = [cli, "forge", src, cert, "--input-hex", encoded.hex(), "--fuel"]
                result = invoke(*args, str(cost))
                c.need(
                    result["output_hex"] == expected.hex()
                    and result["fuel_consumed"] == cost
                    and result["entry_caps"] == [],
                    "stable output or metering mismatch",
                )
                invoke(*args, str(cost - 1), error="R801")


def main():
    trials()
    a = HERE.parent / "E2"
    c.need(
        (HERE / "insertion.source").read_bytes()
        == (a / "insertion.source").read_bytes(),
        "insertion identity",
    )
    for name in ("insertion", "scatter"):
        raw = verify(
            HERE / (name + ".source"), name, HERE / (name + ".review.json"), "--emit"
        )
        proof = json.loads(raw)["payload"]
        c.need(
            len(proof["capture"]["modules"]) == 2 and not proof["authority"],
            "module scope",
        )
        audit(name, proof)
        print(name, proof["proof_bytes"], proof["proof"], flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        doc = Path(tmp) / "candidate.json"
        for bad in ("wrong", "boundary"):
            path = a / (bad + ".source")
            doc.write_bytes(verify(path, "insertion", "--propose"))
            try:
                verify(path, "insertion", doc)
            except c.Refused as error:
                c.need("unproved: path obligations" in str(error), str(error))
            else:
                raise c.Refused("accepted incorrect ordering")


def audit(name, proof):
    statement = verify(
        HERE / (name + ".source"), name, HERE / (name + ".review.json"), "--statement"
    )
    c.need(c.sha(statement) == proof["proof"], "changed proof statement")
    lean = (
        statement
        + c.read(HERE / "Stable.lean.in").removeprefix(b"import Std\n")
        + c.read(HERE / "Reach.lean.in")
        + c.read(HERE / (name + ".lean.in"))
    )
    checked = subprocess.check_output(
        [
            "lean",
            "--stdin",
            "-t0",
            "-j1",
            "-M1536",
            "-DmaxHeartbeats=800000",
            "-DwarningAsError=true",
        ],
        cwd=ROOT / "proofs/lean",
        input=lean,
        timeout=45,
    )
    c.need(
        checked.decode().splitlines()
        == [
            f"'{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for thm in (
                "Broad.subject",
                "Stable.agree",
                "Stable.preserved",
                "Stable.capacity",
                f"Stable.{name}_run",
            )
        ],
        "stable sorting audit",
    )


if __name__ == "__main__":
    main()
