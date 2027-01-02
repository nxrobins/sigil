"""Local regression fixtures. No command-line route takes theorem text."""

import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import prove  # noqa: E402
from prove import c  # noqa: E402

EX = HERE / "examples"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FAIL = "Refused: unproved: path obligations"


def cli(source, contract, hints, entry, *args, expect=None):
    r = subprocess.run(
        [
            sys.executable,
            "-ISB",
            HERE / "check.py",
            source,
            contract,
            hints,
            "--entry",
            entry,
            *args,
        ],
        cwd=c.ROOT,
        capture_output=True,
        timeout=110,
    )
    if expect:
        c.need(
            r.returncode == 1 and r.stderr.decode().strip() == expect,
            str(r.stderr[:500]),
        )
    else:
        c.need(r.returncode == 0 and not r.stderr, str(r.stderr[:500]))
    return r.stdout


def audited(statement, extra, roots):
    # Closed, reviewed repository test code only. The component CLI does not
    # have this interface. It can only check the closed generated statement.
    proof = statement + extra
    c.need(len(proof) <= prove.derive.LIMIT, "lemma size")
    r = subprocess.run(
        [
            "lean",
            "--stdin",
            "-t0",
            "-j1",
            "-M1536",
            "-DmaxHeartbeats=800000",
            "-DwarningAsError=true",
        ],
        cwd=c.ROOT / "proofs/lean",
        input=proof,
        capture_output=True,
        timeout=45,
    )
    c.need(r.returncode == 0 and not r.stderr, str((r.stdout + r.stderr)[:1000]))
    lines = r.stdout.decode().strip().splitlines()
    for line, name in zip(lines, ["Broad.subject", *roots], strict=True):
        match = re.fullmatch(
            r"'([a-zA-Z0-9_.]+)' depends on axioms: \[([a-zA-Z., ]+)\]", line
        )
        c.need(
            match and match[1] == name and set(match[2].split(", ")) <= AXIOMS,
            "lemma audit",
        )


def fixture(tag):
    return (
        EX / (tag + ".source"),
        EX / ("rotate.contract.json" if tag == "rotate" else "upper.contract.json"),
        EX / (tag + ".hints.json"),
        "segment__rotate" if tag == "rotate" else "bounds__upper",
    )


def variant(args, text, expect=FAIL, contract=None, bindings=None):
    with tempfile.TemporaryDirectory() as tmp:
        source, doc, hints, entry = args
        c.need(
            text != source.read_text() or contract is not None or bindings is not None,
            "unchanged control",
        )
        src = Path(tmp) / "control.source"
        src.write_text(text)
        if contract is not None:
            doc = Path(tmp) / "control.json"
            doc.write_bytes(c.canonical(contract))
        if bindings is not None:
            hints = Path(tmp) / "hints.json"
            hints.write_bytes(c.canonical(bindings))
        review = Path(tmp) / "review.json"
        review.write_bytes(cli(src, doc, hints, entry, "--propose"))
        cli(src, doc, hints, entry, review, expect=expect)


class Components(unittest.TestCase):
    def prove(self, tag, file, root, defs=b""):
        args = fixture(tag)
        review = EX / (tag + ".review.json")
        wire = cli(*args, review, "--emit")
        report = json.loads(wire)["payload"]
        self.assertIs(report["authority"], False)
        self.assertEqual(report["scope"], "conditional-component")
        statement = cli(*args, review, "--statement")
        self.assertEqual(c.sha(statement), report["proof"])
        audited(statement, defs + c.read(EX / file), [root])
        return report

    def test_search(self):
        pairs = []
        for tag, pc, fee in [("iterative", 5, 0), ("recursive", -1, 1)]:
            defs = (
                f"abbrev pc : Int := {pc}\nabbrev enterCost : Int := {fee}\n"
                f"abbrev exitCost : Int := {1 - fee}\n"
            ).encode()
            d = self.prove(tag, "Search.lean.in", "Intervals.all_inputs", defs)
            self.assertEqual(d["summary"]["cuts"], [pc])
            self.assertIn(8, d["summary"]["functions"])
            pairs.append(d["review"])
        self.assertEqual(pairs[0]["contract"], pairs[1]["contract"])
        self.assertNotEqual(pairs[0]["guest"], pairs[1]["guest"])

    def test_owned(self):
        self.prove("rotate", "Rotate.lean.in", "InPlace.rotation")

    def test_search_controls(self):
        for tag in ("iterative", "recursive"):
            args = fixture(tag)
            src = args[0].read_text()
            variant(args, src.replace("<= key", "< key"))
            variant(args, src.replace("mid + 1", "mid"))

        # Give the stalled recursive call its own matching reference.
        # Only strict descent now prevents the one-element fixed point.
        d = json.loads(args[1].read_text())
        decision = d["states"]["search"]["body"][2][2][3]
        self.assertEqual(decision[2][2][0], ["+", "mid", 1])
        decision[2][2][0] = "mid"
        variant(args, src.replace("mid + 1", "mid"), contract=d)

    def test_rotation_controls(self):
        args = fixture("rotate")
        src = args[0].read_text()
        variant(args, src.replace("p + (hi - 1)", "p + hi"))
        right = src.replace("p + lo", "p + (hi - 1)").replace("i = lo", "i = hi - 1")
        right = (
            right.replace("i + 1 < hi", "i > lo")
            .replace("i + 1", "i - 1")
            .replace("i +=", "i -=")
        )
        opposite = json.loads(args[2].read_text())
        opposite["heads"][0]["pc"] = 28
        opposite["heads"][0]["locals"][-1][0] = 9
        variant(
            args,
            right.replace("store8(p + (hi - 1),", "store8(p + lo,"),
            bindings=opposite,
        )
        # Even a matching alternative return cannot change ownership.
        d = json.loads(args[1].read_text())
        for block in [d["body"][3], d["states"]["shift"]["body"][2][3][3]]:
            block[1] = 0
            block[2] = 0
        variant(args, src.replace("p * 4294967296 + n", "0"), contract=d)

    def test_tail_and_layout_refusals(self):
        args = fixture("recursive")
        src = args[0].read_text()
        variant(
            args,
            src.replace("key, lo, mid);", "key, lo, mid) + 1;"),
            "Refused: unsupported: tail forwarding",
        )
        d = json.loads(args[1].read_text())
        d["params"][0][2] = 4097
        variant(args, src, "Refused: unsupported: component length", d)
        variant(
            args,
            src.replace(
                "return search(p, key, 0, n);",
                "store8(p, key); return search(p, key, 0, n);",
            ),
        )

    def test_range_shape(self):
        args = fixture("rotate")
        text = args[0].read_text()
        d = json.loads(args[1].read_text())
        for value in ({"lo": 123, "hi": 456}, "ab"):
            d["writes"] = value
            variant(args, text, "Refused: unsupported: write range shape", d)
        bindings = json.loads(args[2].read_text())
        bindings["heads"][0]["locals"] = {}
        variant(args, text, "Refused: unsupported: register list", bindings=bindings)

    def test_full_replay(self):
        args = fixture("rotate")
        review = EX / "rotate.review.json"
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "evidence.json"
            f.write_bytes(cli(*args, review, "--emit"))
            cli(*args, review, "--evidence", f)
            d = json.loads(f.read_bytes())
            d["payload"]["authority"] = True
            d["sha256"] = c.sha(c.canonical(d["payload"]))
            f.write_bytes(c.canonical(d) + b"\n")
            cli(
                *args,
                review,
                "--evidence",
                f,
                expect="Refused: stale or invalid evidence",
            )
            cli(*args, EX / "iterative.review.json", expect="Refused: review mismatch")


if __name__ == "__main__":
    unittest.main()
