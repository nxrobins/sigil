"""Reconstruct fresh Stage D snapshots and exercise each source-to-A2 boundary."""

import copy
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import front
from front import c

EXE = c.ROOT / "target/release/sigil-contract-capture"
CLI = Path(
    os.environ.get("CONTRACT_TEST_CLI", c.ROOT / "target/release/sigil")
).resolve()


def snapshot(source):
    return subprocess.run(
        [EXE], cwd=c.ROOT, input=source, capture_output=True, timeout=45
    )


def observed(p):
    raw = snapshot(c.render(p))
    if raw.returncode != 0:
        raise ValueError("ordinary compilation or capture refused", raw.stderr[:200])
    data = json.loads(raw.stdout)
    front.validate(p, data)
    return data


def case(name):
    folder = c.HERE / ("qualification" if name in ("C1", "C2") else "examples")
    p = c.decode(c.read(folder / f"{name}.program.json"))
    return p, observed(p)


class FrontTests(unittest.TestCase):
    def test_fresh_boundaries(self):
        for name in ("max", "other", "count", "find", "pair", "C1", "C2"):
            with self.subTest(name=name):
                p, data = case(name)
                ordinary = c.compile_ordinary(c.render(p), CLI)
                self.assertIsNone(data["outer"])
                self.assertEqual(data["checker"], ordinary["security_checker"])
                for key in ("csir", "inner"):
                    self.assertEqual(c.sha(bytes.fromhex(data[key])), ordinary[key])

    def test_compound_guards_and_direct_calls(self):
        p, _ = case("other")
        for pred in (
            ["!", ["<", "x", 0]],
            ["||", ["&&", [">=", "y", 0], ["<", "x", "y"]], ["==", "x", 3]],
        ):
            q = dict(p, body=["if", pred, ["*", -2, "x"], ["-", 2, "y"]])
            self.assertEqual(observed(q)["fuel_budget"], 128)
        f = dict(name="inc", params=["v"], body=["+", "v", 1], requires=["<", "v", 7])
        g = dict(
            name="via", params=["w"], body=["call", "inc", "w"], requires=["<", "w", 7]
        )
        q = dict(p, body=["call", "via", "x"], helpers=[f, g])
        self.assertEqual(observed(q)["fuel_budget"], 152)

    def test_refused_source_shapes(self):
        for code in (
            b"x" * 65537,
            b"module tool; pub fn f(x: i64) -> i64 { return x / 2; }",
            b"module tool; pub fn f(x: i64) -> i64 { store8(x, 0); return x; }",
            b"module tool; pub fn f(x: i64) -> i64 { return x; } pub fn g(x:i64)->i64{return x;}",
            b"module tool; pub fn f(x: i64 @Secret) -> i64 @Secret { return x; }",
        ):
            r = snapshot(code)
            self.assertNotEqual(r.returncode, 0)
            self.assertEqual(r.stdout, b"")

    def refusal(self, p, data, stage):
        # Each modified body is transported under a newly computed digest.
        # The stage checks operate on the decoded records, with no access to
        # a pinned copy or an original compiler image.
        raw = c.canonical(data)
        framed = c.canonical([c.sha(raw), data])
        digest, records = json.loads(framed)
        self.assertEqual(digest, c.sha(c.canonical(records)))
        with self.assertRaisesRegex(c.Refused, "^" + stage):
            front.validate(p, records)

    def test_changed_render_and_typed_resolution(self):
        p, original = case("C1")
        d = copy.deepcopy(original)
        d["source"] = d["source"].replace("x < y", "x > y")
        self.refusal(p, d, "source bytes")
        # Even a jointly changed renderer and capture cannot substitute a
        # reversed comparison for the reviewed source program.
        with patch.object(c, "render", return_value=d["source"].encode()):
            self.refusal(p, d, "source elaboration")
        d = copy.deepcopy(original)
        test = d["typed"][-1]["body"][1][0]
        test[2][1][0][1][1][1] = "tool::wrong_helper"
        self.refusal(p, d, "typed")
        d = copy.deepcopy(original)
        test = d["desugared"][-1]["body"][1][0]
        test[2], test[3] = test[3], test[2]
        self.refusal(p, d, "desugared")
        d = copy.deepcopy(original)
        d["typed"][0]["public"] = True
        self.refusal(p, d, "typed")

    def test_operand_branch_and_memory(self):
        p, original = case("C2")
        for stage in ("a0", "a1"):
            d = copy.deepcopy(original)
            rows = d[stage][0]["blocks"][2]
            load = next(op for op in rows if op[0] == "load8")
            load[2] = 0
            self.refusal(p, d, stage)
        d = copy.deepcopy(original)
        loop = d["a0"][0]["blocks"][1][-1]
        loop[2], loop[3] = loop[3], loop[2]
        self.refusal(p, d, "a0")
        d = copy.deepcopy(original)
        d["a0"][0]["blocks"][0][0][2] = True
        self.refusal(p, d, "a0")
        p, d = case("C1")
        d["a0"][-1]["blocks"][1][0][2] = "tool::service_level"
        self.refusal(p, d, "a0")

    def test_incorrect_debits(self):
        p, original = case("pair")
        for mutation in ("remove", "shift", "duplicate", "amount"):
            d = copy.deepcopy(original)
            guard = next(
                block for block in d["a2"][0]["blocks"] if block[-1][0] == "loop"
            )
            debit = guard.pop(-2)
            self.assertEqual(debit, ["fuel", 1])
            if mutation == "shift":
                guard.insert(0, debit)
            elif mutation == "duplicate":
                guard[-1:-1] = [debit, debit]
            elif mutation == "amount":
                guard.insert(-1, ["fuel", 2])
            self.refusal(p, d, "a2")
        p, d = case("C1")
        block = d["a2"][-1]["blocks"][1]
        block[0], block[1] = block[1], block[0]
        self.refusal(p, d, "a2")
        p, d = case("C2")
        self.refusal(p, dict(d, fuel_budget=d["fuel_budget"] + 1), "a2 budget")


if __name__ == "__main__":
    unittest.main()
