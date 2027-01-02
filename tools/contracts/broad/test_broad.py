"""Run the real verifier on source/evidence variants, never execute received proof data."""

import json
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import inventory
import prove
from logic import HI, Theory
from machine import World
from prove import HERE, binary, c, derive, packages


def fixture(name):
    a = inventory.case(name)
    obs = packages.observe(a.program.read_bytes())
    i = binary.check(obs, a.entry)
    return c.decode(c.read(a.contract)), c.decode(c.read(a.hints)), obs, i


def script(data):
    s, h, obs, i = data
    return derive.script(s, h, obs["wasm"], i, bytes.fromhex(obs["inner"]))[0]


class Components(unittest.TestCase):
    def refuses(self, data):
        with self.assertRaisesRegex(c.Refused, "unproved: path obligations"):
            derive.check(script(data))

    def test_callee_wrong_result_and_edge(self):
        for k in (
            "buffer",
            "records",
            "enum",
            "closure",
            "handler",
            "loop",
            "propagate",
            "recursive",
            "region",
        ):
            orig = fixture(k)
            with self.subTest(name=k):
                wrong = deepcopy(orig)
                last = wrong[0]["body"][2]
                last[-1] = ["+", last[-1], 1]
                self.refuses(wrong)
                price = deepcopy(orig)
                price[1]["fees"]["work"] = 0
                self.refuses(price)

    def test_loop_steps_and_order(self):
        s, h, o, i = fixture("paired")
        self.assertIn(b"Total Branch", script((s, h, o, i)))
        for field, v in [
            ("invariant", ["<", "i", "n"]),
            ("steps", 1),
            ("locals", [[0, "p"], [1, "n"], [2, "p"], [5, "i"]]),
        ]:
            with self.subTest(field=field):
                a = deepcopy(h)
                a["heads"][0][field] = v
                self.refuses((s, a, o, i))
        s, h, o, i = fixture("reverse")
        for mode in (
            "input",
            "byte",
            "amount",
            "descent",
            "extent",
            "order",
            "overrun",
        ):
            bad = deepcopy(s)
            row = bad["states"]["scan"]
            _, fee, branch = row["body"]
            store = branch[2]
            if mode == "input":
                store[1] = ["+", "p", "i"]
            if mode == "byte":
                store[2] = ["byte", "i"]
            if mode == "amount":
                store[2] = 256
            if mode == "descent":
                row["rank"] = "i"
            if mode == "extent":
                branch[3][2] = ["+", "n", 2]
            if mode == "overrun":
                store[2] = ["byte", "n"]
            if mode == "order":
                row["body"] = branch
                store[-1] = ["charge", fee, store[-1]]
                branch[-1] = ["charge", fee, branch[-1]]
            with self.subTest(mode=mode):
                self.refuses((bad, h, o, i))

    def test_overflow_and_recursion(self):
        data = fixture("handler")
        data[0]["params"][0][2] = HI
        self.refuses(data)
        for key, val in [("rank", 0), ("value", 0), ("cost", 1)]:
            data = fixture("recursive")
            data[1]["summaries"][0][key] = val
            self.refuses(data)
        # Model-level control. No global observation is pure, even if it does
        # not mutate the heap. A summary may be reused under a different bump.
        s, h, o, i = fixture("recursive")
        o["wasm"]["functions"][i - 8]["code"] = [
            ["global.get", 0],
            ["i64.extend_i32_u"],
            ["end"],
        ]
        with self.assertRaisesRegex(c.Refused, "memory-dependent summary"):
            script((s, h, o, i))

    def test_expired_region_and_unaligned_reads(self):
        proof = Theory()
        w = World(proof, 1024, 5)
        w, p = w.alloc(8)
        w = w.store(p, 8, 12)
        w.load(p + 1, 1)
        w = w.restore(p)
        w.load(p)
        w.alloc(8)
        for label in (
            "load alignment",
            "read provenance",
            "reuse after region release",
        ):
            self.assertIn("entry/" + label, proof.sites)
        self.assertIn(False, proof.rules[()])

    def test_byte_identity_and_layout(self):
        s, h, o, i = fixture("closure")
        w = o["wasm"]
        for key in (
            "globals",
            "table",
            "elements",
            "data",
            "memory",
            "imports",
            "types",
            "exports",
            "profile",
            "functions",
        ):
            other = deepcopy(o)
            if key == "profile":
                other["wasm"][key] = "00"
            elif key == "data":
                other["wasm"][key] = [[0, "00"]]
            elif key == "functions":
                other["wasm"][key][0]["code"].insert(0, ["nop"])
            elif key == "globals":
                other["wasm"][key][0][2] += 1
            elif key == "types":
                other["wasm"][key][0][0] = ["i64"]
            else:
                other["wasm"][key].pop()
            with self.subTest(key=key), self.assertRaises(c.Refused):
                binary.check(other, "sample__add")
        wrong = binary.layout(w) + b"\0"
        with self.assertRaisesRegex(c.Refused, "unproved"):
            derive.check(derive.script(s, h, w, i, wrong)[0])

    def test_no_ignored_parameters(self):
        d = fixture("buffer")
        d[1]["fees"]["unused"] = 0
        with self.assertRaisesRegex(c.Refused, "unused price"):
            script(d)
        del d[1]["fees"]["unused"]
        d[0]["body"][-1][-1] = ["fee", "work"]
        with self.assertRaises(ValueError):
            script(d)
        d[0]["source"] = "external"
        with self.assertRaisesRegex(c.Refused, "unknown or missing"):
            script(d)

    def test_full_replay(self):
        a = inventory.case("limited")
        a.emit = True
        raw = prove.process(a) + b"\n"
        bundle = json.loads(raw)
        p = bundle["payload"]
        self.assertFalse(p["authority"])
        self.assertEqual(
            p["review"]["package"], c.sha(c.canonical(packages.load(a.program)))
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bundle"
            path.write_bytes(raw)
            a.emit = False
            a.evidence = path
            a.wasm = Path(tmp) / "test.wasm"
            a.wasm.write_bytes(bytes.fromhex(p["capture"]["inner"]))
            self.assertEqual(json.loads(prove.process(a))["proof"], p["proof"])
            for key in (
                "typed",
                "desugared",
                "a0",
                "a1",
                "a2",
                "inner",
                "csir",
                "effects",
                "interfaces",
                "fuel_budget",
            ):
                bad = deepcopy(p)
                bad["capture"][key] = "00"
                path.write_bytes(
                    c.canonical(dict(payload=bad, sha256=c.sha(c.canonical(bad))))
                    + b"\n"
                )
                with (
                    self.subTest(key=key),
                    self.assertRaisesRegex(c.Refused, "stale or invalid evidence"),
                ):
                    prove.process(a)
            a.wasm.write_bytes(a.wasm.read_bytes() + b"\0")
            with self.assertRaisesRegex(c.Refused, "supplied guest mismatch"):
                prove.process(a)

    def test_cli(self):
        a = inventory.case("propagate")
        base = [
            sys.executable,
            "-ISB",
            HERE / "prove.py",
            a.program,
            a.contract,
            a.hints,
            "--entry",
            a.entry,
        ]
        self.assertEqual(
            subprocess.check_output([*base, "--propose"], timeout=150), c.read(a.review)
        )
        result = subprocess.check_output([*base, a.review, "--statement"], timeout=150)
        self.assertEqual(result, script(fixture("propagate")))
        self.assertNotIn(b"sample__", result)
        refused = subprocess.run(
            [*base, inventory.case("records").review], capture_output=True, timeout=150
        )
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn(b"review mismatch", refused.stderr)
        bad = inventory.case("reverse")
        bad.contract = a.contract
        with self.assertRaisesRegex(c.Refused, "entry ABI"):
            prove.process(bad)


if __name__ == "__main__":
    unittest.main()
