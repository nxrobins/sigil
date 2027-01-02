"""One shared lower-case hex contract and two fresh guest proofs."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import reference
from logic import Theory
from machine import World

HERE = Path(__file__).resolve().parent
SPEC = HERE / "hex.contract.json"


def run(name, review, contract=SPEC, source=None):
    return subprocess.run(
        [
            sys.executable,
            "-ISB",
            HERE.parent / "prove.py",
            source or HERE / f"{name}.source",
            contract,
            HERE / f"{name}.hints.json",
            review,
            "--entry",
            "tool__tool_main",
        ],
        capture_output=True,
        timeout=110,
    )


def branch(spec):
    return spec["states"]["scan"]["body"][2]


class Codec(unittest.TestCase):
    def test_pair(self):
        reviews = []
        for name, functions, fee in (("branch", 2, 1), ("inline", 1, 0)):
            review = HERE / f"{name}.review.json"
            result = run(name, review)
            self.assertEqual(result.returncode, 0, result.stderr)
            proof = json.loads(result.stdout)
            self.assertIs(proof["authority"], False)
            self.assertEqual(proof["scope"], "conditional-guest-paths")
            self.assertEqual(len(proof["summary"]["functions"]), functions)
            self.assertEqual(proof["review"], json.loads(review.read_bytes()))
            hints = json.loads((HERE / f"{name}.hints.json").read_bytes())
            self.assertEqual(hints["fees"], {"digit": fee})
            reviews.append(proof["review"])
        first, second = reviews
        self.assertEqual(first["contract"], second["contract"])
        for k in ("guest", "hints", "source"):
            self.assertNotEqual(first[k], second[k])
        stale = run("inline", HERE / "branch.review.json")
        self.assertNotEqual(stale.returncode, 0)
        self.assertIn(b"review mismatch", stale.stderr)

    def test_reference_digits(self):
        # Evaluate the actual stored expressions against an independent byte oracle.
        spec = json.loads(SPEC.read_bytes())
        high = branch(spec)[2][3][2]
        low = high[3][2]
        for b in range(256):
            world = World(Theory(), 0, 1)
            pair = bytes(
                reference.expr(world, store[2], {"b": b}) for store in (high, low)
            )
            self.assertEqual(pair, bytes([b]).hex().encode())

    def reject(self, name, spec, source=None, why=b"unproved: path obligations"):
        # Fresh proposals isolate semantic refusals from stale review failures.
        with tempfile.TemporaryDirectory() as tmp:
            contract, review, path = [
                Path(tmp) / f for f in ("ref.json", "review.json", "candidate.sigil")
            ]
            contract.write_text(json.dumps(spec))
            if source is None:
                path = HERE / f"{name}.source"
            else:
                path.write_text(source)
            proposal = run(name, "--propose", contract, path)
            self.assertEqual(proposal.returncode, 0, proposal.stderr)
            review.write_bytes(proposal.stdout)
            result = run(name, review, contract, path)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(why, result.stderr)
            self.assertFalse(result.stdout)

    def test_wrong_hex_digit(self):
        source = (HERE / "inline.source").read_text().replace("* 39", "* 38", 1)
        self.reject("inline", json.loads(SPEC.read_bytes()), source)

    def test_boundaries(self):
        for n in (0, 4096):
            with self.subTest(n=n):
                spec = json.loads(SPEC.read_bytes())
                result = branch(spec)[3]
                # The spare byte fits. Returning it breaks the contract only at n.
                result[2] = ["if", ["==", "n", n], ["+", result[2], 1], result[2]]
                self.reject("inline", spec)
        spec = json.loads(SPEC.read_bytes())
        spec["params"][0][2] = 4097
        self.reject("branch", spec, why=b"input size")

    def test_equal_total_wrong_order(self):
        spec = json.loads(SPEC.read_bytes())
        first = branch(spec)[2][3]
        high = first[2]
        second = high[3]
        # Move the second call charge before the high digit write.
        high[3] = second[2]
        first[2] = ["charge", second[1], high]
        self.reject("branch", spec)


if __name__ == "__main__":
    unittest.main()
