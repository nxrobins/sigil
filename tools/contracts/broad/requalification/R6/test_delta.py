"""R6 fixed developer proof. The offline verifier accepts no user lemmas."""

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "component"))
from test_component import audited, c, cli, variant  # noqa: E402

ARGS = (
    HERE / "delta.source",
    HERE / "delta.contract.json",
    HERE / "delta.hints.json",
    "segment__delta",
)


class Delta(unittest.TestCase):
    def test_all_inputs(self):
        review = HERE / "delta.review.json"
        report = json.loads(cli(*ARGS, review, "--emit"))["payload"]
        self.assertIs(report["authority"], False)
        self.assertEqual(report["scope"], "conditional-component")
        self.assertEqual(report["summary"]["cuts"], [3])
        self.assertEqual(report["summary"]["functions"], [8])
        statement = cli(*ARGS, review, "--statement")
        self.assertEqual(c.sha(statement), report["proof"])
        audited(
            statement,
            c.read(HERE / "Delta.lean.in"),
            ["Delta.strict", "Delta.all_inputs", "Counterexamples.examples"],
        )

    def test_encoded_predecessor(self):
        # Keep the countdown and visit addresses in ascending order. On
        # [255,0,0], [0,3), this writes 1 then 255 instead of 1 then 0.
        src = ARGS[0].read_text()
        forward = (
            src.replace("let current", "let j = lo + (hi - i);\n        let current")
            .replace("p + i", "p + j")
            .replace("(i - 1)", "(j - 1)")
        )
        variant(ARGS, forward)

    def test_inclusive_high(self):
        # Extend only nonempty intervals with hi in bounds. On [4,7],
        # [0,1), this writes 3 into the slot that must retain 7.
        src = ARGS[0].read_text()
        boundary = src.replace(
            "    while lo",
            "    if lo < hi {\n        if hi < n { i += 1; }\n    }\n    while lo",
        )
        hints = json.loads(ARGS[2].read_bytes())
        hints["heads"][0]["pc"] = 25
        variant(ARGS, boundary, bindings=hints)


if __name__ == "__main__":
    unittest.main()
