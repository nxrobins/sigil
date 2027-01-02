"""Frozen component proofs, common count, interruption semantics and controls."""

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "component"))
from test_component import FAIL, audited, c, cli  # noqa: E402

ROOTS = {
    "iterative": "60a6e96afd2b418873152c867d42a6df178b877c70d1a36abb67e06c56beeba1",
    "recursive": "cbec5e4b59e98368a96a065bdf6a76e9ce1069a15a4a66a95481bb7a5146e8c1",
}
REFUSALS = {
    "wrong": "2486bc682652fbc2d683ede384da22ee875b0dedb3dcad5d8fd139615a8d22c0",
    "boundary": "71a68534ba3ef81ac6488fac420ed966f88d20ead71c20d0d3a44ac810933040",
}


def arguments(name):
    model = name if name in ROOTS else "iterative"
    return (
        HERE / f"{name}.source",
        HERE / f"{model}.contract.json",
        HERE / f"{model}.hints.json",
        "bounds__multiplicity",
        HERE / f"{name}.review.json",
    )


class Count(unittest.TestCase):
    def test_full_domain(self):
        common = c.read(HERE / "Count.lean.in")
        guests = set()
        for name in ROOTS:
            with self.subTest(guest=name):
                args = arguments(name)
                report = json.loads(cli(*args, "--emit"))["payload"]
                self.assertIs(report["authority"], False)
                self.assertEqual(report["scope"], "conditional-component")
                self.assertEqual(report["capture"]["modules"], ["indexer", "bounds"])
                self.assertEqual(report["capture"]["effects"], [])
                self.assertIn(8, report["summary"]["functions"])
                self.assertEqual(
                    report["summary"]["cuts"], [5, 57] if name == "iterative" else [-1]
                )
                guests.add(report["review"]["guest"])
                statement = cli(*args, "--statement")
                self.assertEqual(c.sha(statement), report["proof"])
                extra = common + c.read(HERE / f"{name}.lean.in")
                self.assertEqual(c.sha(statement + extra), ROOTS[name])
                audited(
                    statement, extra, ["Multiplicity.halves", "Multiplicity." + name]
                )
        self.assertEqual(len(guests), 2)

    def test_controls(self):
        # Pin the actual generated failing statements as well as requiring
        # semantic proof failure under each fresh review. The two defects
        # change the terminal value, leaving both binary searches intact.
        for name, expected in REFUSALS.items():
            with self.subTest(guest=name):
                args = arguments(name)
                self.assertEqual(c.sha(cli(*args, "--statement")), expected)
                cli(*args, expect=FAIL)


if __name__ == "__main__":
    unittest.main()
