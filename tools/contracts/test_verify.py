"""Replay real source bindings and require proof failures on freshly rebound mutants."""

import copy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import contract as c
import verify
from test_contract import example, inputs


def replay(spec, program):
    src = c.render(program)
    review = c.bind(spec, program, src)
    with tempfile.TemporaryDirectory() as d:
        args = SimpleNamespace(cli=example("max").cli, invariant="count")
        for key, raw in [
            ("source", src),
            ("spec", c.canonical(spec)),
            ("program", c.canonical(program)),
            ("review", c.canonical(review)),
        ]:
            path = Path(d) / key
            path.write_bytes(raw)
            setattr(args, key, path)
        return verify.prove(args)


class VerifierTests(unittest.TestCase):
    def test_search_and_scalar_implementations(self):
        for name in ("max", "other", "find", "pair", "count"):
            with self.subTest(name=name):
                args = example(name)
                args.invariant = "count"
                out = verify.prove(args)
                self.assertFalse(out["authority"])
                self.assertEqual(out["scope"], "offline-typed-core")
                s, p, src = inputs(name)
                self.assertEqual(
                    out["theorem"], verify.obligations(s, p, "count")["theorem"]
                )
                self.assertEqual(out["evidence"]["source"], c.sha(src))

    def test_mathematical_meaning(self):
        for name in ("find", "pair"):
            s, p, _ = inputs(name)
            body = (
                verify.KERNEL.read_bytes()
                + verify.statement(s, p, "count")
                + c.read(c.HERE / "Find.lean.in")
            )
            proc = subprocess.run(
                ["lean", "-j1", "-t0", "-M1536", "-DwarningAsError=true", "--stdin"],
                input=body,
                cwd=c.ROOT / "proofs/lean",
                capture_output=True,
                timeout=45,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout[-1024:])
            log = proc.stdout.decode()
            self.assertIn("'Contracts.search_reference' depends on axioms:", log)
            for line in log.splitlines():
                verify.check_axioms(line.replace("search_reference", "subject"))

    def test_rebound_scalar_errors(self):
        s, p, _ = inputs("max")
        wrong = dict(p, body="x")
        # Result unchanged but a call at equality violates the stricter precondition.
        call = copy.deepcopy(p)
        call["helpers"][0]["requires"] = ["<", "l", "r"]
        overflow = copy.deepcopy(p)
        overflow["body"][3] = ["-", ["+", "x", 1], 1]
        for q in (wrong, call, overflow):
            with self.assertRaisesRegex(c.Refused, "proof not established"):
                replay(s, q)

    def test_rebound_scan_errors(self):
        s, p, _ = inputs("pair")
        for change in ({"hit": "i"}, {"stop": ["!=", "key", "b"]}, {"finish": 1}):
            with self.assertRaisesRegex(c.Refused, "proof not established"):
                replay(s, dict(p, fold=dict(p["fold"], **change)))
        s, p, _ = inputs("count")
        with self.assertRaisesRegex(c.Refused, "proof not established"):
            replay(s, dict(p, fold=dict(p["fold"], next=["+", "a", 1])))

    def test_slice_safety_is_independent_of_the_result_contract(self):
        # Even agreement with a newly reviewed specification cannot justify
        # returning a prefix that extends one byte beyond the supplied slice.
        s, p, _ = inputs("find")
        fold = dict(s["fold"], finish=["+", "n", 1])
        with self.assertRaisesRegex(c.Refused, "proof not established"):
            replay(dict(s, fold=fold), dict(p, fold=fold))
        for field in ("width", "stride"):
            with self.assertRaisesRegex(c.Refused, "missing fields"):
                verify.statement(s, {k: v for k, v in p.items() if k != field}, "count")

    def test_audit_and_grammar(self):
        for log in (
            "",
            "'Contracts.subject' depends on axioms: [sorryAx]",
            "'Contracts.subject' depends on axioms: [propext]\nwarning",
        ):
            with self.assertRaises(c.Refused):
                verify.check_axioms(log)
        s, p, _ = inputs("find")
        with self.assertRaises(c.Refused):
            verify.statement(s, p, "count\n#eval 0")
        with self.assertRaises(c.Refused):
            verify.statement(s, dict(p, stride=0), "count")


if __name__ == "__main__":
    unittest.main()
