"""Exercise the public interface, refusal paths and independent compiler verdicts."""

import copy
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import contract as c

EXAMPLES = c.HERE / "examples"


def example(name):
    spec = {"other": "max", "pair": "find"}.get(name, name)
    return SimpleNamespace(
        program=EXAMPLES / f"{name}.program.json",
        source=EXAMPLES / f"{name}.source",
        spec=EXAMPLES / f"{spec}.spec.json",
        review=EXAMPLES / f"{name}.review.json",
        cli=Path(os.getenv("CONTRACT_TEST_CLI", c.ROOT / "target/release/sigil")),
    )


def inputs(name):
    ex = example(name)
    return c.decode(c.read(ex.spec)), c.decode(c.read(ex.program)), c.read(ex.source)


class BindingTests(unittest.TestCase):
    def test_public_erasure(self):
        for left, right in [("find", "pair"), ("max", "other")]:
            reviews = []
            for name in (left, right):
                ex = example(name)
                _, p, evidence = c.load_files(ex)
                self.assertEqual(
                    c.compile_ordinary(c.render(p), ex.cli.resolve()),
                    {k: evidence[k] for k in ("csir", "security_checker", "inner")},
                )
                reviews.append(evidence)
            self.assertEqual(reviews[0]["spec"], reviews[1]["spec"])
            self.assertNotEqual(reviews[0]["program"], reviews[1]["program"])

    def test_stale_statement_or_bytes(self):
        s, p, src = inputs("max")
        seal = c.bind(s, p, src)
        for spec in (dict(s, revision=2), dict(s, ensures=["==", "result", "result"])):
            with self.assertRaises(c.Refused):
                c.checked(seal, spec, p, src)
        q = copy.deepcopy(p)
        q["helpers"][0]["requires"] = ["==", 0, 0]
        self.assertEqual(c.render(q), src)
        with self.assertRaises(c.Refused):
            c.checked(seal, s, q, src)
        for bad in (src + b" ", src.replace(b"maximum", b"other")):
            with self.assertRaises(c.Refused):
                c.bind(s, p, bad)
        for change in ({"body": 0}, {"entry": "renamed"}):
            q = dict(p, **change)
            with self.assertRaises(c.Refused):
                c.checked(seal, s, q, c.render(q))

    def test_closed_terms_and_preconditions(self):
        s, p, src = inputs("max")
        for cause in (
            {"requires": ["<", "x", "x"]},
            {"ensures": ["==", 0, 0]},
            {"imports": []},
            {"version": 0},
            {"witness": {"x": 0}},
        ):
            with self.assertRaises(c.Refused):
                c.bind(dict(s, **cause), p, src)
        for body in (
            "missing",
            ["call", "unknown", "x"],
            ["call", "pick", "x"],
            ["call", "maximum", "x", "y"],
            ["*", "x", "y"],
            ["set", "x", 1],
            ["unsafe", "x"],
            ["call", "load8", "x"],
            ["if", 1, 2, 3],
        ):
            with self.assertRaises(c.Refused):
                c.render(dict(p, body=body))
        for patch in (
            {"params": ["x", "x"]},
            {"entry": "bad\n#eval"},
            {"params": ["pick", "y"]},
            {"helpers": p["helpers"] * 2},
            {"ghost_grant": "IO"},
            {"label": "Secret"},
            {"axioms": []},
            {"helpers": [dict(p["helpers"][0], body=["call", "pick", "l", "r"])]},
        ):
            with self.assertRaises(c.Refused):
                c.render(dict(p, **patch))

    def test_helper_cannot_resolve_to_intrinsic(self):
        _, p, _ = inputs("max")
        p["helpers"][0].update(
            name="load8", params=["v"], body="v", requires=["==", 0, 0]
        )
        p["body"] = ["call", "load8", "x"]
        raw = c.render(p)
        self.assertIn(b"return contractfn_load8(x);", raw)
        c.compile_ordinary(raw, example("max").cli.resolve())
        with self.assertRaises(c.Refused):
            c.render(dict(p, params=["contractfn_load8", "y"]))

    def test_unsupported_scans(self):
        s, p, _ = inputs("find")
        for change in (
            {"entry": "size", "output": "value"},
            {"width": 3},
            {"stride": 0},
            {"stride": 2},
            {"output": "value"},
            {"fold": dict(s["fold"], finish="b")},
            {"fold": dict(s["fold"], stop=1)},
        ):
            with self.assertRaises(c.Refused):
                c.render(dict(p, **change))

    def test_untrusted_json(self):
        for data in (
            b'{"a":0,"a":1}',
            b'{"x":null}',
            b'{"x":1.0}',
            b'{"x":true}',
            b"NaN",
            b"0" * 65537,
            b"[" * 10000 + b"]" * 10000,
            b'"\xff"',
            json.dumps([0] * 1024).encode(),
            str(2**63).encode(),
        ):
            with self.assertRaises(c.Refused):
                c.decode(data)

    def test_no_special_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "x"
            os.mkfifo(path)
            with self.assertRaises(c.Refused):
                c.read(path)
            link = path.with_name("link")
            link.symlink_to(__file__)
            with self.assertRaises(OSError):
                c.read(link)

    def test_sealed_challenges(self):
        pins = c.read(c.HERE / "qualification.sha256")
        self.assertEqual(
            c.sha(pins),
            "fddac14b5e1d794c7bc26209165820552e5e9e1465c9e8b3f7e59c4ecdecd456",
        )
        self.assertEqual(len(pins.splitlines()), 12)


if __name__ == "__main__":
    unittest.main()
