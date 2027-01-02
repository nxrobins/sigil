"""Semantic challenges to the live source, ordinary observer and decoded-module proof."""

import copy
import os
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof
import prove
import slices
import wire
from prove import c
from test_front import CLI, case, observed

CASES = ("find", "pair", "max", "other", "count", "C1", "C2")


def inputs(name):
    base = c.HERE / ("qualification" if name.startswith("C") else "examples")
    spec = {"other": "max", "pair": "find"}.get(name, name)
    return SimpleNamespace(
        program=base / f"{name}.program.json",
        source=base / f"{name}.source",
        review=base / f"{name}.review.json",
        spec=base / f"{spec}.spec.json",
        cli=CLI,
        invariant="count",
        wasm=None,
        evidence=None,
        emit=True,
        statement=False,
    )


def binding(name):
    args = inputs(name)
    _, p, bound = c.load_files(args)
    obs = prove.collect(c.render(p))
    head = prove.header(p, bound, prove.tools(CLI), "count")
    return p, obs, head


def checked_script(p, s, record):
    return proof.script(s, p, wire.decode(p, record), "count")


class GuestTests(unittest.TestCase):
    def test_all_previous_programs(self):
        for name in CASES:
            with self.subTest(name=name):
                result = prove.process(inputs(name))
                row = result["payload"]
                self.assertIs(row["header"]["authority"], False)
                self.assertIsNone(row["capture"]["outer"])
                self.assertEqual(len(row["axioms"]), 2)
                self.assertEqual(
                    row["header"]["binding"]["inner"],
                    c.sha(bytes.fromhex(row["capture"]["inner"])),
                )

    def test_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            args = inputs("C2")
            result = prove.process(args)
            ev = Path(tmp) / "evidence"
            wasm = Path(tmp) / "module"
            raw = c.canonical(result) + b"\n"
            ev.write_bytes(raw)
            wasm.write_bytes(bytes.fromhex(result["payload"]["capture"]["inner"]))
            args.emit = False
            args.evidence = ev
            args.wasm = wasm
            self.assertEqual(prove.process(args)["evidence"], result["sha256"])
            # The altered theorem is still correctly framed and carries the
            # real code, security input, axiom report and all stage records.
            payload = dict(result["payload"], theorem="0" * 64)
            altered = dict(payload=payload, sha256=c.sha(c.canonical(payload)))
            ev.write_bytes(c.canonical(altered) + b"\n")
            with self.assertRaisesRegex(c.Refused, "guest proof identity"):
                prove.process(args)
            ev.write_bytes(raw)
            wasm.write_bytes(wasm.read_bytes() + b"\0")
            with self.assertRaisesRegex(c.Refused, "submitted guest"):
                prove.process(args)
            for data in (
                raw + raw,
                raw[:-8],
                b'{"a":1,"a":1}\n',
                b" " * (prove.LIMIT + 1),
            ):
                ev.write_bytes(data)
                with self.assertRaises(ValueError):
                    prove.read_evidence(ev)

    def test_all_wire_bytes_and_scope(self):
        for name in CASES:
            p, obs = case(name)
            raw = bytes.fromhex(obs["inner"])
            wire.decode(p, obs)
            for i in range(len(raw)):
                altered = raw[:i] + bytes([raw[i] ^ 1]) + raw[i + 1 :]
                with self.assertRaises(c.Refused):
                    wire.decode(p, dict(obs, inner=altered.hex()))
            for part in (
                raw[:-1],
                raw + raw[-57:],
                raw[:8] + b"\x08\x01\x08" + raw[8:],
            ):
                with self.assertRaises(c.Refused):
                    wire.decode(p, dict(obs, inner=part.hex()))

    def test_resealed_transitions(self):
        p, obs, h = binding("C2")

        def replay(changed, header=h):
            bundle = prove.envelope(header, changed, "0" * 64, [])
            self.assertEqual(c.sha(c.canonical(bundle["payload"])), bundle["sha256"])
            prove.validate_inputs(bundle, h, p, obs)

        replay(obs)
        for key in (
            "source",
            "typed",
            "desugared",
            "a0",
            "a1",
            "a2",
            "csir",
            "checker",
            "outer",
        ):
            d = copy.deepcopy(obs)
            if key == "source":
                d[key] = d[key].replace("127", "128")
            elif key in ("typed", "desugared"):
                d[key][0]["public"] = False
            elif key in ("a0", "a1"):
                d[key][0]["blocks"][2][0][3] = 0
            elif key == "a2":
                d[key][0]["blocks"][1].pop(-2)
            elif key == "outer":
                d[key] = obs["inner"]
            else:
                d[key] = "00"
            with self.assertRaisesRegex(
                c.Refused, "linked v9" if key in ("csir", "checker") else key
            ):
                replay(d)
        raw = bytes.fromhex(obs["inner"])
        for before, after, reason in [
            (b"tool__tool_main", b"tool__tool_maiZ", "exports"),
            (b"fuel_decrement", b"fuel_decremenZ", "imports"),
            (bytes([65, 1, 16, 0]), bytes([65, 2, 16, 0]), "instructions"),
            (bytes([45, 0, 0, 173]), bytes([45, 0, 1, 173]), "instructions"),
            (bytes([69, 13, 1]), bytes([69, 13, 0]), "instructions"),
            (bytes([5, 3, 1, 0, 1]), bytes([5, 3, 1, 0, 2]), "memory"),
            (b"sigil.host-profile", b"sigil.host-profilZ", "profile"),
        ]:
            self.assertEqual(raw.count(before), 1)
            with self.assertRaisesRegex(c.Refused, reason):
                replay(dict(obs, inner=raw.replace(before, after).hex()))
        for key, val in [
            ("authority", True),
            ("version", 2),
            ("entry", dict(h["entry"], index=9)),
            ("host", dict(h["host"], grants=["io"])),
            ("host", dict(h["host"], engine="unknown")),
            ("host", dict(h["host"], identity="other")),
        ]:
            with self.assertRaisesRegex(c.Refused, "policy"):
                replay(obs, dict(h, **{key: val}))

    def test_coherent_wrong_backend(self):
        # Test the kernel boundary without the earlier source and security
        # guards. The wrong branch is consistent with the wrong module and
        # A2, so the exact binary equality still holds.
        p, d = case("C2")
        s = c.decode(c.read(inputs("C2").spec))
        block = d["a2"][0]["blocks"][2]
        pred = next(op for op in block if op[0] == ">")
        pred[0] = "<"
        raw = bytes.fromhex(d["inner"])
        old = bytes([32, pred[2], 32, pred[3], 85, 33, pred[1]])
        self.assertEqual(raw.count(old), 1)
        d["inner"] = raw.replace(old, old[:4] + bytes([83]) + old[5:]).hex()
        data = checked_script(p, s, d)
        with self.assertRaisesRegex(c.Refused, "guest proof not established"):
            proof.check(data)

    def test_bounded_slices(self):
        for name in ("C2", "find", "pair"):
            p, obs = case(name)
            spec = c.decode(c.read(inputs(name).spec))
            q = dict(p, output="suffix")
            s = dict(spec, output="suffix")
            source = slices.render(q)
            with self.subTest(name=name):
                binding = slices.bind(s, q, source)
                self.assertEqual(binding["spec"], c.sha(c.canonical(s)))
                self.assertEqual(binding["program"], c.sha(c.canonical(q)))
                self.assertEqual(binding["source"], c.sha(source))
                with self.assertRaisesRegex(c.Refused, "different slice side"):
                    slices.bind(spec, q, source)
                with self.assertRaisesRegex(c.Refused, "source differs"):
                    slices.bind(s, q, c.render(p))
                actual = prove.collect(source)
                prove.front.validate(q, actual)
                with self.assertRaisesRegex(c.Refused, "typed"):
                    prove.front.validate(q, dict(obs, source=source.decode()))
                self.assertEqual(len(proof.check(checked_script(q, s, actual))), 2)
        # Supplying all the real bytes for a prefix cannot establish the
        # suffix theorem, even when omitting the earlier transition checks.
        with self.assertRaisesRegex(c.Refused, "guest proof not established"):
            proof.check(checked_script(q, s, obs))

    def test_conditional_call_budget(self):
        p, _ = case("other")
        s = c.decode(c.read(inputs("other").spec))
        ident = dict(name="same", params=["v"], requires=["==", 0, 0], body="v")
        for op in ("&&", "||"):
            pred = [op, [">", "x", "y"], [">", "x", ["call", "same", "y"]]]
            q = dict(p, helpers=[ident], body=["if", pred, "x", "y"])
            with self.subTest(op=op):
                self.assertEqual(len(proof.check(checked_script(q, s, observed(q)))), 2)
        p, _ = case("count")
        q = dict(p, helpers=[ident], fold=dict(p["fold"], finish=["call", "same", "a"]))
        with self.assertRaisesRegex(c.Refused, "scan call"):
            wire.decode(q, observed(q))


if __name__ == "__main__":
    os.environ["SIGIL_Z3_CACHE_VERIFY"] = "always"
    unittest.main()
