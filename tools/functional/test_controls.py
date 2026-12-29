"""Mutation controls for the functional baseline and byte-level oracle."""

import tempfile
import unittest
from pathlib import Path

import families
import model
import observations
import tomllib
import wasm
import witnesses
from baseline import (
    ROOT,
    compare,
    index_items,
    reviewed_items,
    reviewed_surfaces,
    source_items,
)
from pilot import first_line


class BaselineTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        (self.out / "cases.jsonl").write_bytes((ROOT / "cases.jsonl").read_bytes())
        (self.out / "coverage.tsv").write_text(reviewed_items())
        (self.out / "surfaces.sha256").write_bytes(reviewed_surfaces())

    def test_replay_and_mutations(self):
        compare(self.out)
        for name, edit in [
            ("coverage.tsv", lambda x: x + "opcode\tnew\tpending\tbackend\tfixture\n"),
            ("coverage.tsv", lambda x: x + x.splitlines()[0] + "\n"),
            ("coverage.tsv", lambda x: x.replace("pending", "proved", 1)),
            ("coverage.tsv", lambda x: x.partition("\n")[2]),
            (
                "cases.jsonl",
                lambda x: x.replace(
                    '"solver_verified":true', '"solver_verified":false', 1
                ),
            ),
            ("cases.jsonl", lambda x: x.replace('"I013"', '"I014"', 1)),
            ("cases.jsonl", lambda x: x.replace('"outer":"', '"outer":"00', 1)),
            ("surfaces.sha256", lambda x: x + "new\n"),
            (
                "surfaces.sha256",
                lambda x: x.replace("ephemeral.rs", "unknown.rs"),
            ),
        ]:
            path = self.out / name
            original = path.read_text()
            path.write_text(edit(original))
            with self.assertRaises(ValueError):
                compare(self.out)
            path.write_text(original)

    def test_domain(self):
        with self.assertRaises(ValueError):
            first_line(b"\n" * 4097)
        self.assertEqual(first_line(b"\xff\x00\r\n\n"), (b"\xff\x00\r\n", 4))

    def test_distinct_methods(self):
        rows = list(source_items())
        self.assertEqual(
            {key for kind, key, _, _ in rows if kind == "abi-import"},
            {
                "fuel_decrement",
                "send",
                "ask",
                "spawn",
                "alloc",
                "cap_restrict",
                "cap_split",
                "cap_mint",
                "alloc_persistent",
            },
        )
        names = [
            key
            for kind, key in index_items(rows)
            if kind == "library"
            and key.startswith("sigil/vec.sigil/")
            and key.endswith("/fn/map")
        ]
        self.assertEqual(len(names), 5)
        with self.assertRaisesRegex(ValueError, "duplicate identity"):
            index_items([*rows, rows[0]])


class CaptureTests(unittest.TestCase):
    def test_profile_edges(self):
        raw = model.ENGINE.read_bytes()
        host = bytes.fromhex(model.HOST.read_text())
        locked = tomllib.loads(Path("Cargo.lock").read_text())["package"]
        model.check_profile(raw, host, locked)
        with self.assertRaisesRegex(ValueError, "unreviewed engine"):
            model.check_profile(raw.replace(b"4096", b"4097"), host, locked)
        with self.assertRaisesRegex(ValueError, "host"):
            model.check_profile(raw, host + b"x", locked)
        compiler = next(p for p in locked if p["name"] == "sigil-compiler")
        deps = compiler["dependencies"]
        deps[deps.index("wasmparser 0.246.2")] = "wasmparser 0.255.0"
        with self.assertRaisesRegex(ValueError, "sigil-compiler/wasmparser"):
            model.check_profile(raw, host, locked)

    def test_strict_framing(self):
        header = b"SIGIL-FC\x01"
        fields = [bytes([n, 1, 0, 0, 0, n]) for n in range(1, 14)]
        raw = header + b"".join(fields)
        self.assertEqual(model.fields(raw)[6], bytes([6]))
        for edit in [
            b"",
            raw[1:],
            raw[:8] + b"\x02" + raw[9:],
            raw[:-1],
            raw + b"x",
            header + fields[0] + b"".join(fields),
            header + b"".join(reversed(fields)),
            header + b"\x01" + bytes([255]) * 4,
        ]:
            with self.assertRaises(ValueError):
                model.fields(edit)

    def test_proof_inventory(self):
        self.assertEqual(len(model.SUBJECTS), 8)
        self.assertEqual(model.DIAGNOSTICS, {"error", "trap"})
        self.assertEqual(
            set(model.EXPECTED),
            {
                f"{name}.{ext}"
                for name in model.SUBJECTS
                for ext in (
                    ["rejected"] if name in model.DIAGNOSTICS else ["air", "bundle"]
                )
            },
        )
        for rows in [[], ['["a",["missing"]]'], ['["a",[]]'] * 2]:
            with self.assertRaises(ValueError):
                model.dependencies(rows)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            for key in model.AUDIT_HASHES:
                with self.assertRaisesRegex(ValueError, "changed"):
                    model.checked_write(path, key, "truncated")
                self.assertFalse((path / key).exists())

    def test_exact_rust_test_inventory(self):
        log = "test a ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n"
        model.check_tests(log, "check", 1, ["a"])
        for edit in [
            "",
            log + log,
            log.replace("a ...", "b ..."),
            log.replace("0 ignored", "1 ignored"),
        ]:
            with self.assertRaises(ValueError):
                model.check_tests(edit, "check", 1, ["a"])


class FamilyTests(unittest.TestCase):
    def test_closed_inputs(self):
        reviewed = families.manifest()
        files = families.inputs(reviewed["inputs"])
        self.assertEqual(len(reviewed["audits"]), 22)
        self.assertEqual(sum(v[0] for v in reviewed["audits"].values()), 2108)
        self.assertEqual(set(witnesses.RESULTS), set(witnesses.INPUTS))
        self.assertEqual(len(witnesses.INPUTS), 14)
        self.assertEqual(set(observations.LENGTHS), set(observations.CAPTURES))
        self.assertEqual(len(observations.CAPTURES), 11)
        deps = families.control_inputs(files)
        self.assertEqual(set(deps), {"BufferCore", "BufferTyped", "Codec"})
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            families.inputs({"lean-toolchain": "0" * 64})
        with tempfile.TemporaryDirectory() as tmp:
            observations.sources(Path(tmp))

    def test_no_partial_audit(self):
        good = b"Audited a []\n"
        expected = {"test": [1, families.sha(good)]}
        self.assertEqual(families.audit({"test": good}, expected), 1)
        for log in (
            {},
            {"test": good * 2},
            {"test": b"Audited b []\n"},
            {"test": good, "extra": good},
        ):
            with self.assertRaises(ValueError):
                families.audit(log, expected)

    def test_unreviewed_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "unreviewed import"):
                families.build(
                    Path(tmp), Path(tmp), {"Test.lean": b"import Missing\n"}, 1, set()
                )
            with self.assertRaises(ValueError):
                families.control_inputs(
                    {"BufferCore/Controls.lean": b"import SourceCore.Witnesses\n"}
                )

    def test_source_and_issuer_edits(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "echo.bundle").write_bytes(b"stale")
            with self.assertRaises(ValueError):
                families.source.generate(root)
        with self.assertRaisesRegex(ValueError, "compiler drift"):
            observations.decode("pair", b"sha256:old\n", "sha256:" + "0" * 64)


class GuestTests(unittest.TestCase):
    def test_proof_inputs(self):
        pins = wasm.manifest()
        files = families.inputs(pins["inputs"])
        self.assertEqual(len(pins["images"]), 44)
        self.assertEqual(len(pins["native"]), 59)
        self.assertEqual(len(files), 64)
        self.assertEqual(len(wasm.LAUNCHER_TESTS), 10)
        with self.assertRaisesRegex(ValueError, "incomplete concrete"):
            wasm.subjects(b"no subjects", {})

    def test_control_dependencies(self):
        pins = wasm.manifest()
        files = families.inputs({**families.manifest()["inputs"], **pins["inputs"]})
        deps = set()
        todo = ["BufferWasm/Controls.lean"]
        while todo:
            name = todo.pop()
            if name not in deps:
                deps.add(name)
                todo.extend(families.imports(files[name]))
        self.assertEqual(sorted(deps), pins["native"])

    def test_ordinary_runtime_pin(self):
        from baseline import launcher_inputs

        pins = reviewed_surfaces().decode()
        for path in launcher_inputs():
            self.assertIn(f"  {path}\n", pins)


if __name__ == "__main__":
    unittest.main()
