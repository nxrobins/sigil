"""Lean controls for the shared theorem and for its dependency closure."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import families_replay as replay


class TestFamilies(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory()
        cls.addClassCleanup(scratch.cleanup)
        root = cls.work = Path(scratch.name).resolve()
        cls.paths = [root]
        name = "SourceCore/Reach.lean"
        files = replay.families.inputs(replay.families.manifest()["inputs"])
        replay.families.snapshot(
            root,
            {
                "lean-toolchain": files["lean-toolchain"],
                name: files[name],
                "FamilyContract.lean": (
                    replay.HERE / "FamilyContract.lean.in"
                ).read_bytes(),
            },
        )
        for source in (name, "FamilyContract.lean"):
            replay._lean(
                root, cls.paths, "-o", Path(source).with_suffix(".olean"), source
            )

    def test_faults(self):
        # Each mutation changes the claim alone. Lean checks the unchanged
        # witness against the changed proposition. No transport digest is used.
        witness = """import FamilyContract
open Family
def obs (b m y : Nat) := 3 ≤ b ∧ 4 ≤ m ∧ y = 5
theorem ok : Exact 3 4 5 obs := fun _ _ _ => Iff.rfl
example : Exact 3 4 5 obs := ok.checks.exact
example : ¬ obs 2 4 5 := ok.checks.short _ _ _ (by decide)
example : ¬ obs 3 3 5 := ok.checks.short _ _ _ (by decide)
example : ¬ obs 3 4 0 := ok.checks.wrong _ _ _ (by decide)
example : obs 9 10 5 := ok.checks.more _ _ _ ok.checks.paid 6 6
"""
        source = self.work / "Claims.lean"
        source.write_text(witness)
        self.assertEqual(replay._lean(self.work, self.paths, source.name), b"")
        for claim in ("2 4 5", "4 4 5", "3 3 5", "3 5 5", "3 4 0"):
            with self.subTest(claim=claim):
                source.write_text(
                    witness.replace("example : Exact 3 4 5", "example : Exact " + claim)
                )
                with self.assertRaisesRegex(ValueError, "[Tt]ype mismatch"):
                    replay._lean(self.work, self.paths, source.name)

    def test_general_path_bridge(self):
        for name in ("Simulation", "FamilySimulation"):
            path = self.work / (name + ".lean")
            path.write_bytes((replay.HERE / (path.name + ".in")).read_bytes())
            replay._lean(self.work, self.paths, "-o", name + ".olean", path.name)
        replay._audit(
            self.work,
            self.paths,
            "FamilySimulation",
            ["Family.General.exact_run", "Family.General.routes"],
        )
        witness = """import FamilySimulation
open Family Family.General Broad
example {rel r x y n k} (ok : Valid rel) (run : Run rel r x y n k) :
    Exact k 0 y (issued x n) := (exact_run ok run).1
"""
        path = self.work / "CheckBridge.lean"
        path.write_text(witness)
        self.assertEqual(replay._lean(self.work, self.paths, path.name), b"")
        path.write_text(witness.replace("Exact k", "Exact (k+1)"))
        replay._lean(self.work, self.paths, path.name, expect_mismatch=True)

    def test_transitive_axiom(self):
        for name, contents in (
            ("Unapproved", "axiom assumed : 0 = 1\ntheorem via : 0 = 1 := assumed\n"),
            ("Indirect", "import Unapproved\ntheorem nested : 0 = 1 := via\n"),
        ):
            path = self.work / (name + ".lean")
            path.write_text(contents)
            replay._lean(self.work, self.paths, "-o", name + ".olean", path.name)
        with self.assertRaisesRegex(ValueError, "unapproved axiom assumed"):
            replay._audit(self.work, self.paths, "Indirect", ["nested"])

    def test_root_accounting(self):
        valid = b'["first",[]]\n["second",["propext"]]\n'
        names = ["first", "second"]
        self.assertEqual(replay._rows(valid, names)["second"], ["propext"])
        for data in (
            b"",
            valid + valid,
            valid.replace(b"first", b"second"),
            valid.replace(b"propext", b"other"),
            valid.splitlines()[0],
        ):
            with self.assertRaises(ValueError):
                replay._rows(data, names)

    def test_requires_fresh_output(self):
        for args in ([str(self.work)], ["--cached", str(self.work)]):
            proc = subprocess.run(
                [sys.executable, "-ISB", replay.__file__, *args],
                timeout=10,
                capture_output=True,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertRegex(proc.stderr, b"fresh workspace|unrecognized arguments")
        self.assertFalse((self.work / "families.json").exists())

    def test_changed_witness_rejected_before_compilation(self):
        for group, (root, _) in replay.AUDITS.items():
            with self.subTest(group=group), tempfile.TemporaryDirectory() as folder:
                out = Path(folder).resolve()
                (out / "lean-toolchain").write_bytes(
                    (self.work / "lean-toolchain").read_bytes()
                )
                witness = out / "examples" / group / root
                witness.parent.mkdir(parents=True)
                witness.write_bytes(b"import Unreviewed\n")
                with self.assertRaisesRegex(ValueError, "changed witness source"):
                    replay._family_paths(out, out, group, {})

    def test_missing_audit_command(self):
        for _, audits in replay.AUDITS.values():
            for name in audits:
                source = (replay.model.LEAN / name).read_bytes()
                with (
                    self.subTest(name=name),
                    self.assertRaisesRegex(ValueError, "unexpected audit layout"),
                ):
                    replay._audit_module(
                        self.work, name, source.split(b"run_cmd do")[0]
                    )


if __name__ == "__main__":
    unittest.main()
