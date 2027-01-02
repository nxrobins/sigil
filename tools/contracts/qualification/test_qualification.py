"""Replay the first two sealed tasks using the ordinary compiler and frozen proof CLI."""

import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent
ROOT = TOOLS.parents[1]
CLI = Path(os.environ.get("CONTRACT_TEST_CLI", ROOT / "target/release/sigil")).resolve()
sys.path.insert(0, str(TOOLS.parent / "functional"))
from pilot import invoke  # noqa: E402

# Frozen before the two challenges were opened. Never update to repair a failed blind run.
FROZEN = {
    "binder": (
        "contract.py",
        "48cf60276f4368dbd9c33ec017d6bfbc0cea28bebfdbce66b9c878cf23ad31e9",
    ),
    "generator": (
        "verify.py",
        "7e8299043ab299cb290b143dd7d68d630ac1d24e0767186654e43c80576156ec",
    ),
    "kernel": (
        "Kernel.lean",
        "d7e2fd8838d6482c86a7df4dcf3ff4c4604423c0790ac2065345914f9b38dc49",
    ),
}
THEOREMS = {
    "C1": "96cec6d3e0dd242ab020dc34494d70bcb7067e6f66f4fb36328ba86976f20fd5",
    "C2": "5c26350159bb4496bebc2c125d30bfe521ce813913b3ed58957e6c4527434692",
}


class Qualification(unittest.TestCase):
    def command(self, case, variant, *extra, binding=False):
        args = [sys.executable, "-ISB"]
        if binding:
            args.extend([TOOLS / "contract.py", "bind"])
        else:
            args.append(TOOLS / "verify.py")
        args.extend(
            [
                HERE / f"{variant}.program.json",
                HERE / f"{case}.spec.json",
                HERE / f"{variant}.source",
                HERE / f"{variant}.review.json",
                "--cli",
                CLI,
                *extra,
            ]
        )
        return subprocess.run(args, cwd=ROOT, capture_output=True, timeout=120)

    def test_frozen_claims(self):
        for filename, expected in FROZEN.values():
            self.assertEqual(
                hashlib.sha256((TOOLS / filename).read_bytes()).hexdigest(), expected
            )
        manifest = (TOOLS / "qualification.sha256").read_bytes()
        self.assertEqual(
            hashlib.sha256(manifest).hexdigest(),
            "fddac14b5e1d794c7bc26209165820552e5e9e1465c9e8b3f7e59c4ecdecd456",
        )
        pins = manifest.decode("ascii").splitlines()
        for case, oracle in [("C1", "level_reference"), ("C2", "prefix_reference")]:
            with self.subTest(case=case):
                data = (HERE / f"{case}.json").read_bytes()
                digest = hashlib.sha256(data).hexdigest()
                self.assertEqual(pins.count(f"{digest}  {case}.json"), 1)
                # The frozen curator reference is inert data, never executed.
                for vector in json.loads(data)["examples"]:
                    if case == "C1":
                        x, y = vector["arguments"]
                        expected = min(63, max(x, y))
                    else:
                        (xs,) = vector["arguments"]
                        expected = len(list(itertools.takewhile(lambda b: b < 128, xs)))
                    self.assertEqual(vector["expected"], expected)
                proof = self.command(case, case)
                self.assertEqual(proof.returncode, 0, proof.stderr)
                report = json.loads(proof.stdout)
                for field, (_, expected) in FROZEN.items():
                    self.assertEqual(report[field], expected)
                self.assertEqual(report["theorem"], THEOREMS[case])
                self.assertIs(report["authority"], False)
                self.assertEqual(report["scope"], "offline-typed-core")
                inspect = self.command(case, case, "--obligations")
                self.assertEqual(inspect.returncode, 0, inspect.stderr)
                statement = json.loads(inspect.stdout)["statement"].encode()
                self.assertEqual(
                    hashlib.sha256(statement).hexdigest(), report["theorem"]
                )
                # The two hand-written oracle lemmas are reviewed developer
                # tests. Neither is ever passed to the generic verifier.
                script = (
                    (TOOLS / "Kernel.lean").read_bytes()
                    + statement
                    + (HERE / f"{case}.lean.in").read_bytes()
                )
                result = subprocess.run(
                    [
                        "lean",
                        "--stdin",
                        "-j1",
                        "-t0",
                        "-M1536",
                        "-DmaxHeartbeats=800000",
                        "-DwarningAsError=true",
                    ],
                    input=script,
                    cwd=ROOT / "proofs/lean",
                    capture_output=True,
                    timeout=45,
                )
                self.assertEqual(result.returncode, 0, result.stdout[-1024:])
                for theorem in ("subject", oracle):
                    self.assertIn(
                        f"'Contracts.{theorem}' depends on axioms: "
                        "[propext, Classical.choice, Quot.sound]",
                        result.stdout.decode().splitlines(),
                    )

    def test_proof_refusals(self):
        for case, fault in itertools.product(("C1", "C2"), ("wrong", "edge")):
            variant = f"{case}-{fault}"
            with self.subTest(variant=variant):
                bound = self.command(case, variant, binding=True)
                self.assertEqual(bound.returncode, 0, bound.stderr)
                original = json.loads((HERE / f"{case}.review.json").read_bytes())
                evidence = json.loads(bound.stdout)["evidence"]
                self.assertEqual(evidence["spec"], original["spec"])
                self.assertNotEqual(evidence["source"], original["source"])
                self.assertNotEqual(evidence["program"], original["program"])
                failed = self.command(case, variant)
                self.assertEqual(failed.returncode, 1)
                self.assertIn(b"proof not established", failed.stderr)

    def test_ordinary_prefix_runtime(self):
        cases = [
            bytes(s)
            for n in range(4)
            for s in itertools.product((0, 127, 128, 255), repeat=n)
        ]
        cases.extend([b"z" * 4096, b"\0" * 4095 + b"\x80", b"\xff" * 4096])
        with tempfile.TemporaryDirectory() as directory:
            src = HERE / "C2.source"
            cert = Path(directory) / "candidate.json"
            evidence = invoke(CLI, "check", src, cert)["certificate"]
            self.assertEqual(evidence["effects_required"], [])
            self.assertIs(evidence["capability"]["solver_verified"], True)
            self.assertEqual(evidence["formal"]["model_version"], 9)
            for raw in cases:
                prefix = bytes(itertools.takewhile(lambda b: b < 128, raw))
                cost = len(prefix) + 1
                args = (CLI, "forge", src, cert, "--input-hex", raw.hex(), "--fuel")
                result = invoke(*args, str(cost))
                self.assertEqual(result["output_hex"], prefix.hex())
                self.assertEqual(result["fuel_consumed"], cost)
                self.assertEqual(result["entry_caps"], [])
                invoke(*args, str(cost - 1), error="R801")


if __name__ == "__main__":
    unittest.main()
