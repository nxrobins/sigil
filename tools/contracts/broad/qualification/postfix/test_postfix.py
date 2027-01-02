"""Rebuild the instruction witness, check composition and replay ordinary guests."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parents[1]
ROOT = HERE.parents[4]
CLI = ROOT / "target/release/sigil"
sys.path.insert(0, str(ROOT / "tools/functional"))
from pilot import invoke  # noqa: E402

PACKET = "aeb5f65229b4f4a85d9a8fc20e7d542b444d64f3845ab7150f20d5a7ca1b51c1"
STEP = "55f1b36c52f3d1ad23ace97fda86e1a1f549e8dba4663ecd3d166e0aca07bc57"
COMPOSITION = "ba14421ff53ba1026c26650b2657094360289db93d67461c069a2ca7c1983241"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(name, *flags):
    hints = "boundary" if name == "boundary" else "step"
    return subprocess.run(
        [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            HERE / (name + ".source"),
            HERE / "step.contract.json",
            HERE / (hints + ".hints.json"),
            HERE / (name + ".review.json"),
            "--entry",
            "tool__tool_main",
            *flags,
        ],
        capture_output=True,
        timeout=150,
    )


def postfix(tree, root=True):
    if type(tree) is int:
        yield bytes([0, tree])
    else:
        left, right = tree
        yield from postfix(left, False)
        yield from postfix(right, False)
        yield bytes([2 if root else 1])


def recursive(tree):
    if type(tree) is int:
        return tree
    a, b = tree
    return max(0, recursive(a) - recursive(b))


class Postfix(unittest.TestCase):
    def test_composition(self):
        positive = replay("step")
        self.assertEqual(positive.returncode, 0, positive.stderr)
        report = json.loads(positive.stdout)
        self.assertIs(report["authority"], False)
        self.assertEqual(report["proof"], STEP)
        inspected = replay("step", "--statement")
        self.assertEqual(inspected.returncode, 0, inspected.stderr)
        self.assertEqual(sha(inspected.stdout), STEP)
        proof = (HERE / "Composition.lean.in").read_bytes()
        self.assertEqual(sha(proof), COMPOSITION)
        # Never include packet text, received Lean or external proof files.
        env = {
            k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ
        }
        checked = subprocess.run(
            [
                "lean",
                "--stdin",
                "-t0",
                "-j1",
                "-M1536",
                "-DmaxHeartbeats=800000",
                "-DwarningAsError=true",
            ],
            cwd=ROOT / "proofs/lean",
            input=inspected.stdout + b"\n" + proof,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=45,
        )
        self.assertEqual(checked.returncode, 0, checked.stdout[:1800])
        self.assertEqual(
            checked.stdout.decode().splitlines(),
            [
                f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for root in ("Broad.subject", "Postfix.specification")
            ],
        )

    def test_negatives(self):
        for variant in ("wrong", "boundary"):
            with self.subTest(variant=variant):
                result = replay(variant)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(
                    result.stderr.strip(), b"Refused: unproved: path obligations"
                )

    def execute(self, name, trees):
        with tempfile.TemporaryDirectory() as tmp:
            src = HERE / (name + ".source")
            cert = Path(tmp) / "cert.json"
            info = invoke(CLI, "check", src, cert)["certificate"]
            review = json.loads((HERE / (name + ".review.json")).read_bytes())
            self.assertIs(info["capability"]["solver_verified"], True)
            self.assertEqual(info["formal"]["model_version"], 9)
            self.assertEqual(info["effects_required"], ["Alloc"])
            self.assertEqual(info["wasm_inner_fingerprint"]["hash"], review["guest"])
            for tree, expected in trees:
                stack = b""
                for token in postfix(tree):
                    packet = token + stack
                    self.assertTrue(2 <= len(packet) <= 18)
                    cost = 1 if token[0] == 0 else len(stack)
                    call = [
                        CLI,
                        "forge",
                        src,
                        cert,
                        "--input-hex",
                        packet.hex(),
                        "--fuel",
                    ]
                    result = invoke(*call, str(cost))
                    self.assertEqual(result["entry_caps"], [])
                    self.assertEqual(result["fuel_consumed"], cost)
                    invoke(*call, str(cost - 1), error="R801")
                    output = bytes.fromhex(result["output_hex"])
                    if name == "step":
                        answer = (
                            token[1:] + stack
                            if token[0] == 0
                            else bytes([max(0, stack[1] - stack[0])]) + stack[2:]
                        )
                        self.assertEqual(output, answer)
                    stack = output
                self.assertEqual(stack, bytes([expected]))

    def test_runtime(self):
        data = (HERE.parent / "E5.json").read_bytes()
        self.assertEqual(sha(data), PACKET)
        self.assertIn(
            f"{PACKET}  E5.json",
            (BROAD.parent / "qualification.sha256").read_text().splitlines(),
        )
        rows = []
        for row in json.loads(data)["examples"]:
            (tree,) = row["arguments"]
            self.assertEqual(recursive(tree), row["expected"])
            rows.append((tree, row["expected"]))
        right = left = 250
        for k in range(16):
            right = [k, right]
            left = [left, 255 - k]
        for tree in (right, left, [[3, 9], [5, [1, 7]]]):
            rows.append((tree, recursive(tree)))
        self.execute("step", rows)
        self.execute("wrong", [([9, 3], 0)])
        self.execute("boundary", [([5, [1, 7]], 0)])


if __name__ == "__main__":
    unittest.main()
