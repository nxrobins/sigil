"""R5. Run only the fixed repository proofs and ordinary runtime controls."""

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parents[1]
STREAM = BROAD / "stream"
ROOT = HERE.parents[4]
CLI = ROOT / "target/release/sigil"
sys.path.insert(0, str(ROOT / "tools/functional"))
from pilot import invoke  # noqa: E402

PACKET = "6e690afb16b1e17949f3d1897b3ef6b18b485a7a65f69026ca5b0f0a0232b387"
STEP = "c7c38386b77ddb94dedcfdc14a6be8a40bc921d7a0f701ea6a945e327d647754"
PINS = {
    "Path": "984520a322dd88edc247e66540469ef16e97b38fbe88df0f9c8d6004c978b00d",
    "Driver": "f89ee9b0b50091f474594242dae3dcd97de3ba3c741c8e22b9ea23b580586aa9",
    "Blocks": "f4d60e24aca74aa430fc8ccc721600f4b526b3d231cde5a771277f4be278524c",
    "Machine": "1d86adce2c67b7acaec08abbf59fa84c7722d4561ad17fdd2d8e72b1a2b7a3b5",
    "Tree": "b363bb6da256cdaa9fa363b3c2b8dc6ea6e6a1e8206328bf9fe730f99a950b3d",
    "Final": "104e31d5774b1621427358a14b03f73d7bb20af587b7ceeed5681e2bdce59f1c",
    "Checks": "bed74dca65ddf5afe90790622ac852a3c26bd0878e2b21b0686868b6c537c488",
}
GUESTS = {
    "step": "6ec7f8e2f8f2036ddacc9b86f6c394041fe47ea326ce004f1296ae62cc67977b",
    "wrong": "c11ff213ef073c1dc40cf743a46afe9b88353fbf6558d2fcfe94ccd82b80173f",
    "boundary": "3d680c562d03f62647cf5bd110aadabaa6096a2b4d91318a678f6df5d2ad4675",
    "wide": "ab5a1c81e5a76943dfa3dcfebe97bf58350470bdbe01782e953131042891fff1",
}
NAMES = (
    "Broad.subject",
    "Flow.correct",
    "Flow.interrupted",
    "Flow.fuse",
    "StreamTree.qualified",
    "StreamTree.interrupted",
    "R5.final",
    "R5.counterexamples",
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(name, *flags):
    hints = "boundary" if name == "boundary" else "step"
    review = [] if "--propose" in flags else [HERE / f"{name}.review.json"]
    return subprocess.run(
        [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            HERE / f"{name}.source",
            HERE / "step.contract.json",
            HERE / f"{hints}.hints.json",
            *review,
            "--entry",
            "tool__tool_main",
            *flags,
        ],
        capture_output=True,
        timeout=150,
    )


def frames(t, root=True):
    # Independent host observations only. No input to Lean or the verifier.
    if type(t) is int:
        yield bytes([0, t])
    else:
        left, right = t
        yield from frames(left, False)
        yield from frames(right, False)
        yield bytes([2 if root else 1])


class R5(unittest.TestCase):
    def binding(self, name):
        fresh = replay(name, "--propose")
        self.assertEqual(fresh.returncode, 0, fresh.stderr)
        self.assertEqual(fresh.stdout, (HERE / f"{name}.review.json").read_bytes())
        review = json.loads(fresh.stdout)
        self.assertEqual(review["guest"], GUESTS[name])
        self.assertEqual(review["source"], sha((HERE / f"{name}.source").read_bytes()))
        return review

    def test_01_component_and_driver(self):
        # Packet text is never evaluated or included in a Lean statement.
        self.assertEqual(sha((HERE.parent / "R5.json").read_bytes()), PACKET)
        self.assertIn(
            f"{PACKET}  R5.json",
            (BROAD / "requalification.sha256").read_text().splitlines(),
        )
        review = self.binding("step")
        verified = replay("step", "--emit")
        self.assertEqual(verified.returncode, 0, verified.stderr)
        payload = json.loads(verified.stdout)["payload"]
        self.assertIs(payload["authority"], False)
        self.assertEqual(payload["review"], review)
        raw = bytes.fromhex(payload["capture"]["inner"])
        self.assertEqual(sha(raw), GUESTS["step"])
        self.assertEqual(payload["proof"], STEP)
        self.assertEqual(payload["proof_bytes"], 32742)
        with tempfile.TemporaryDirectory() as tmp:
            guest = Path(tmp) / "step.wasm"
            evidence = Path(tmp) / "step.json"
            guest.write_bytes(raw)
            evidence.write_bytes(verified.stdout)
            checked = replay("step", "--wasm", guest, "--evidence", evidence)
            self.assertEqual(checked.returncode, 0, checked.stderr)
            self.assertEqual(json.loads(checked.stdout)["proof"], STEP)
        statement = replay("step", "--statement")
        self.assertEqual(statement.returncode, 0, statement.stderr)
        self.assertEqual(sha(statement.stdout), STEP)
        fixed = statement.stdout
        for name, digest in PINS.items():
            folder = STREAM if name in ("Driver", "Blocks", "Tree") else HERE
            body = (folder / f"{name}.lean.in").read_bytes()
            self.assertEqual(sha(body), digest, name)
            fixed += body
        self.assertEqual(len(fixed), 73286)
        for test, expected in (
            (b"#eval R5.largest 655359\n", "result 655359 45"),
            (b"#eval R5.largest 655358\n", "stopped 655358"),
        ):
            with self.subTest(result=expected):
                script = fixed + test
                self.assertLessEqual(len(script), 256 * 1024)
                self.audit(script, expected)

    def audit(self, script, expected):
        env = {
            k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ
        }
        run = subprocess.run(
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
            env=env,
            input=script,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=45,
        )
        self.assertEqual(run.returncode, 0, run.stdout[:1800])
        log = run.stdout.decode().splitlines()
        self.assertEqual(
            log[len(NAMES) :],
            ["controls passed", "196607 131071 655359 45", expected],
        )
        for target, line in zip(NAMES, log[: len(NAMES)], strict=True):
            result = re.fullmatch(
                "'" + re.escape(target) + r"' depends on axioms: \[([A-Za-z., ]+)\]",
                line,
            )
            self.assertIsNotNone(result, line)
            self.assertLessEqual(
                set(result.group(1).split(", ")),
                {"propext", "Classical.choice", "Quot.sound"},
            )

    def test_02_refusals(self):
        correct = self.binding("step")
        for name in ("wrong", "boundary"):
            with self.subTest(guest=name):
                review = self.binding(name)
                self.assertEqual(review["contract"], correct["contract"])
                self.assertNotEqual(review["guest"], correct["guest"])
                failed = replay(name)
                self.assertEqual(failed.returncode, 1, failed.stderr)
                self.assertEqual(
                    failed.stderr.strip(), b"Refused: unproved: path obligations"
                )

    def check(self, name, folder):
        src = HERE / f"{name}.source"
        cert = Path(folder) / f"{name}.json"
        checked = invoke(CLI, "check", src, cert)["certificate"]
        self.assertIs(checked["capability"]["solver_verified"], True)
        self.assertEqual(checked["formal"]["model_version"], 9)
        self.assertEqual(checked["effects_required"], ["Alloc"])
        self.assertEqual(checked["wasm_inner_fingerprint"]["hash"], GUESTS[name])
        return src, cert

    def call(self, pair, packet, cost):
        args = [CLI, "forge", *pair, "--input-hex", packet.hex(), "--fuel"]
        reply = invoke(*args, str(cost))
        self.assertEqual(reply["entry_caps"], [])
        self.assertEqual(reply["fuel_consumed"], cost)
        invoke(*args, str(cost - 1), error="R801")
        return bytes.fromhex(reply["output_hex"])

    def test_03_runtime(self):
        packet = (HERE.parent / "R5.json").read_bytes()
        self.assertEqual(sha(packet), PACKET)
        with tempfile.TemporaryDirectory() as tmp:
            step = self.check("step", tmp)
            for example in json.loads(packet)["examples"]:
                (tree,) = example["arguments"]
                stack = b""
                for op in frames(tree):
                    paid = 1 if op[0] == 0 else len(stack)
                    want = (
                        op[1:] + stack
                        if op[0] == 0
                        else (
                            bytes([min(255, max(0, 2 * stack[1] - stack[0]))])
                            + stack[2:]
                        )
                    )
                    stack = self.call(step, op + stack, paid)
                    self.assertEqual(stack, want)
                self.assertEqual(stack, bytes([example["expected"]]))
            tail = bytes(range(15))
            self.assertEqual(
                self.call(step, bytes([1, 0, 255]) + tail, 17), b"\xff" + tail
            )
            wrong = self.check("wrong", tmp)
            self.assertEqual(self.call(wrong, bytes([2, 3, 8]), 2), bytes([0]))
            # The broken byte-ABI guest narrows 400 on store. Preserve the
            # full intermediate separately in an ordinary signed-slot control.
            boundary = self.check("boundary", tmp)
            child = self.call(boundary, bytes([1, 0, 200, 150]), 3)
            self.assertEqual(child, bytes([144, 150]))
            self.assertEqual(self.call(boundary, bytes([2]) + child, 2), bytes([156]))
            wide = self.check("wide", tmp)
            tree = bytes([0, 150, 0, 200, 0, 0, 1, 1])
            self.assertEqual(self.call(wide, tree, 8), bytes([0]))


if __name__ == "__main__":
    unittest.main()
