"""Replay the fixed developer fixture. No argument selects a proof or a guest."""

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
BROAD = HERE.parent
POSTFIX = BROAD / "qualification/postfix"
ROOT = HERE.parents[3]
CLI = ROOT / "target/release/sigil"
sys.path.insert(0, str(ROOT / "tools/functional"))
from pilot import invoke  # noqa: E402

PACKET = "aeb5f65229b4f4a85d9a8fc20e7d542b444d64f3845ab7150f20d5a7ca1b51c1"
GUEST = "e9649008ae46093fd2efa3339bc542ddda42bc73db4ef03d8293e2b71ee7e2f6"
STEP = "55f1b36c52f3d1ad23ace97fda86e1a1f549e8dba4663ecd3d166e0aca07bc57"
PINS = {
    "Composition": "ba14421ff53ba1026c26650b2657094360289db93d67461c069a2ca7c1983241",
    "Driver": "f89ee9b0b50091f474594242dae3dcd97de3ba3c741c8e22b9ea23b580586aa9",
    "Blocks": "f4d60e24aca74aa430fc8ccc721600f4b526b3d231cde5a771277f4be278524c",
    "Machine": "4af7dc562fed933778ce6efc9e56b4c7ba6a625145e0184388209c76df700255",
    "Tree": "b363bb6da256cdaa9fa363b3c2b8dc6ea6e6a1e8206328bf9fe730f99a950b3d",
    "Checks": "dac3528ccdd46cc9f16a1d4e5b80415e86f19969ac33b91cce372a1c2bcc7395",
}
NAMES = (
    "Broad.subject",
    "Postfix.specification",
    "Flow.correct",
    "Flow.interrupted",
    "Flow.fuse",
    "StreamTree.qualified",
    "StreamTree.interrupted",
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(name, *flags):
    hints = "boundary" if name == "boundary" else "step"
    return subprocess.run(
        [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            POSTFIX / f"{name}.source",
            POSTFIX / "step.contract.json",
            POSTFIX / f"{hints}.hints.json",
            POSTFIX / f"{name}.review.json",
            "--entry",
            "tool__tool_main",
            *flags,
        ],
        capture_output=True,
        timeout=150,
    )


class Stream(unittest.TestCase):
    def test_01_checked_driver(self):
        # The packet and its Python reference never enter Lean.
        self.assertEqual(sha((POSTFIX.parent / "E5.json").read_bytes()), PACKET)
        self.assertIn(
            f"{PACKET}  E5.json",
            (BROAD.parent / "qualification.sha256").read_text().splitlines(),
        )
        verified = replay("step", "--emit")
        self.assertEqual(verified.returncode, 0, verified.stderr)
        payload = json.loads(verified.stdout)["payload"]
        self.assertIs(payload["authority"], False)
        self.assertEqual(payload["review"]["guest"], GUEST)
        self.assertEqual(sha(bytes.fromhex(payload["capture"]["inner"])), GUEST)
        self.assertEqual(payload["proof"], STEP)
        statement = replay("step", "--statement")
        self.assertEqual(statement.returncode, 0, statement.stderr)
        self.assertEqual(sha(statement.stdout), STEP)
        fixed = statement.stdout
        for name, digest in PINS.items():
            folder = POSTFIX if name == "Composition" else HERE
            body = (folder / f"{name}.lean.in").read_bytes()
            self.assertEqual(sha(body), digest, name)
            fixed += b"\n" + body
        # Two independent invocations retain the ordinary 45-second limit.
        # Both run the entire model, including the final interrupted packet.
        for test, expected in (
            (b"#eval StreamChecks.largest 655359\n", "complete 655359 236"),
            (b"#eval StreamChecks.largest 655358\n", "stopped 655358"),
        ):
            with self.subTest(result=expected):
                script = fixed + b"\n" + test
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
            ["controls passed", "196607 131071 655359 236", expected],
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

    def test_02_guest_controls(self):
        for name in ("wrong", "boundary"):
            with self.subTest(name=name):
                result = replay(name)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(
                    result.stderr.strip(), b"Refused: unproved: path obligations"
                )

    def test_03_runtime_packets(self):
        # Independent ordinary v9 observations at both ends of the packet
        # interval. No guest is ever run by the offline verifier.
        with tempfile.TemporaryDirectory() as tmp:
            src = POSTFIX / "step.source"
            cert = Path(tmp) / "cert.json"
            checked = invoke(CLI, "check", src, cert)["certificate"]
            self.assertIs(checked["capability"]["solver_verified"], True)
            self.assertEqual(checked["formal"]["model_version"], 9)
            self.assertEqual(checked["wasm_inner_fingerprint"]["hash"], GUEST)
            tail = bytes(range(15))
            for packet, cost, expected in (
                (bytes([0, 255]), 1, bytes([255])),
                (bytes([0, 1, 2]) + tail, 1, bytes([1, 2]) + tail),
                (bytes([1, 255, 9]) + tail, 17, bytes([0]) + tail),
                (bytes([1, 3, 9]) + tail, 17, bytes([6]) + tail),
                (bytes([2, 0, 236]), 2, bytes([236])),
            ):
                call = [CLI, "forge", src, cert, "--input-hex", packet.hex(), "--fuel"]
                reply = invoke(*call, str(cost))
                self.assertEqual(reply["entry_caps"], [])
                self.assertEqual(reply["fuel_consumed"], cost)
                self.assertEqual(bytes.fromhex(reply["output_hex"]), expected)
                for short in range(cost):
                    invoke(*call, str(short), error="R801")


if __name__ == "__main__":
    unittest.main()
