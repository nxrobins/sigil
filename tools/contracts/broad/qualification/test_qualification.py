"""Reproduce the frozen attempts, including failures. A green test is not six successes."""

import hashlib
import itertools
import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parent
CONTRACTS = BROAD.parent
ROOT = CONTRACTS.parents[1]
CLI = ROOT / "target/release/sigil"

sys.path.insert(0, str(CONTRACTS.parent / "functional"))
from pilot import invoke  # noqa: E402

sys.path.insert(0, str(BROAD))
import prove  # noqa: E402

FROZEN = json.loads((HERE / "freeze.json").read_bytes())
SUBJECTS = {
    "E1": ("machine", "scan"),
    "E3": ("stream", "weighted"),
    "E6": ("driver",),
    "upper": ("iterative", "recursive"),
}
BLOCKED = ("E2", "E4", "E5", "E6")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def packet(label):
    return json.loads((HERE / f"{label}.json").read_bytes())


def run_tool(path, *args, timeout=150):
    return subprocess.run(
        [sys.executable, "-ISB", path, *args],
        cwd=ROOT,
        capture_output=True,
        timeout=timeout,
    )


def check(label, name, review, *args):
    folder = HERE / label
    (spec,) = folder.glob("*.contract.json")
    hints = folder / (name + ".hints.json")
    if not hints.exists():
        name_hint = (
            "recursive"
            if label == "upper" and name == "boundary"
            else SUBJECTS[label][0]
        )
        hints = folder / (name_hint + ".hints.json")
    return run_tool(
        BROAD / "prove.py",
        folder / (name + ".source"),
        spec,
        hints,
        *([review] if review else []),
        "--entry",
        "bounds__upper" if label == "upper" else "tool__tool_main",
        *args,
    )


def oracle(xs):
    pairs = []
    for v, group in itertools.groupby(xs):
        count = sum(1 for _ in group)
        pairs.append((count, v))
    return pairs


def pack(pairs):
    return b"".join(length.to_bytes(2, "little") + bytes([v]) for length, v in pairs)


class Qualification(unittest.TestCase):
    def test_01_origins(self):
        manifest = (CONTRACTS / "qualification.sha256").read_bytes()
        self.assertEqual(sha(manifest), FROZEN["manifest"])
        for label in ("E1", "E2", "E3", "E4", "E5", "E6"):
            raw = (HERE / f"{label}.json").read_bytes()
            self.assertEqual(
                manifest.decode().splitlines().count(f"{sha(raw)}  {label}.json"), 1
            )
            self.assertEqual(packet(label)["id"], label)
        self.assertEqual(set(prove.FILES), set(FROZEN["files"]))
        for name, digest in FROZEN["files"].items():
            self.assertEqual(sha((CONTRACTS / name).read_bytes()), digest, name)

        # Only fixed local proof and test paths are read, never paths from a packet.
        for name in (
            "E1/Reference.lean.in",
            "E1/scan.lean.in",
            "E1/machine.lean.in",
            "E2/blocked.py",
            "E3/Reference.lean.in",
            "E3/test_runtime.py",
            "E4/upper.lean.in",
            "E6/frame.lean.in",
            "postfix/Composition.lean.in",
            "postfix/test_postfix.py",
            "stability/check.py",
            "stability/Reach.lean.in",
            "stability/Stable.lean.in",
            "stability/insertion.lean.in",
            "stability/scatter.lean.in",
            "upper/Reference.lean.in",
            "upper/iterative.lean.in",
            "upper/recursive.lean.in",
        ):
            self.local(name)

    def local(self, path):
        data = (HERE / path).read_bytes()
        self.assertEqual(sha(data), FROZEN[path])
        return data

    def audit(self, script, names):
        log = subprocess.run(
            [
                "lean",
                "--stdin",
                "-t0",
                "-j1",
                "-M1536",
                "-DmaxHeartbeats=800000",
                "-DwarningAsError=true",
            ],
            input=script,
            cwd=ROOT / "proofs/lean",
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=45,
        )
        self.assertEqual(log.returncode, 0, log.stdout[:1200])
        lines = log.stdout.decode().strip().splitlines()
        self.assertEqual(len(lines), len(names), log.stdout[:1200])
        for line, name in zip(lines, names, strict=True):
            match = re.fullmatch(
                r"'" + re.escape(name) + r"' depends on axioms: \[([A-Za-z., ]+)\]",
                line,
            )
            self.assertIsNotNone(match, line)
            self.assertLessEqual(
                set(match.group(1).split(", ")),
                {"propext", "Quot.sound", "Classical.choice"},
            )

    def test_02_components(self):
        for label, names in SUBJECTS.items():
            contracts = set()
            images = set()
            challenge = packet("E4" if label == "upper" else label)
            for name in names:
                with (
                    self.subTest(label=label, name=name),
                    tempfile.TemporaryDirectory() as temp,
                ):
                    pin = FROZEN[label][name]
                    review = HERE / label / (name + ".review.json")
                    self.assertEqual(sha(review.read_bytes()), pin["review"])
                    emit = check(label, name, review, "--emit")
                    self.assertEqual(emit.returncode, 0, emit.stderr)
                    payload = json.loads(emit.stdout)["payload"]
                    self.assertIs(payload["authority"], False)
                    self.assertEqual(payload["scope"], "conditional-guest-paths")
                    self.assertEqual(payload["tools"]["files"], FROZEN["files"])
                    self.assertEqual(payload["proof"], pin["theorem"])
                    self.assertEqual(payload["proof_bytes"], pin["bytes"])
                    self.assertGreaterEqual(
                        len(payload["capture"]["modules"]), challenge["min_modules"]
                    )
                    if challenge["min_modules"] > 1:
                        self.assertTrue(
                            any(row["uses"] for row in payload["capture"]["interfaces"])
                        )
                        self.assertGreaterEqual(len(payload["summary"]["functions"]), 2)
                    contracts.add(payload["review"]["contract"])
                    images.add(payload["review"]["guest"])
                    path = Path(temp) / "offline.json"
                    path.write_bytes(emit.stdout)
                    replay = check(label, name, review, "--evidence", path)
                    self.assertEqual(replay.returncode, 0, replay.stderr)
                    self.assertEqual(json.loads(replay.stdout)["proof"], pin["theorem"])
                    if label in ("E1", "upper"):
                        statement = check(label, name, review, "--statement")
                        self.assertEqual(statement.returncode, 0, statement.stderr)
                        self.assertEqual(sha(statement.stdout), pin["theorem"])
                        # Independently authored local lemmas. No received code.
                        self.audit(
                            statement.stdout
                            + self.local(f"{label}/Reference.lean.in")
                            + self.local(f"{label}/{name}.lean.in"),
                            [
                                "Broad.subject",
                                "RLE.qualified" if label == "E1" else f"Chunk.{name}",
                            ],
                        )
            self.assertEqual(len(contracts), 1)
            self.assertEqual(len(images), challenge["implementations"])
        self.audit(self.local("E3/Reference.lean.in"), ["Decimal.specification"])

    def test_03_negative_guests(self):
        for label in SUBJECTS:
            for name in ("wrong", "boundary"):
                with (
                    self.subTest(label=label, name=name),
                    tempfile.TemporaryDirectory() as temp,
                ):
                    fresh = check(label, name, None, "--propose")
                    self.assertEqual(fresh.returncode, 0, fresh.stderr)
                    review = Path(temp) / "review.json"
                    review.write_bytes(fresh.stdout)
                    refused = check(label, name, review)
                    self.assertEqual(refused.returncode, 1, refused.stderr)
                    self.assertEqual(
                        refused.stderr.strip(), b"Refused: unproved: path obligations"
                    )

    def test_04_dependency_only_change(self):
        f = HERE / "E1"
        before = (f / "machine.source").read_bytes()
        after = (f / "boundary.source").read_bytes()
        self.assertEqual(before.replace(b"count / 256", b"0"), after)
        self.assertEqual(
            before.split(b"module tool;")[1], after.split(b"module tool;")[1]
        )
        old = f / "machine.review.json"
        stale = check("E1", "boundary", old)
        self.assertEqual(stale.returncode, 1, stale.stderr)
        self.assertEqual(stale.stderr.strip(), b"Refused: review mismatch")
        fresh = check("E1", "boundary", None, "--propose")
        self.assertEqual(fresh.returncode, 0, fresh.stderr)
        self.assertNotEqual(
            json.loads(fresh.stdout)["guest"], json.loads(old.read_bytes())["guest"]
        )
        with tempfile.TemporaryDirectory() as temp:
            valid = check("E1", "machine", old, "--emit")
            self.assertEqual(valid.returncode, 0, valid.stderr)
            file = Path(temp) / "previous.json"
            file.write_bytes(valid.stdout)
            review = Path(temp) / "fresh.json"
            review.write_bytes(fresh.stdout)
            result = check("E1", "boundary", review, "--evidence", file)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(
                result.stderr.strip(), b"Refused: unproved: path obligations"
            )

    def test_05_rle_runtime(self):
        raw = [
            bytes(x) for n in range(4) for x in itertools.product((0, 1, 255), repeat=n)
        ]
        raw.extend([bytes([9]) * k for k in (255, 256, 257, 511, 512)])
        raw.extend([bytes(range(256)) * 2, bytes(255) + b"\xff" + bytes(256)])
        for example in packet("E1")["examples"]:
            (xs,) = example["arguments"]
            self.assertEqual([list(x) for x in oracle(xs)], example["expected"])
            if bytes(xs) not in raw:
                raw.append(bytes(xs))
        with tempfile.TemporaryDirectory() as folder:
            for name in ("machine", "scan", "wrong", "boundary"):
                src = HERE / "E1" / (name + ".source")
                cert = Path(folder) / (name + ".json")
                chk = invoke(CLI, "check", src, cert)
                self.assertIs(chk["solver_verified"], True)
                self.assertEqual(chk["certificate"]["formal"]["model_version"], 9)
                self.assertEqual(chk["entry_caps"], [])
                if name == "wrong":
                    inputs = [bytes([1, 2, 1])]
                elif name == "boundary":
                    inputs = [bytes([9]) * 256]
                else:
                    inputs = raw
                for xs in inputs:
                    expected = oracle(xs)
                    fee = len(xs) + len(expected)
                    args = [CLI, "forge", src, cert, "--input-hex", xs.hex(), "--fuel"]
                    r = invoke(*args, str(fee))
                    self.assertEqual(r["fuel_consumed"], fee)
                    self.assertEqual(r["entry_caps"], [])
                    if name == "wrong":
                        self.assertEqual(r["output_hex"], "020001010002")
                    elif name == "boundary":
                        self.assertEqual(r["output_hex"], "000009")
                    else:
                        self.assertEqual(r["output_hex"], pack(expected).hex())
                    if fee:
                        invoke(*args, str(fee - 1), error="R801")

    def test_06_decimal_runtime(self):
        result = run_tool(HERE / "E3/test_runtime.py", timeout=300)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_07_recorded_limits(self):
        for label in BLOCKED:
            with self.subTest(label=label):
                result = run_tool(HERE / "E2/blocked.py", label, timeout=450)
                self.assertEqual(result.returncode, 0, result.stderr)
                record = json.loads(result.stdout)
                self.assertEqual(record["label"], label)
                self.assertIs(record["authority"], False)
                self.assertGreater(record["funded_and_short_pairs"], 0)

    def test_08_additional_components(self):
        for script in ("stability/check.py", "postfix/test_postfix.py"):
            with self.subTest(script=script):
                result = run_tool(HERE / script, timeout=450)
                self.assertEqual(result.returncode, 0, result.stderr[:1400])


if __name__ == "__main__":
    unittest.main()
