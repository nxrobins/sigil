"""Independently exercise canonical decimal, metering and the two bad variants."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CLI = ROOT / "target/release/sigil"
sys.path.insert(0, str(ROOT / "tools/functional"))
from pilot import invoke  # noqa: E402


def decimal(xs):
    if not xs or (len(xs) > 1 and xs[0] == 48) or not xs.isdigit():
        return None
    num = int(xs)
    return num if num <= 65535 else None


def price(xs):
    if not 1 <= len(xs) <= 5 or (len(xs) > 1 and xs[0] == 48):
        return 0
    for i, b in enumerate(xs, 1):
        if not 48 <= b <= 57:
            return 2 * i
    return 2 * len(xs) + 1


def vectors():
    yield from [
        b"",
        b"00",
        b"00023",
        b"11",
        b"46",
        b"255",
        b"256",
        b"1024",
        b"43210",
        b"65534",
        b"65535",
        b"65536",
        b"99999",
        b"100000",
        b"1234567890123456",
    ]
    for i in range(5):
        for x in (0, 47, 48, 49, 57, 58, 128, 255):
            yield b"12345"[:i] + bytes([x]) + b"12345"[i + 1 :]
    for b in (0, 10, 42, 47, 48, 49, 50, 57, 58, 65, 191, 255):
        yield bytes([b])


class Decimal(unittest.TestCase):
    def test_vectors(self):
        packet = json.loads((HERE.parent / "E3.json").read_bytes())
        for row in packet["examples"]:
            (xs,) = row["arguments"]
            self.assertEqual(decimal(bytes(xs)), row["expected"])

    def exercise(self, name, rows):
        src = HERE / (name + ".source")
        with tempfile.TemporaryDirectory() as folder:
            cert = Path(folder) / "cert.json"
            info = invoke(CLI, "check", src, cert)["certificate"]
            self.assertIs(info["capability"]["solver_verified"], True)
            self.assertEqual(info["formal"]["model_version"], 9)
            self.assertEqual(info["effects_required"], ["Alloc"])
            for data, expected, cost in rows:
                with self.subTest(source=name, data=data):
                    cmd = [CLI, "forge", src, cert, "--input-hex", data.hex(), "--fuel"]
                    result = invoke(*cmd, str(cost))
                    encoded = (
                        b"" if expected is None else expected.to_bytes(2, "little")
                    )
                    self.assertEqual(result["output_hex"], encoded.hex())
                    self.assertEqual(result["fuel_consumed"], cost)
                    self.assertEqual(result["entry_caps"], [])
                    if cost:
                        invoke(*cmd, str(cost - 1), error="R801")

    def test_runtime(self):
        rows = [(v, decimal(v), price(v)) for v in dict.fromkeys(vectors())]
        for name in ("stream", "weighted"):
            self.exercise(name, rows)

    def test_counterexamples(self):
        self.assertIsNone(decimal(b"00"))
        self.assertIsNone(decimal(b"65536"))
        self.exercise("wrong", [(b"00", 0, 5)])
        self.exercise("boundary", [(b"65536", 0, 11)])


if __name__ == "__main__":
    unittest.main()
