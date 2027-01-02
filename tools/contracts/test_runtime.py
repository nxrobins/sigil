"""Exercise the unchanged ordinary certificate and runtime on shipped examples only."""

import itertools
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "functional"))
from pilot import invoke  # noqa: E402


class Executions(unittest.TestCase):
    def test_output_and_charge(self):
        cli = Path(os.getenv("CONTRACT_TEST_CLI", "target/release/sigil"))
        # Every placement of the key, immediate miss, repeated matches and both
        # partial and complete groups. Include the maximum permitted length.
        vectors = [
            bytes((0, *xs))
            for n in range(5)
            for xs in itertools.product((0, 1, 255), repeat=n)
        ]
        vectors.extend(
            [
                b"\xff" + b"\x00" * 4095,
                b"\xff" + b"\x00" * 4094 + b"\xff",
                b"\xff" + b"\x00" * 4093 + b"\xff\x00",
            ]
        )
        with tempfile.TemporaryDirectory() as folder:
            for name, width in [("find", 1), ("pair", 2)]:
                src = HERE / "examples" / f"{name}.source"
                cert = Path(folder) / (name + ".json")
                report = invoke(cli, "check", src, cert)["certificate"]
                self.assertIs(report["capability"]["solver_verified"], True)
                self.assertEqual(report["formal"]["model_version"], 9)
                self.assertEqual(report["effects_required"], [])
                for raw in vectors:
                    data = raw[1:]
                    end = data.find(raw[:1]) + 1
                    expected = data[:end]
                    cost = (
                        1 + (end - 1) // width
                        if end
                        else 1 + (len(data) + width - 1) // width
                    )
                    args = [cli, "forge", src, cert, "--input-hex", raw.hex(), "--fuel"]
                    result = invoke(*args, str(cost))
                    self.assertEqual(
                        (result["output_hex"], result["fuel_consumed"]),
                        (expected.hex(), cost),
                    )
                    self.assertEqual(result["entry_caps"], [])
                    invoke(*args, str(cost - 1), error="R801")


if __name__ == "__main__":
    unittest.main()
