"""Refusal controls for the regression audit."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import freeze


class BaselineTests(unittest.TestCase):
    def test_no_empty_success(self):
        success = (
            "test required ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n"
        )
        self.assertEqual(freeze.validate_log(success, ["required"]), 1)
        for log in (
            "",
            "test result: ok. 0 passed; 0 failed; 1 ignored\n",
            success.replace("required", "other"),
            success.replace("... ok", "... ignored"),
            success + success,
        ):
            with self.assertRaises(ValueError):
                freeze.validate_log(log, ["required"])

        with self.assertRaises(ValueError):
            freeze.validate_log(success, ["required", "other"])
        with self.assertRaises(ValueError):
            freeze.validate_log(success, ["required"], ["ignored_case"])

    def test_missing_duplicate_reclassified(self):
        rows = freeze.MANIFEST.read_text().splitlines()
        solver = freeze.solver_rows()
        row = next(
            r for r in rows if r.startswith(str(freeze.SOLVER)) and "\tok\t" in r
        )
        for replacement in ([], [row, row], [row.replace("\tok\t", "\treject\t")]):
            with self.assertRaises(ValueError):
                freeze.partition([r for r in rows if r != row] + replacement, solver)

    def test_all_layers(self):
        entries = list(freeze.inventory())
        self.assertEqual(
            {r[0] for r in entries}, {"air", "source", "wasm", "abi", "runtime"}
        )
        self.assertTrue(all(r[-1] == "inventory-only" for r in entries))
        links = freeze.review_links(entries)
        self.assertEqual(len(links), 1235)
        self.assertEqual(sum(bool(names) for names in links.values()), 39)
        self.assertEqual(len(freeze.ROUTES), 11)
        for key, names in links.items():
            if names:
                with self.assertRaisesRegex(ValueError, "missing .* inventory item"):
                    freeze.review_links(row for row in entries if row[:3] != key)


if __name__ == "__main__":
    unittest.main()
