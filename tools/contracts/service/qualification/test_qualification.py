"""Replay all sealed Stage F obligations on the original checked API."""

import hashlib
import json
import sys
import time
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import audit  # noqa: E402
import verify_freeze  # noqa: E402

CASES = {
    "F1": "beforeZero complete correct extend prefixes all_finishes split_at_zero marker examples after_zero unauthorized reject_overread reject_denied_count",
    "F2": "refines prefixSafe retained complete correct examples negativeWrong negativeBoundary",
    "F3": "refines fallback finish unique execution run_iff prefix_dispatch conserved prefixes count exhausted guarantee examples reject_non_alternating reject_bad_toggle",
}


def evidence():
    verify_freeze.verify()
    rows = {}
    for task, names in CASES.items():
        packet = audit.c.read(HERE / (task + ".json"))
        fixture = audit.c.read(HERE / (task + ".lean.in"))
        roots = [*audit.CORE_ROOTS, *audit.names(task, names)]
        source = audit.source(("Core", "qualification/" + task))
        start = time.monotonic()
        result = audit.check(source, roots)
        print(
            task,
            len(roots),
            "roots",
            result["size"],
            "bytes",
            result["sha256"],
            f"{time.monotonic() - start:.2f}s",
            flush=True,
        )
        rows[task] = dict(
            packet=audit.c.sha(packet),
            fixture=audit.c.sha(fixture),
            fixture_bytes=len(fixture),
            proof=result,
            scope="conditional-public-model",
            authority=False,
        )
    return rows


class Qualification(unittest.TestCase):
    def test_pre_reveal_manifest(self):
        # Pin the current tree and reconstruct both earlier manifests.
        # Only the current files satisfy verify_freeze.verify().
        def digest(pins):
            raw = json.dumps(pins, indent=2, sort_keys=True) + "\n"
            return hashlib.sha256(raw.encode()).hexdigest()

        current = (HERE / "freeze.json").read_bytes()
        self.assertEqual(
            hashlib.sha256(current).hexdigest(),
            "16a1f7ad8cffeb580f1f8fb19ab33d90c18fe6e43d824dfeb82389d7d7a4891a",
        )
        original = json.loads(current)
        original.update(
            {
                "tools/contracts/broad/FAMILIES.md": "29f18d4aba73119735c98e02db04528f401ef9aaffb299c61469ee6bf4802540",
                "tools/contracts/broad/families_replay.py": "1119578035e9092ececafc7f1c6fc974820ecebd20e9915bd66711c04aef7723",
                "tools/contracts/broad/test_families.py": "448af10244cec3f9aca42fe44392b9e787a1a4ecdf3836671191121169255166",
            }
        )
        self.assertEqual(
            digest(original),
            "4ddd104078ecac9fcdcbf6929771e8dd92c91421d57e34e9029c3baab6e24d9d",
        )
        original.update(
            {
                "tools/contracts/service/README.md": "221e1c90c15e0f339cddcf282328c47d24e836d1eb7bf5e66ce30bb20e1d7dc1",
                "tools/contracts/service/actor/README.md": "77d4ac845f25f40944ff780391d0b40cb62bdb59ad747ae7880c61b45e30e7c3",
                "tools/contracts/service/storage/README.md": "a5b3cfb4663b6c604f11fc7289bf4b02479e11d5bbc6dd1183400e34ad9a112b",
            }
        )
        self.assertEqual(
            digest(original),
            "1b7541176c3a8c71df3db9937364f0a4d41a31688c1398a3bceb799b8621384d",
        )

    def test_independent(self):
        verify_freeze.verify()
        roots = list(audit.CORE_ROOTS)
        for task, names in CASES.items():
            roots.extend(audit.names(task, names))
        roots.extend(audit.names("Independent", "read store actors"))
        code = audit.source(
            ("Core", "qualification/F1", "qualification/F2", "qualification/F3")
        )
        code += audit.c.read(HERE / "Comparison.lean.in")
        checked = audit.check(code, roots)
        self.assertEqual(
            checked["sha256"],
            "45b3ffb8dd4f8bf662a698531bb8832f156a9882affceeab027e8cc96fe2cf5a",
        )

    def test_frozen_services(self):
        self.assertEqual(evidence(), json.loads(audit.c.read(HERE / "results.json")))


if __name__ == "__main__":
    unittest.main()
