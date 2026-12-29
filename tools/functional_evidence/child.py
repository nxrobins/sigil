"""Internal command of the isolated evidence supervisor."""

import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

if __name__ == "__main__":
    os.chdir(ROOT)
    sys.path[:0] = [str(ROOT / "tools/functional"), str(ROOT / "tools")]
    from approval import field

    from functional_evidence.service import worker

    pilot, pin, output, descriptor = sys.argv[1:]
    worker(Path(pilot), field(pin), Path(output), int(descriptor))
