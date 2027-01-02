"""Exercise the ordinary and pilot binaries without starting any deployment."""

import subprocess
import sys
from pathlib import Path

for name in ("sigil", "sigil-mcp", "sigil-serve"):
    binary = Path(sys.argv[1]) / name
    for flag in ("--require-functional-contract", "--provision-functional-contract"):
        r = subprocess.run(
            [binary, flag, "missing"], input=b"", capture_output=True, timeout=10
        )
        if r.returncode != 1 or b"unsupported" not in r.stdout + r.stderr:
            raise SystemExit(f"required contract mode not refused by {name}")
    print(name, "unsupported required contract")
