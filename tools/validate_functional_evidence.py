#!/usr/bin/env python3
"""Collect or verify the three Public pilot service proofs. No authorization.

Use a trusted checkout and independently reviewed pilot report. Collection
requires a new evidence directory. Inspection checks retained material only.
Verification also rebuilds and reruns the proofs in a private worker.
"""

import argparse
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools/functional"), str(ROOT / "tools")]

from approval import field  # noqa: E402

from functional_evidence import supervise  # noqa: E402


def main():
    os.chdir(ROOT)
    if sys.argv[1:] == ["--self-test"]:
        from functional_evidence import self_test

        self_test.run()
        return
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--self-test", action="store_true", help="run standalone refusal controls"
    )
    actions = parser.add_subparsers(required=True, dest="mode")
    for verb in ("collect", "inspect", "challenge", "verify"):
        command = actions.add_parser(verb, allow_abbrev=False)
        command.add_argument("evidence", type=Path)
        command.add_argument("--pilot", type=Path, required=True)
        command.add_argument("--worker", type=Path, required=True)
        command.add_argument("--report-sha256", type=field, required=True)
        if verb != "collect":
            command.add_argument("--evidence-sha256", type=field, required=True)
    args = parser.parse_args()
    if args.self_test:
        parser.error("--self-test is a standalone mode")
    digest = supervise.run(
        args.mode,
        args.pilot.absolute(),
        args.report_sha256,
        args.worker.absolute(),
        args.evidence.absolute(),
        getattr(args, "evidence_sha256", None),
    )
    result = {
        "collect": "Collected fresh research evidence",
        "inspect": "Checked retained research evidence without replay",
        "challenge": "Checked refusal controls against retained research evidence",
        "verify": "Verified research evidence by fresh replay",
    }
    print(result[args.mode], digest)
    print("Execution and release remain unauthorized.")


if __name__ == "__main__":
    main()
