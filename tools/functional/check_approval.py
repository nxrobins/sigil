"""Post-replay interoperability test with disposable OpenSSL keys."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

import approval
import supervisor
from baseline import require


def openssl(*args, data=None):
    return subprocess.check_output(["openssl", *args], input=data, timeout=15)


def main(root):
    # This local test derives its own pin. Actual review must supply an
    # independently approved digest to approval.py through trusted channels.
    pin = approval.digest(supervisor.bounded(root / "report.json", 256 << 10))
    approval.reviewed(root, pin)
    private = openssl("genpkey", "-algorithm", "Ed25519")
    der = openssl("pkey", "-pubout", "-outform", "DER", data=private)
    require(
        len(der) == 44 and der[:12] == bytes.fromhex("302a300506032b6570032100"),
        "test key format",
    )
    key = der[-32:]
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "message"
        for name in approval.SOURCES:
            domain = os.urandom(32)
            message, fcp = approval.prepare(root, pin, key, domain, name, 7, 64, 100)
            path.write_bytes(message)
            signature = openssl(
                "pkeyutl",
                "-sign",
                "-inkey",
                "/dev/stdin",
                "-rawin",
                "-in",
                str(path),
                data=private,
            )
            require(len(signature) == 64, "test signature")
            payload = key + domain + pin + message[112:144] + fcp + signature
            result = subprocess.check_output(
                [
                    "cargo",
                    "run",
                    "--release",
                    "--locked",
                    "-p",
                    "sigil-runtime",
                    "--features",
                    "functional-pilot",
                    "--example",
                    "functional_approval",
                    "--",
                    name,
                ],
                input=payload,
                timeout=600,
            )
            require(
                result == f"approved test fixture {name}\n".encode(), "approval fixture"
            )
            print(f"Checked externally signed {name} at generation 7")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("expected one completed supervisor directory")
    main(Path(sys.argv[1]))
