"""Executable first-line specification and negative controls. No authorization here."""

import argparse
import itertools
import json
import subprocess
import tempfile
from pathlib import Path

from baseline import FIXTURES, require


def first_line(data):
    if len(data) > 4096:
        raise ValueError("outside the v1 domain")
    for index, byte in enumerate(data):
        if byte == 10:
            return data[: index + 1], index + 1
    return data, len(data) + 1


def invoke(cli, command, src, cert, *args, error=None):
    cmd = [
        cli,
        command,
        src,
        "--host-profile",
        "ephemeral",
        "--cert",
        cert,
        "--json",
        *args,
    ]
    proc = subprocess.run(cmd, capture_output=True, timeout=30)
    reply = json.loads(proc.stdout)
    if error:
        require(
            proc.returncode == 1
            and reply["status"] == "error"
            and reply["diagnostics"][0]["code"] == error,
            reply,
        )
        return reply["diagnostics"][0]["message"]
    require(proc.returncode == 0 and reply["status"] == "ok", reply)
    return reply["data"]


def check(cli, cert):
    examples = [
        (b"", b"", 1),
        (b"\n", b"\n", 1),
        (b"a\nb", b"a\n", 2),
        (b"abc", b"abc", 4),
        (b"\r\n\n", b"\r\n", 2),
        (b"\x00\xff\r", b"\x00\xff\r", 4),
        (b"a" * 136, b"a" * 136, 137),
        (b"a" * 4096, b"a" * 4096, 4097),
        (b"\xff" * 4095 + b"\n", b"\xff" * 4095 + b"\n", 4096),
    ]
    for data, output, debit in examples:
        require(first_line(data) == (output, debit), data[:10])
    short = [
        bytes(xs)
        for n in range(5)
        for xs in itertools.product([0, 10, 13, 255], repeat=n)
    ]
    # The alternate loop was added after M0 and has its own proof subject.
    for name in (
        "first_line",
        "advance_first",
        "omit_lf",
        "empty",
        "error",
        "trap",
        "stuck",
    ):
        folder = FIXTURES.parent / "pilot" if name == "advance_first" else FIXTURES
        src = folder / (name + ".sigil")
        evidence = invoke(cli, "check", src, cert)["certificate"]
        require(
            evidence["formal"]["model_version"] == 9
            and evidence["capability"]["solver_verified"] is True
            and evidence["effects_required"] == []
            and not evidence["wasm_outer_fingerprint"],
            name,
        )

        def run(data, budget, error=None, src=src):
            return invoke(
                cli,
                "forge",
                src,
                cert,
                "--input-hex",
                data.hex(),
                "--fuel",
                str(budget),
                error=error,
            )

        if name == "empty":
            require(run(b"a", 2)["output_hex"] == "", name)
        elif name == "error":
            require("tool returned error (1)" in run(b"a", 2, "R803"), name)
        elif name == "trap":
            require("integer divide by zero" in run(b"a", 2, "R803"), name)
        elif name == "stuck":
            run(b"a", 2, "R801")
        else:
            wrong = []
            for data in short + [x[0] for x in examples]:
                output, debit = first_line(data)
                reply = run(data, debit)
                actual = bytes.fromhex(reply["output_hex"])
                expected = (
                    output[:-1] if name == "omit_lf" and b"\n" in data else output
                )
                require(
                    actual == expected and reply["fuel_consumed"] == debit,
                    (name, len(data)),
                )
                wrong.append(actual != output)
            for data, _, debit in examples:
                run(data, debit - 1, "R801")
            require(sum(wrong[:341]) == (220 if name == "omit_lf" else 0), name)
            print(
                name,
                sum(wrong[:341]),
                "mismatches / 341, all boundary controls matched",
            )
    print("empty, returned error, trap and non-progress controls matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=Path("target/release/sigil"))
    with tempfile.TemporaryDirectory() as tmp:
        check(parser.parse_args().cli, Path(tmp) / "case.json")
