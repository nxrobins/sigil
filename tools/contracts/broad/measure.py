"""Opt-in repeated measurements on two guests for the same reference."""

import json
import os
import platform
import resource
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import inventory
from prove import HERE, c, packages, tools

sys.path.insert(0, str(c.ROOT / "tools/functional"))
from pilot import invoke

COUNT = 20


def timed(table, key, fn, *args):
    t = time.perf_counter_ns()
    result = fn(*args)
    table.setdefault(key, []).append((time.perf_counter_ns() - t) / 1e6)
    return result


def summary(times):
    c.need(len(times) == COUNT, "incomplete samples")
    return dict(
        first_ms=times[0],
        median_ms=statistics.median(times),
        p95_ms=sorted(times)[18],
        samples_ms=times,
    )


def worker(name):
    os.environ["SIGIL_Z3_CACHE_VERIFY"] = "always"
    a = inventory.case(name)
    vector = bytes(range(256)) * 16
    expected = vector[::-1].hex()
    cost = (4096 if name == "reverse" else 2048) + 1
    cmd = [
        sys.executable,
        "-ISB",
        HERE / "prove.py",
        a.program,
        a.contract,
        a.hints,
        a.review,
        "--entry",
        a.entry,
    ]

    def run(*args):
        return subprocess.check_output([*cmd, *args], timeout=180, cwd=c.ROOT)

    def peak():
        raw = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        return raw if sys.platform == "darwin" else raw * 1024

    config = tools()
    table = {}
    with tempfile.TemporaryDirectory() as directory:
        cert = Path(directory) / "ordinary.json"
        transcript = Path(directory) / "local.json"
        for _ in range(COUNT):
            evidence = timed(
                table, "ordinary_check", invoke, packages.CLI, "check", a.program, cert
            )
            guest = evidence["certificate"]["wasm_inner_fingerprint"]["hash"]
            c.need(
                evidence["solver_verified"] is True and evidence["entry_caps"] == [],
                "ordinary evidence",
            )
            result = timed(
                table,
                "ordinary_call",
                invoke,
                packages.CLI,
                "forge",
                a.program,
                cert,
                "--input-hex",
                vector.hex(),
                "--fuel",
                str(cost),
            )
            c.need(
                result["entry_caps"] == []
                and result["output_hex"] == expected
                and result["fuel_consumed"] == cost,
                "wrong output, cost or grant",
            )
        ordinary_peak = peak()
        raw = run("--emit")
        transcript.write_bytes(raw)
        doc = json.loads(raw)["payload"]
        c.need(
            doc["review"]["guest"] == guest and doc["authority"] is False,
            "wrong guest binding",
        )
        for _ in range(COUNT):
            source = timed(table, "statement", run, "--statement")
            replay = timed(table, "full_replay", run, "--evidence", transcript)
            checked = json.loads(replay)
            c.need(
                checked["proof"] == doc["proof"] == c.sha(source)
                and checked["authority"] is False,
                "inconsistent proof",
            )
    c.need(tools() == config, "changed toolchain")
    return dict(
        guest=guest,
        contract=doc["review"]["contract"],
        theorem=doc["proof"],
        wasm_bytes=len(bytes.fromhex(doc["capture"]["inner"])),
        debits=cost,
        transcript_bytes=len(raw),
        statement_bytes=len(source),
        ordinary_peak_child_bytes=ordinary_peak,
        peak_child_bytes=peak(),
        phases={k: summary(v) for k, v in table.items()},
    )


def main():
    if (
        len(sys.argv) == 3
        and sys.argv[1] == "--sample"
        and sys.argv[2] in ("reverse", "paired")
    ):
        print(json.dumps(worker(sys.argv[2])))
        return
    c.need(len(sys.argv) == 1 and Path.cwd() == c.ROOT, "run from repository root")
    runs = {
        name: json.loads(
            subprocess.check_output(
                [sys.executable, "-ISB", __file__, "--sample", name], timeout=1800
            )
        )
        for name in ("reverse", "paired")
    }
    c.need(
        runs["reverse"]["contract"] == runs["paired"]["contract"],
        "different references",
    )
    print(
        json.dumps(
            dict(
                authority=False,
                samples=COUNT,
                platform=platform.platform(),
                checker=tools(),
                runs=runs,
            ),
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
