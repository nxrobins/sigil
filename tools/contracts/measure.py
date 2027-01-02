"""Measure a fixed search workload without producing an approval or updating pins."""

import json
import os
import platform
import resource
import statistics
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "functional"))
import contract as c
import verify
from pilot import invoke
from test_contract import example, inputs

SAMPLES = 20


def timed(samples, op, fn, *args):
    start = time.perf_counter_ns()
    value = fn(*args)
    samples.setdefault(op, []).append(time.perf_counter_ns() - start)
    return value


def summary(times):
    c.need(len(times) == SAMPLES, "incomplete measurement")
    return {
        "first_ms": times[0] / 1e6,
        "median_ms": statistics.median(times) / 1e6,
        "p95_ms": sorted(times)[18] / 1e6,
    }


def measure(name, width):
    args = example(name)
    args.invariant = "count"
    cli = args.cli.resolve()
    spec, program, source = inputs(name)
    samples = {}
    vector = b"\xff" + bytes(4095)
    cost = 1 + (4095 + width - 1) // width
    first = None
    with tempfile.TemporaryDirectory() as directory:
        cert = Path(directory) / "subject.json"
        for _ in range(SAMPLES):
            evidence = timed(samples, "check", invoke, cli, "check", args.source, cert)
            result = timed(
                samples,
                "forge",
                invoke,
                cli,
                "forge",
                args.source,
                cert,
                "--input-hex",
                vector.hex(),
                "--fuel",
                str(cost),
            )
            c.need(
                result["output_hex"] == ""
                and result["fuel_consumed"] == cost
                and result["entry_caps"] == [],
                "wrong runtime observation",
            )
            statement = timed(
                samples, "statement", verify.statement, spec, program, "count"
            )
            proof = timed(samples, "full_proof", verify.prove, args)
            c.need(
                proof["authority"] is False
                and proof["theorem"] == c.sha(statement)
                and proof["evidence"]["inner"]
                == evidence["certificate"]["wasm_inner_fingerprint"]["hash"],
                "inconsistent proof or compiler output",
            )
            if first is None:
                first = proof
            c.need(proof == first, "changed proof report")
    return {
        "samples": SAMPLES,
        "source_bytes": len(source),
        "statement_bytes": len(statement),
        "report_bytes": len(c.canonical(proof)),
        "theorem": proof["theorem"],
        "inner": proof["evidence"]["inner"],
        "debits": cost,
        "times": {op: summary(ns) for op, ns in samples.items()},
    }


if __name__ == "__main__":
    os.environ["SIGIL_Z3_CACHE_VERIFY"] = "always"
    report = {
        "authority": False,
        "os": platform.system(),
        "arch": platform.machine(),
        "cli": c.sha(example("find").cli.read_bytes()),
        "find": measure("find", 1),
        "pair": measure("pair", 2),
        "peak_child_rss_bytes": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        * (1 if sys.platform == "darwin" else 1024),
    }
    print(json.dumps(report, sort_keys=True, indent=2))
