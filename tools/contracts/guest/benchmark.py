"""Time complete guest replays on the two Stage C search fixtures."""

import json
import os
import platform
import resource
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import prove
from measure import SAMPLES, invoke, summary, timed
from prove import c
from test_guest import inputs


def benchmark(name, width):
    args = inputs(name)
    times = {}
    cost = 1 + (4095 + width - 1) // width
    with tempfile.TemporaryDirectory() as directory:
        cert = Path(directory) / "subject.json"
        record = Path(directory) / "record.json"
        src = c.read(args.source)
        spec, program = c.decode(c.read(args.spec)), c.decode(c.read(args.program))
        observed = prove.collect(src)
        images = prove.wire.decode(program, observed)
        bundle = timed(times, "initial_emit", prove.process, args)
        raw = c.canonical(bundle) + b"\n"
        record.write_bytes(raw)
        args.emit = False
        args.evidence = record
        for _ in range(SAMPLES):
            evidence = timed(
                times, "check", invoke, args.cli, "check", args.source, cert
            )
            result = timed(
                times,
                "forge",
                invoke,
                args.cli,
                "forge",
                args.source,
                cert,
                "--input-hex",
                "ff" + "00" * 4095,
                "--fuel",
                str(cost),
            )
            c.need(
                result["output_hex"] == ""
                and result["fuel_consumed"] == cost
                and result["entry_caps"] == [],
                "unexpected ordinary result",
            )
            statement = timed(
                times,
                "generate",
                prove.proof.script,
                spec,
                program,
                images,
                args.invariant,
            )
            report = timed(times, "replay", prove.process, args)
            c.need(
                report["authority"] is False
                and report["theorem"] == c.sha(statement)
                and report["evidence"] == bundle["sha256"]
                and report["binding"]["inner"]
                == evidence["certificate"]["wasm_inner_fingerprint"]["hash"],
                "inconsistent replay",
            )
    return dict(
        emit_ms=times.pop("initial_emit")[0] / 1e6,
        evidence_bytes=len(raw),
        statement_bytes=len(statement),
        wasm_bytes=len(images[-1]["module"]),
        debits=cost,
        theorem=report["theorem"],
        samples=SAMPLES,
        times={k: summary(v) for k, v in times.items()},
    )


if __name__ == "__main__":
    os.environ["SIGIL_Z3_CACHE_VERIFY"] = "always"
    report = dict(
        authority=False,
        platform=sys.platform,
        architecture=platform.machine(),
        checker=prove.tools(inputs("find").cli),
        find=benchmark("find", 1),
        pair=benchmark("pair", 2),
        peak_child_rss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        * (1 if sys.platform == "darwin" else 1024),
    )
    print(json.dumps(report, sort_keys=True, indent=2))
