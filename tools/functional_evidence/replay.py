"""Cross-check M5 observations against the proof models. No authority to launch."""

import argparse
import json
import os
import re
import sys
from graphlib import TopologicalSorter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "functional"))

import approval
import current_pair
import families
import model
import parser_checks
import raw_claims
import supervisor
import transport
import wasm
from baseline import digest, require

MANIFEST = "3303c6928e9b6a2936baada1ae3f4226b548cee1c265647274380f4c56cb904d"


def parser_inputs():
    data = (model.LEAN / "m5-parser-replay.json").read_bytes()
    require(digest(data) == MANIFEST, "changed parser proof inventory")
    pins = json.loads(data)
    sources = families.inputs(pins["inputs"])
    # Witness is already rebuilt with the production raw dependencies. The
    # encoded experimental records are checked as data by parser_checks.
    return {
        k: v
        for k, v in sources.items()
        if k.endswith(".lean")
        and k.startswith(("CompilationIdentity/", "ParserSecurity/"))
    }, pins["audits"]


def endpoint_closure(endpoint, root, search):
    log = supervisor.bounded(endpoint / "axioms.log")
    concrete = supervisor.bounded(endpoint / "subjects.log")
    names = re.findall(
        rb"^'([^']+)' (?:depends on|does not depend on) ", concrete, re.M
    )
    require(len(names) == 71 and log.count(b"Audited ") == 599, "endpoint roots")
    log += b"".join(b"Audited " + name + b" []\n" for name in names)
    require(
        families.closure(root, search, "Subjects.lean", log) == 670,
        "incomplete endpoint closure",
    )


def parser(endpoint, proofs, compiler):
    root = proofs / "parser-model"
    root.mkdir(mode=0o700)
    sources, audits = parser_inputs()
    toolchain = families.inputs(
        {"lean-toolchain": families.manifest()["inputs"]["lean-toolchain"]}
    )
    files = {**sources, **toolchain}
    families.snapshot(root, files)
    search = os.pathsep.join(
        [
            str(root),
            str(endpoint / "olean"),
            str(proofs / "objects"),
            *raw_claims.packages(),
        ]
    )
    endpoint_closure(endpoint, root, search)
    graph = TopologicalSorter()
    for name, data in sources.items():
        graph.add(name, *(dep for dep in families.imports(data) if dep in sources))
    logs = {}
    for name in graph.static_order():
        target = Path(name).with_suffix(".olean")
        raw = families.invoke(root, search, ["-o", target, name])
        require((root / target).is_file(), name)
        if raw:
            (root / target).with_suffix(".log").write_bytes(raw)
            logs[name] = raw
    require(
        len(sources) == 16
        and families.audit(logs, audits) == 81
        and families.audit_closures(root, search, logs, 2) == 81,
        "parser theorem inventory",
    )
    result = parser_checks.run(proofs, search, compiler)
    require(
        parser_inputs() == (sources, audits)
        and all((root / k).read_bytes() == v for k, v in files.items()),
        "parser evidence changed",
    )
    print(
        "Checked 670 endpoint and 209 historical parser roots. "
        "The two parser counterexamples apply to pre-LT-01 guests only.",
        flush=True,
    )
    return result


def replay(endpoint, proofs):
    # Accept only our own fresh replay directories. This self-computed digest
    # cross-checks the report for research. It cannot confer operator trust.
    pin = approval.digest(supervisor.bounded(endpoint / "report.json", 256 << 10))
    report = approval.reviewed(endpoint, pin)
    previous = json.loads(supervisor.bounded(proofs / "report.json"))
    require(
        previous["compiler"] == report["compiler"]
        and previous["manifest"] == families.MANIFEST_SHA
        and previous["theorem_roots"] == 2386
        and previous["status"] == "observations-only",
        "different M4 replay",
    )
    records = wasm.extract(proofs / "m2", wasm.manifest()["images"])
    require(
        len(records) == 44
        and all(supervisor.bounded(endpoint / k) == v for k, v in records.items()),
        "different endpoint records",
    )
    result = {
        "status": "research-only",
        "report": pin.hex(),
        "parser_manifest": MANIFEST,
        "parser": parser(endpoint, proofs, report["compiler"]),
        "current_parser": current_pair.run(
            proofs, report["compiler"], previous["captures"]["pair"]
        ),
        "transport": transport.run(endpoint),
    }
    require(report == approval.reviewed(endpoint, pin), "changed replay")
    with (proofs / "evidence.json").open("x") as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write("\n")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("endpoint", type=Path)
    args.add_argument("proofs", type=Path)
    options = args.parse_args()
    replay(options.endpoint.resolve(), options.proofs.resolve())
