"""Rebuild M6 research evidence. No admission, signature or execution authority.

The Rust probes run locally. Their fixed historical program projections are
inputs to the model. They are never evidence about the current rustc MIR.
"""

import argparse
import importlib
import json
import os
import subprocess
import sys
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / "tools/effects"
sys.path[:0] = [str(HERE), str(ROOT / "tools/functional"), str(ROOT / "tools")]
import approval  # noqa: E402
import endpoint  # noqa: E402
import families  # noqa: E402
import supervisor  # noqa: E402
from baseline import require  # noqa: E402
from supervisor import bounded, encode  # noqa: E402

from functional_evidence import audit, record, service, supervise  # noqa: E402
from functional_evidence.audit import sha  # noqa: E402

MANIFEST = Path("proofs/lean/m6-hosts.json")
MANIFEST_PIN = "6cb56c0070476ef7fcf98717be98195bcf969118768854dbb91500d2239337d6"
CLI = ROOT / "target/release/sigil"
EXPORTER = CLI.parent / "examples/functional_export"
SUPPLEMENT = b"[10416, 10101, 8029, 2997, 313, 612, 36]\n"
RUNTIME = Path("crates/sigil-runtime/src/ephemeral.rs")


def hashes(files):
    return {name: sha(raw) for name, raw in files.items()}


def reviewed():
    raw = bounded(MANIFEST)
    require(sha(raw) == MANIFEST_PIN, "M6 inventory")
    meta = json.loads(raw)
    order = meta["order"]
    require(
        len(order) == len(set(order)) == 31 and set(order) == meta["families"].keys(),
        "family set",
    )
    sources = {name: bounded(Path(name)) for name in meta["inputs"]}
    require(hashes(sources) == meta["inputs"], "host sources")
    for directory, paths in [
        (Path("tools/effects/hosts"), meta["tools"]),
        *((endpoint.LEAN / key, sources) for key in order),
    ]:
        supervise.directory(directory)
        require(
            {str(p) for p in directory.iterdir() if p.name != "__pycache__"}
            == {p for p in paths if Path(p).parent == directory},
            f"unexpected input in {directory}",
        )
    require(
        all(sha(bounded(Path(path))) == pin for path, pin in meta["tools"].items()),
        "replay tool drift",
    )
    pilot = endpoint.proof_inputs()
    require(
        len(pilot) == 789 and endpoint.input_digest(pilot) == record.PILOT_INPUTS,
        "M5 proof inputs",
    )
    for suite in meta["families"].values():
        require(
            suite["status"] == "research-only"
            and suite["authorizes_execution"] is False
            and suite["assumptions"]
            and suite["pending"],
            "scope",
        )
    return meta, sources


def binding():
    def version(*args):
        return subprocess.check_output(args, timeout=15, text=True).strip()

    return {
        "inventory": MANIFEST_PIN,
        "pilot_inventory": record.PILOT_INPUTS,
        "driver": sha(bounded(Path(__file__))),
        "commit": version("git", "rev-parse", "HEAD"),
        "platform": [os.uname().sysname, os.uname().release, os.uname().machine],
        "toolchain": {
            **record.toolchain(),
            "rustc": version("rustc", "-vV"),
            "cargo": version("cargo", "--version"),
        },
        "cli": record.image_hash(CLI),
        "exporter": record.image_hash(EXPORTER),
    }


def build_tools():
    from hosts.common import command

    for args in [
        ["-p", "sigil", "--bin", "sigil", "--features", "solver"],
        [
            "-p",
            "sigil-compiler",
            "--example",
            "functional_export",
            "--features",
            "functional-capture",
        ],
    ]:
        command(["cargo", "build", "--locked", "--offline", "--release", *args])


def adapter(key):
    return importlib.import_module("hosts." + key)


def expected(key):
    mod = adapter(key)
    return mod.PINS | hashes(mod.LOGS)


def assemble(key, suite, sources, outputs):
    # All names come from the pinned inventory. Generated inputs can only
    # come from earlier, checked outputs or from a pinned local generator.
    def resolve(source):
        kind, _, name = source.partition("/")
        if kind == "output":
            family, file = name.split("/")
            return outputs[family][file]
        if kind == "plan":
            return adapter(name).plans()
        if kind == "wasm":
            return endpoint.split_record(outputs["StreamLine"][name + ".bundle"])[12]
        if kind == "extract":
            return adapter(name).extract(bounded(RUNTIME))
        return sources[source]

    inputs = {p: resolve(src) for p, src in suite["files"].items()}
    for family, modules in suite["modules"].items():
        for module in modules.split():
            name = f"{family}/{module}.lean"
            path = "proofs/lean/" + name
            if path in sources:
                inputs[name] = sources[path]
            else:
                require(module == "Witness", "unknown generated module")
                inputs[name] = outputs[family]["Evidence.lean"]
    require(
        sha(encode(hashes(inputs))) == suite["inputs_sha256"], key + " assembled inputs"
    )
    projection = suite["historical_projection"]
    if projection:
        inputs[projection] = sources[f"proofs/lean/{key}/{projection}"]
    return inputs


def write(folder, files):
    for name, raw in files.items():
        path = folder / name
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("xb") as out:
            require(out.write(raw) == len(raw), "short write")


def native(work, key, inputs):
    fixtures = {name: raw for name, raw in inputs.items() if not name.endswith(".lean")}
    write(work, fixtures)
    mod = adapter(key)
    data = mod.produce(work, inputs)
    require(
        all(bounded(work / name) == raw for name, raw in fixtures.items()),
        "probe input changed",
    )
    if hasattr(mod, "OBSERVED"):
        require(
            sha(bounded(work / "observe.rs")) == mod.OBSERVED, "instrumentation changed"
        )
    pins = expected(key)
    require(all(sha(raw) == pins[k] for k, raw in data.items()), key + " probe drift")
    print("Checked probes", key, flush=True)
    return data


def check_lean(work, objects, key, suite, inputs, data):
    mod = adapter(key)

    def run(*args, status=0):
        proc = subprocess.run(
            ["lean", "-s65536", "-DwarningAsError=true", *args],
            cwd=work,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            env={**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [work, objects]))},
            timeout=300,
        )
        require(proc.returncode == status, f"{key} {args} {proc.stdout[-800:]!r}")
        return proc.stdout

    local = {
        name: inputs[name]
        for name in ("lean-toolchain", "Audit.lean", "plans.tsv")
        if name in inputs
    }
    if key == "KvIdentity":
        local["Fresh.lean"] = inputs["Fresh.lean"]
    local["Run.lean"] = mod.RUN
    local["Bad.lean"] = data["Bad.lean"]
    if "Evidence.lean" in data:
        local["Evidence.lean"] = data["Evidence.lean"]
    write(work, local)
    if "Evidence.lean" in data:
        require(not run("-o", "Evidence.olean", "Evidence.lean"), "witness compilation")
    if key == "KvIdentity":
        # Keep the fixed-name controls and graph audits byte-exact. Check
        # fresh publication separately against the compatible native profiles.
        rows = data["live.jsonl"].splitlines(keepends=True)
        require(
            len(rows) == 1536
            and run("Fresh.lean")
            == b"'KvIdentity.Fresh.preserves' depends on axioms: [propext, Quot.sound]\n"
            + b"".join(rows[:768]),
            "fresh KV publication supplement",
        )
    data[suite["control_output"]] = run("Run.lean")
    data["bad.log"] = run("Bad.lean", status=1)
    # The failed census opens its statement and edge files, but must never
    # write a row. Keep these distinct from every positive audit file.
    negatives = {"negative-statements.jsonl"}
    if any(name.endswith("-first-dependencies.jsonl") for name in mod.PINS):
        negatives.update(
            ["negative-first-dependencies.jsonl", "negative-last-dependencies.jsonl"]
        )
    else:
        negatives.add("negative-dependencies.jsonl")
    require(
        data["bad.log"] == mod.LOGS["bad.log"]
        and {f.name for f in work.glob("*.jsonl")} == negatives
        and all(bounded(work / k, 0) == b"" for k in negatives),
        "unexpected negative audit",
    )
    data["audit.log"] = run("Audit.lean")
    for file in work.glob("*.jsonl"):
        if file.name in negatives:
            require(bounded(file, 0) == b"", "changed negative file")
            continue
        require(file.name not in data, "duplicate audit file")
        data[file.name] = bounded(file)
    require(
        all(bounded(work / k) == raw for k, raw in local.items()), "proof input changed"
    )
    # These are the original suite descriptions. They carry no observation
    # authority. The underlying transcripts and oracles are checked below.
    for k in ("controls.log", "fixture.log"):
        if k in mod.LOGS and k not in data:
            require(k != suite["control_output"], "missing control run")
            data[k] = mod.LOGS[k]
    require(hashes(data) == expected(key), key + " Lean replay")
    if key == "StreamCursor":
        write(
            work,
            {"Check.lean": bounded(endpoint.LEAN / "StreamDisclosure/Check.lean.in")},
        )
        require(run("--run", "Check.lean") == SUPPLEMENT, "read boundary supplement")
    print(key, data["audit.log"].decode().strip(), flush=True)


def run_families(order, finish):
    # Run.lean is CPU-bound. Four competing evaluations on a small runner
    # can exhaust the 300-second wall clock even when each fits on its own.
    # Limit only this phase. The shared build and all deadlines stay separate.
    workers = 2
    print(f"Checking {len(order)} host families with {workers} workers", flush=True)

    def checked(key):
        try:
            finish(key)
        except subprocess.TimeoutExpired as exc:
            raise TimeoutError(f"M6 family {key}: {exc}") from exc

    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(checked, order))


def collect(folder, meta, sources):
    order = meta["order"]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        modules = {}
        outputs = {}
        inputs = {}
        for key in order:
            files = assemble(key, meta["families"][key], sources, outputs)
            inputs[key] = files
            for name, raw in files.items():
                if name.endswith(".lean") and "/" in name:
                    require(
                        modules.setdefault(name, raw) == raw, "conflicting Lean module"
                    )
            outputs[key] = native(root / key / "native", key, files)
        # Compile the shared DAG once. Each Audit and Evidence module has
        # a private search path to prevent cross-family module reuse.
        shared = root / "shared"
        objects = root / "objects"
        write(
            shared, {"lean-toolchain": sources["proofs/lean/lean-toolchain"], **modules}
        )
        require(len(modules) == 498, "unexpected proof module count")
        require(
            not families.build(shared, objects, modules, 6, set()), "Lean diagnostics"
        )
        require(
            all(bounded(shared / k) == v for k, v in modules.items()),
            "shared source changed",
        )

        def finish(key):
            data = outputs[key]
            check_lean(
                root / key / "proof",
                objects,
                key,
                meta["families"][key],
                inputs[key],
                data,
            )
            write(folder / key, data)

        run_families(order, finish)
        write(folder, {"supplement.log": SUPPLEMENT})


def verify_graph(key, suite, data, provider):
    def rows(kind):
        table = {}
        for file, raw in data.items():
            if file.endswith("-" + kind + ".jsonl"):
                for name, value in map(json.loads, raw.splitlines()):
                    require(name not in table, "duplicate declaration")
                    table[name] = value
        return table

    statements = rows("statements")
    closures = rows("closures")
    declarations = rows("dependencies")
    graph = {n: edges for n, (_, edges) in declarations.items()}
    require(
        len(statements) == suite["theorems"]
        and len(graph) == suite["declarations"]
        and sum(map(len, graph.values())) == suite["edges"],
        key + " audit sizes",
    )
    require(closures.keys() == statements.keys() <= graph.keys(), "missing theorem")
    reverse = {n: [] for n in graph}
    for name, edges in graph.items():
        require(len(set(edges)) == len(edges), "duplicate edge")
        for dep in edges:
            require(dep in graph, "unknown dependency")
            reverse[dep].append(name)
    # Each reverse traversal finds all theorems depending on this axiom.
    # This avoids rewalking the full dependency graph for every root.
    axioms = {n for n, (ax, _) in declarations.items() if ax}
    require(axioms <= audit.AXIOMS, "unexpected axiom")
    uses = defaultdict(set)
    for ax in axioms:
        for node in audit.closure(reverse, ax):
            uses[node].add(ax)
    require(
        audit.closure(graph | {None: statements}, None) == graph.keys() | {None},
        "orphan declaration",
    )
    for name, (statement, assumed) in statements.items():
        require(
            statement
            and len(set(assumed)) == len(assumed)
            and len(set(closures[name])) == len(closures[name])
            and set(assumed) == set(closures[name]) == uses[name],
            "axiom closure",
        )
    adapter(key).links(graph, statements, provider)
    return statements, declarations


def read(folder, key):
    path = folder / key
    supervise.directory(path)
    pins = expected(key)
    require({p.name for p in path.iterdir()} == pins.keys(), key + " file set")
    files = {name: bounded(path / name) for name in pins}
    require(hashes(files) == pins, key + " output drift")
    return files


def verify(folder, meta, sources):
    roots = {}
    declarations = {}
    provider = set()
    outputs = {}
    for key in meta["order"]:
        suite = meta["families"][key]
        inputs = assemble(key, suite, sources, outputs)
        data = read(folder, key)
        adapter(key).validate(inputs, data)
        statements, graph = verify_graph(key, suite, data, provider)
        if key == "ReadProvider":
            provider = set(statements)
        for combined, part in [(roots, statements), (declarations, graph)]:
            for name, value in part.items():
                require(
                    combined.setdefault(name, value) == value,
                    "inconsistent overlapping graphs",
                )
        outputs[key] = data
    require(
        (
            len(roots),
            len(declarations),
            sum(len(edges) for _, edges in declarations.values()),
        )
        == (2272, 23963, 476051),
        "M6 union census",
    )
    require(sum(map(len, outputs.values())) == 383, "missing replay output")
    require(bounded(folder / "supplement.log") == SUPPLEMENT, "read boundary controls")


def certificate(meta, bound):
    return supervise.certificate(
        {
            "version": "host-replay-v1",
            "status": "research-only",
            "authorizes_execution": False,
            "policy_review": "pending",
            "binding": bound,
            "scope": "Conditional models. Historical MIR projections and five Rust excerpts are fixture inputs. Current runtime correspondence is unproved.",
            "families": {
                key: {
                    "outputs": expected(key),
                    **{
                        k: v
                        for k, v in suite.items()
                        if k
                        in {
                            "assumptions",
                            "pending",
                            "inputs_sha256",
                            "historical_projection",
                            "version",
                        }
                    },
                }
                for key, suite in meta["families"].items()
            },
            "supplement": sha(SUPPLEMENT),
        }
    )


def check_files(folder, meta, complete):
    supervise.directory(folder)
    names = set(meta["order"]) | {"supplement.log"}
    if complete:
        names.add("manifest.json")
    require({p.name for p in folder.iterdir()} == names, "unexpected host evidence")
    require(bounded(folder / "supplement.log") == SUPPLEMENT, "supplement drift")
    for key in meta["order"]:
        read(folder, key)


def worker(folder, fd):
    service.constrain()
    meta, sources = reviewed()
    before = binding()
    collect(folder, meta, sources)
    require(
        binding() == before and reviewed() == (meta, sources), "changed host inputs"
    )
    result = encode({"binding": sha(encode(before))})
    require(os.write(fd, result) == len(result), "short worker result")


def check_manifest(expected_raw, actual, pin):
    require(
        sha(actual) == pin.hex() and actual == expected_raw, "host manifest mismatch"
    )


def publish(folder, meta, raw, check):
    # publish() creates a private temporary file inside this directory.
    # Check the exact incomplete set before that file exists, then require
    # only the committed set after the no-replace link and cleanup.
    check_files(folder, meta, False)
    supervise.publish(folder, raw, check)
    check_files(folder, meta, True)


def replay(folder, pin):
    meta, sources = reviewed()
    if pin is None:
        folder.mkdir(mode=0o700)
        build_tools()
    else:
        supervise.directory(folder)
    before = binding()
    raw = certificate(meta, before)
    path = folder / "manifest.json"
    with supervisor.deadline(supervisor.WALL_SECONDS) as check:
        if pin is None:
            result = supervisor.supervise(
                [
                    sys.executable,
                    "-ISB",
                    str(Path(__file__).resolve()),
                    str(folder),
                    "--worker",
                ],
                check,
                folder,
            )
            require(result == {"binding": sha(encode(before))}, "wrong worker binding")
        else:
            check_manifest(raw, bounded(path, record.MAX_MANIFEST), pin)
        verify(folder, meta, sources)

        def confirm():
            require(
                reviewed() == (meta, sources) and binding() == before,
                "changed replay inputs",
            )
            check()

        if pin is None:
            publish(folder, meta, raw, confirm)
        else:
            check_files(folder, meta, True)
            confirm()
        require(bounded(path, record.MAX_MANIFEST) == raw, "publication failed")
    print("Inspected" if pin else "Rebuilt", sha(raw))
    print(
        "31 families, 2272 distinct theorem statements. Research only. No execution authority."
    )


if __name__ == "__main__":
    require(Path.cwd() == ROOT, "run from project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--inspect-sha256", type=approval.field)
    modes.add_argument("--worker", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker is not None:
        worker(args.directory, args.worker)
    else:
        replay(args.directory, args.inspect_sha256)
