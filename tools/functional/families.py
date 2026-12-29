"""Rebuild the M3 proof families in isolation. No invocation or admission authority."""

import argparse
import hashlib
import json
import os
import re
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

import model
import observations
import source
import typed
import witnesses
from baseline import require
from model import LEAN


def sha(data):
    return hashlib.sha256(data).hexdigest()


def imports(raw):
    for module in re.findall(r"^import (\S+)", raw.decode(), re.M):
        if module.split(".")[0] not in {"Lean", "Init", "Std"}:
            yield module.replace(".", "/") + ".lean"


def invoke(root, objects, args, timeout=600):
    result = subprocess.run(
        ["lean", "-s65536", "-DwarningAsError=true", *args],
        cwd=root,
        env={**os.environ, "LEAN_PATH": str(objects)},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=timeout,
    )
    if result.returncode:
        print(result.stdout.decode(errors="replace")[-4000:], flush=True)
        result.check_returncode()
    return result.stdout


def control_inputs(sources):
    # Compile only the reviewed, static Lean test programs and their imports.
    # This excludes generated files, Rust outputs and all guest programs.
    result = {}
    for family in witnesses.CONTROLS:
        seen = set()
        pending = [f"{family}/Controls.lean"]
        while pending:
            name = pending.pop()
            if name not in seen:
                require(name.split("/")[0] in witnesses.CONTROLS, name)
                seen.add(name)
                pending.extend(imports(sources[name]))
        result[family] = sorted(seen)
    return result


def controls(root, objects, plans, expected):
    for family, modules in plans.items():
        binary = objects / (family + "-tests")
        deps = [(objects / name).with_suffix(".o") for name in modules]
        subprocess.run(
            ["leanc", "-O2", *deps, "-o", binary], cwd=root, check=True, timeout=180
        )
        result = subprocess.check_output([binary], cwd=root, timeout=300)
        require(result == expected[family], f"{family} controls")
        (objects / (family + "-tests.log")).write_bytes(result)
        print(result.decode(), end="", flush=True)


def build(root, objects, sources, jobs, native):
    """Read only objects built here. Each imported module must be in the input set."""
    graph = TopologicalSorter()
    for path, data in sources.items():
        deps = list(imports(data))
        require(set(deps) <= sources.keys(), f"unreviewed import in {path}")
        graph.add(path, *deps)
    graph.prepare()

    def compile_one(name):
        dest = (objects / name).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        c = dest.with_suffix(".c")
        args = ["-c", c] if name in native else []
        log = invoke(root, objects, ["-o", dest, *args, name])
        if name in native:
            subprocess.run(
                ["leanc", "-O2", "-c", c, "-o", c.with_suffix(".o")],
                cwd=root,
                check=True,
                timeout=180,
            )
        require(dest.is_file(), name)
        if log:
            dest.with_suffix(".log").write_bytes(log)
        return name, log

    logs = {}
    pending = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            pending.update(
                pool.submit(compile_one, name) for name in sorted(graph.get_ready())
            )
            finished, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in finished:
                name, log = future.result()
                graph.done(name)
                if log:
                    logs[name] = log
                    print(name, log.count(b"Audited "), sha(log), flush=True)
    return logs


MANIFEST_SHA = "a3236c2b4bb3875d090936bc13ad257d06682bac7938a790b473b1729ae12f0a"
MANIFEST = LEAN / "m3-replay.json"
SOURCE_CONTROLS = (
    b"Source bits 2186 same tokens, 5510 refused, 7696 stale records refused\n"
    b"Checked 144 source executions and 9 crossed negative sources\n"
)

# These are checked hypotheses about historical compiler experiments.
# Pre-LT-01 failures remain mandatory historical controls for both orders.
COMPARISONS = {
    "New.lean": "3fd3e5d7e71000f6372aadcd685abd21ff2c9dd8dbdc1dcdf892f8e03b48032c",
    "Guests.lean": "b58ebd23837cec5e7833513316790c6917f172af8440956b48ec62b98148ae52",
    "Bound.lean": "4b8938652b0e73a9ade8557afd761c325f722b23cf2e9515ffecf11a07f5a0b8",
    "All.lean": "222630b3cf2cc9db1090843226d4de2939c4afb71e78f9b0b2c243a9da0c2079",
}
TYPED = {
    "Captured.lean": "bb6236c7747020f7a019727679204377087e834ba76c4cc5cff3e8ba34d3ade4",
    "Images.lean": "68003f3dd4ba623a8b8b31c86f16d56567413b39d89e1803cd1f1a9a7c0f84f3",
}


def manifest():
    data = MANIFEST.read_bytes()
    require(sha(data) == MANIFEST_SHA, "changed M3 manifest")
    return json.loads(data)


def inputs(expected):
    files = {name: (LEAN / name).read_bytes() for name in expected}
    require(
        {name: sha(data) for name, data in files.items()} == expected,
        "unreviewed M3 proof input",
    )
    return files


def snapshot(root, data):
    for name, raw in data.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as f:
            f.write(raw)


def audit(logs, expected):
    actual = {name: [log.count(b"Audited "), sha(log)] for name, log in logs.items()}
    require(
        actual == expected,
        f"changed theorem audits {sorted(set(actual) ^ set(expected))} "
        f"{[k for k in expected if k in actual and actual[k] != expected[k]]}",
    )
    return sum(row[0] for row in actual.values())


def closure(root, objects, module, log):
    """Recompute reachable axioms from types and bodies, including imported proofs."""
    # The caller has already pinned both the module and its complete audit log.
    pattern = (
        r"^Audited (\S+) "
        if b"Audited " in log
        else r"^'([^']+)' (?:depends on|does not depend on) "
    )
    names = re.findall(pattern, log.decode(), re.M)
    ident = module.removesuffix(".lean").replace("/", ".")
    require(names and len(names) == len(set(names)), "empty or duplicate root")
    require(
        all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", n) for n in [ident, *names]),
        "invalid proof name",
    )
    roots = ", ".join("`" + n for n in names)
    proof = (
        f"import {ident}\nimport SourceCore.Reach\n"
        "open Lean\nset_option maxRecDepth 32768\nset_option maxHeartbeats 6000000\n"
        "run_cmd do\n"
        f"  let roots := #[{roots}]\n"
        "  IO.print (← SourceAudit.closures (← getEnv) roots #[`propext, `Quot.sound, `Classical.choice])\n"
    )
    path = root / ("Check_" + ident.replace(".", "_") + ".lean")
    path.write_text(proof)
    data = invoke(root, objects, [path.name])
    rows = [json.loads(line) for line in data.splitlines()]
    require(
        sorted(name for name, _ in rows) == sorted(names), f"incomplete closure {ident}"
    )
    path.with_suffix(".jsonl").write_bytes(data)
    return len(names)


def audit_closures(root, objects, logs, jobs):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        sizes = pool.map(
            lambda name: closure(root, objects, name, logs[name]), sorted(logs)
        )
        return sum(sizes)


def result_examples(files, ordinary):
    """Require the negative half of the historical comparison to match both pre-LT-01 guests."""
    data = {name: files[f"ResultLowering/fixtures/{name}.in"] for name in COMPARISONS}
    for name, (_, _, guest) in zip(
        ("libraryFirst", "toolFirst"), ordinary, strict=True
    ):
        blocks = [list(guest[i : i + 32]) for i in range(0, len(guest), 32)]
        row = f"def {name}Guest := ({blocks} : List Functional.Wasm.Bytes).flatten"
        require(
            data["Guests.lean"].splitlines().count(row.encode()) == 1,
            "changed Result guest",
        )
    return data


def examples(out, compiler, files, jobs, extra=None):
    groups = witnesses.generate(out, compiler)
    groups["TypedCore"] = typed.generate(out / "m2")
    ordinary = observations.decode(
        "pair", (out / "pair.capture").read_bytes(), compiler
    )
    groups["Fallible"].update(
        result_examples(files, observations.historical_pair(ordinary))
    )
    expected = {
        **witnesses.RESULTS,
        **{f"TypedCore/{k}": v for k, v in TYPED.items()},
        **{f"Fallible/{k}": v for k, v in COMPARISONS.items()},
    }

    if extra:
        for group, additions in extra.generate(out, compiler).items():
            modules = groups.setdefault(group, {})
            require(not (modules.keys() & additions.keys()), "duplicate witness")
            modules.update(additions)
        require(not (expected.keys() & extra.RESULTS.keys()), "replaced M3 witness")
        expected.update(extra.RESULTS)

    def check(family):
        # Several groups use the same Lean module names for different data.
        root = out / "examples" / family
        sources = groups[family]
        snapshot(root, {"lean-toolchain": files["lean-toolchain"], **sources})
        search = os.pathsep.join([str(root), str(out / "objects")])
        results = {}
        for name, raw in sources.items():
            path = root / name
            key = f"{family}/{name}"
            log = invoke(root, search, ["-o", path.with_suffix(".olean"), name])
            path.with_suffix(".log").write_bytes(log)
            require(
                path.read_bytes() == raw and sha(log) == expected[key], f"changed {key}"
            )
            closure(root, search, name, log)
            results[key] = sha(log)
        print(f"{family}: {len(results)} witness modules verified", flush=True)
        return results

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = {k: v for group in pool.map(check, groups) for k, v in group.items()}
    require(results == expected, "incomplete concrete proofs")
    return results


def refusal_checks(out, compiler):
    """A changed issuer, altered payload or broken framing must stop each comparison."""
    for name in observations.CAPTURES:
        data = (out / f"{name}.capture").read_bytes()
        require(data.count(compiler.encode()) == 1, "ambiguous capture identity")
        changed = data.replace(compiler.encode(), observations.PREVIOUS)
        for raw in (
            changed,
            data[:-1],
            data + b"x",
            data[:100] + bytes([data[100] ^ 1]) + data[101:],
        ):
            try:
                observations.decode(name, raw, compiler)
            except ValueError:
                continue
            raise ValueError(f"accepted edited {name} record")


def closure_control(root, objects):
    # No object is produced from this planted assumption.
    path = root / "Planted.lean"
    path.write_text(
        "import SourceCore.Reach\nopen Lean\n"
        "axiom planted : False\n"
        "theorem hidden : True := False.elim planted\n"
        "theorem exposed : True := hidden\n"
        "run_cmd do\n"
        "  IO.print (← SourceAudit.closures (← getEnv) #[`exposed] #[`propext, `Quot.sound, `Classical.choice])\n"
    )
    probe = subprocess.run(
        ["lean", "-DwarningAsError=true", path.name],
        cwd=root,
        env={**os.environ, "LEAN_PATH": str(objects)},
        capture_output=True,
        timeout=120,
    )
    log = probe.stdout + probe.stderr
    (objects / "refusal.log").write_bytes(log)
    require(
        probe.returncode == 1 and b"unapproved axiom planted" in log,
        "assumption control",
    )


def run(out, jobs, *, guest=None):
    out = out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    reviewed = manifest()
    files = inputs(reviewed["inputs"])
    if guest:
        extra, extension = guest
        require(not (files.keys() & extension["inputs"].keys()), "replaced M3 inputs")
        files.update(inputs(extension["inputs"]))
    compiler = model.run(out / "m2")
    captures = observations.run(out, compiler)
    refusal_checks(out, compiler)
    root = out / "sources"
    objects = out / "objects"
    sources = {k: v for k, v in files.items() if k.endswith(".lean")}
    generated = source.generate(out / "m2")
    require(
        {k: sha(v) for k, v in generated.items()} == reviewed["generated"],
        "changed source witnesses",
    )
    sources.update(generated)
    snapshot(root, {"lean-toolchain": files["lean-toolchain"], **sources})
    plans = control_inputs(sources)
    expected_controls = dict(witnesses.CONTROLS)
    expected_audits = dict(reviewed["audits"])
    if guest:
        require(
            not (expected_audits.keys() & extra.AUDITS.keys()), "replaced M3 audits"
        )
        require(
            not (expected_controls.keys() & extra.CONTROLS.keys()),
            "replaced M3 controls",
        )
        expected_audits.update(extra.AUDITS)
        expected_controls.update(extra.CONTROLS)
        plans["BufferWasm"] = extension["native"]
        require(
            set(plans["BufferWasm"]) <= files.keys(), "unexpected native dependency"
        )
    logs = build(root, objects, sources, jobs, set().union(*plans.values()))
    total = audit(logs, expected_audits)
    require(
        audit_closures(root, objects, logs, jobs) == total,
        "incomplete dependency traversal",
    )
    closure_control(root, objects)
    controls(root, objects, plans, expected_controls)
    tested = invoke(root, objects, ["--run", "SourceTests.lean"])
    require(tested == SOURCE_CONTROLS, "incomplete source checks")
    (objects / "source-tests.log").write_bytes(tested)
    print(tested.decode(), end="", flush=True)
    results = examples(out, compiler, files, jobs, extra if guest else None)
    model.records(out / "m2")
    require(
        {k: sha((out / f"{k}.capture").read_bytes()) for k in captures} == captures,
        "changed capture during replay",
    )
    require(
        manifest() == reviewed
        and inputs(reviewed["inputs"]) == {k: files[k] for k in reviewed["inputs"]},
        "M3 files changed during replay",
    )
    require(
        all((root / k).read_bytes() == v for k, v in sources.items()),
        "changed snapshot",
    )
    report = {
        "status": "observations-only",
        "compiler": compiler,
        "manifest": MANIFEST_SHA,
        "modules": len(sources),
        "theorem_roots": total,
        "captures": captures,
        "witness_logs": results,
        "ordinary_result_parser": "typed rows matched, current lowering observed only",
        "pre_lt01_result_parser": "refuted in both module orders",
        "result_comparison": "frozen experimental inputs only",
    }
    if guest:
        report["guest_inputs"] = sha((LEAN / "m4-replay.json").read_bytes())
        require(
            inputs(extension["inputs"]) == {k: files[k] for k in extension["inputs"]},
            "changed M4 inputs",
        )
    (out / "report.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n"
    )
    print(
        f"Verified {total} theorem roots and {len(results)} witness modules.",
        flush=True,
    )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=3)
    args = parser.parse_args()
    run(args.output, args.jobs)
