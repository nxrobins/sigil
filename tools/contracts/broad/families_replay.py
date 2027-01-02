"""Rebuild the fixed offline guest graph, then prove all shared family contracts."""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "guest"))
from legacy import ROOT, model, record, require, sha, wasm

HERE = Path(__file__).resolve().parent
families = wasm.families
observations = families.observations
REVISION = "b4812ae53eea93439ad5dce5a5c26591c31cb697"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

# Static witness roots. Neither import paths nor Lean terms come from reports.
MODULES = {
    "FamilyContract": ("", "Family", "Exact.checks Checks.exact unique agree"),
    "FamilySimulation": ("", "Family.General", "exact_run routes"),
    "FamilyBuffer": ("BufferWasm", "Family.Buffers", "derive reverse upper sort"),
    "FamilyCodec": (
        "Codec",
        "Family.Codecs",
        "derive encode decode same_format malformed round_trip block_saving",
    ),
    "FamilyExpression": (
        "Expressions",
        "Family.Expressions",
        "both valid invalid no_late_output",
    ),
    "FamilyRecursive": ("RecursiveCalls", "Family.Recursion", "parity unpaid"),
    "FamilyResult": ("Fallible", "Family.Parsing", "aligned orders_agree historical"),
}


# Each control changes a proposition in the static proof, keeping all underlying
# bytes, terms, imported witnesses, tactics and steps intact.
MUTATIONS = {
    "FamilyBuffer": (
        "Exact (xs.size+1) 0 (Transform.spec .backwards",
        "Exact xs.size 0 (Transform.spec .backwards",
    ),
    "FamilyCodec": ("(0::xs.toList) (roundTrip", "(1::xs.toList) (roundTrip"),
    "FamilyExpression": ("(fee .compiler xs) (interpret", "0 (interpret"),
    "FamilyRecursive": ("Exact (cost xs) 0", "Exact (cost xs + 1) 0"),
    "FamilyResult": (
        "observed .libraryFirst .aligned xs b m y",
        "observed .libraryFirst .actual xs b m y",
    ),
}

SOURCES = {
    "reverse": Path("tools/task002_reverse.sigil"),
    "upper": Path("tools/task004_uppercase.sigil"),
    "sort": Path("tools/task012_sort_bytes.sigil"),
    "encode": Path("tools/task017_base64.sigil"),
    **{
        n: model.LEAN / "Codec" / (n + ".sigil")
        for n in ("stream_encode", "decode", "stream_decode")
    },
    **{
        n: model.LEAN / "Expressions" / (n + ".sigil") for n in ("compile", "interpret")
    },
    "parity": model.LEAN / "RecursiveCalls/parity.sigil",
    "pair": model.LEAN / "Fallible/pair.sigil",
}


def _lean(work, paths, *args, expect_mismatch=False):
    env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ}
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    with tempfile.TemporaryFile() as log:
        proc = subprocess.run(
            [
                "lean",
                "-t0",
                "-j1",
                "-M1536",
                "-DmaxHeartbeats=800000",
                "-DwarningAsError=true",
                *args,
            ],
            cwd=work,
            env=env,
            stdout=log,
            stderr=subprocess.STDOUT,
            timeout=45,
        )
        log.seek(0)
        data = log.read(65537)
    if expect_mismatch:
        require(
            proc.returncode == 1
            and len(data) <= 65536
            and b"type mismatch" in data.lower(),
            f"missing semantic refusal {args[-1]} {data[:400]!r}",
        )
        return data
    require(
        proc.returncode == 0 and len(data) <= 65536,
        f"family kernel check failed {args[-1]} {data[:800]!r}",
    )
    return data


def _rows(data, names):
    rows = [json.loads(line) for line in data.splitlines()]
    require(
        names
        and len(names) == len(set(names))
        and sorted(k for k, _ in rows) == sorted(names),
        "incomplete theorem closure",
    )
    for _, deps in rows:
        require(
            type(deps) is list and len(deps) == len(set(deps)) and set(deps) <= ALLOWED,
            "unapproved closure",
        )
    return dict(rows)


def _check_graph(out, result):
    """Account for all roots of the fresh M3/M4 replay, including concrete witnesses."""
    m3, m4 = families.manifest(), wasm.manifest()
    report = result["observations"]
    require(
        result["status"] == "research-only"
        and report["status"] == "observations-only"
        and report["manifest"] == families.MANIFEST_SHA
        and report["guest_inputs"] == wasm.MANIFEST_SHA
        and json.loads((out / "wasm/report.json").read_bytes()) == result
        and json.loads((out / "report.json").read_bytes()) == report,
        "replay report mismatch",
    )
    families.inputs({**m3["inputs"], **m4["inputs"]})
    expected = {**m3["audits"], **wasm.extensions.AUDITS}
    logs = {
        name: (out / "objects" / name).with_suffix(".log").read_bytes()
        for name in expected
    }
    total = families.audit(logs, expected)
    require(total == report["theorem_roots"], "incomplete replay")
    witnesses = {
        **families.witnesses.RESULTS,
        **{f"TypedCore/{k}": v for k, v in families.TYPED.items()},
        **{f"Fallible/{k}": v for k, v in families.COMPARISONS.items()},
        **wasm.extensions.RESULTS,
    }
    require(report["witness_logs"] == witnesses, "incomplete witnesses")
    witness_pattern = rb"^'([^']+)' (?:depends on|does not depend on) "
    subjects = (out / "wasm/subjects.log").read_bytes()
    pilot = [k.decode() for k in re.findall(witness_pattern, subjects, re.M)]
    require(
        sha(subjects) == m4["outputs"]["subjects.log"] and len(pilot) == 41,
        "pilot roots",
    )
    pilot_closure = (out / "wasm/Check_Subjects.jsonl").read_bytes()
    _rows(pilot_closure, pilot)
    digests = {"wasm/Subjects.lean": sha(pilot_closure)}
    for name in sorted(logs.keys() | witnesses.keys()):
        if name in logs:
            root = out / "sources"
            key = name.replace("/", "_")
            log = logs[name]
            pattern = rb"^Audited (\S+) "
        else:
            source = out / "examples" / name
            root, key = source.parent, source.name
            log = source.with_suffix(".log").read_bytes()
            require(sha(log) == witnesses[name], "witness drift")
            pattern = witness_pattern
        names = [k.decode() for k in re.findall(pattern, log, re.M)]
        closure = (root / f"Check_{Path(key).stem}.jsonl").read_bytes()
        _rows(closure, names)
        digests[name] = sha(closure)
    return {
        "theorem_roots": total,
        "pilot_roots": len(pilot),
        "witness_modules": len(witnesses),
        "closures": digests,
        "replay": sha((out / "wasm/report.json").read_bytes()),
    }


def _subjects(out, report):
    captures = report["captures"]
    require(set(captures) == set(observations.CAPTURES), "incomplete captures")
    require(SOURCES.keys() == captures.keys(), "source coverage")
    with tempfile.TemporaryDirectory() as temp:
        snapshot = Path(temp)
        observations.sources(snapshot)
        sources = {
            k: sha((snapshot / path).read_bytes()) for k, path in SOURCES.items()
        }
    data = {}
    for name in captures:
        raw = (out / f"{name}.capture").read_bytes()
        require(sha(raw) == captures[name], "changed capture")
        subjects = observations.decode(name, raw, report["compiler"])
        if name == "pair":
            observations.historical_pair(subjects)
        orders = ("libraryFirst", "toolFirst") if name == "pair" else ("default",)
        for order, (rows, csir, guest) in zip(orders, subjects, strict=True):
            width = (len(rows) - 2) // 3

            def fingerprint(row):
                return sha(json.dumps(row, separators=(",", ":")).encode())

            typed, desugared, *air = map(fingerprint, rows)
            data[f"{name}/{order}"] = {
                "scope": "typed-match-lowering-observed-only"
                if name == "pair"
                else "fixed-modeled-guest",
                "capture": captures[name],
                "source": sources[name],
                "typed": typed,
                "desugared": desugared,
                **{f"a{i}": air[i * width : (i + 1) * width] for i in range(3)},
                "csir": sha(csir),
                "inner": sha(guest),
            }
    return data


def _audit(work, paths, module, names):
    # SourceAudit.closures follows both types and bodies through every import.
    roots = ", ".join("`" + name for name in names)
    check = work / f"Check_{module}.lean"
    check.write_text(
        f"import {module}\nimport SourceCore.Reach\nopen Lean\n"
        "run_cmd do\n"
        f"  let roots := #[{roots}]\n"
        "  IO.print (← SourceAudit.closures (← getEnv) roots #[`propext, `Quot.sound, `Classical.choice])\n"
    )
    data = _lean(work, paths, check.name)
    checked = _rows(data, names)
    check.with_suffix(".jsonl").write_bytes(data)
    return checked


# Keep metaprograms out of the dependency chain of the concrete witnesses.
# Never edit the original M3/M4 graph or load objects from an earlier run.
REACH = "SourceCore/Reach.lean"
AUDITS = {
    "RecursiveCalls": (
        "Guest.lean",
        {"RecursiveCalls/Audit.lean", "RecursiveWasm/Audit.lean"},
    ),
    "Fallible": (
        "Guests.lean",
        {"Fallible/Audit.lean", "ResultLowering/Audit.lean", "ResultWasm/Audit.lean"},
    ),
}
WITNESSES = {
    "RecursiveCalls": {
        "Guest.lean": "faad72913a30a0e05f2204fe07194a018a9b90dc6040cc7b96c701190c7ab13d",
        "Observed.lean": "678e8239ac2fd989dc36680f3f520a29e121ee2826921fb2295ae4ec53144c29",
    },
    "Fallible": {
        "Guests.lean": "4d01ac6ade5a41d3fee230fbfb8e273210b90226904c3269e48312e20554d095",
        "New.lean": "c0d244ce32565c57bab1c5d5c7363cdc51039215ed78976e8ffa47c306236daa",
        "Observed.lean": "863257cc24d41fe9398caba725eb2361edbf8bbaaa02d305d0d894e4e46d004e",
    },
}
# Original seven proof records, including all closures and five rejected claims.
PROOFS = "486324ba5bafd250d21b8c8fe814333314c6f33a6ef0ba40ddcc304e56ecb56e"


def _audit_module(dest, name, raw):
    # The pinned Audit modules only import dependencies and run a command.
    # Check that command separately before any dependent can be compiled.
    group = Path(name).parent
    dependency = "Correction" if group.name == "ResultLowering" else "Controls"
    imports = f"import {group}.{dependency}\n".encode()
    header = imports if group.name.startswith("Result") else b"import Lean\n" + imports
    require(
        raw.startswith(header + b"\nopen Lean\n") and raw.count(b"run_cmd do") == 1,
        "unexpected audit layout",
    )
    (dest / name).write_bytes(imports)
    obj = str(Path(name).with_suffix(".olean"))
    require(not _lean(dest, [dest], "-o", obj, name), "unexpected import output")
    check = group / "RunAudit.lean"
    (dest / check).write_bytes(
        b"import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n"
        b"import Lean.DeclarationRange\nimport Lean.ProjFns\n"
        + f"import {group}.Audit\n".encode()
        + raw[len(header) :]
    )
    result = _lean(dest, [dest], str(check))
    require(b"Audited " in result, "missing audit output")
    return result


def _family_paths(out, work, group, inputs):
    if group not in AUDITS:
        paths = [work, out / "objects"]
        if group:
            paths.insert(1, out / "examples" / group)
        return paths

    # Two groups indirectly import the full Lean library. Rebuild their
    # dependent modules in order, including the generated concrete witnesses.
    # Each group owns a distinct Observed.lean. Never mix the two graphs.
    root, audits = AUDITS[group]
    dest = work / ("deps-" + group)
    dest.mkdir(mode=0o700)
    (dest / "lean-toolchain").write_bytes((work / "lean-toolchain").read_bytes())
    built = {}

    def visit(name):
        if name in built:
            return built[name]
        if name in WITNESSES[group]:
            origin = out / "examples" / group
            raw = (origin / name).read_bytes()
            require(sha(raw) == WITNESSES[group][name], "changed witness source")
        else:
            require(name in inputs, "unreviewed family dependency")
            origin = out / "objects"
            raw = inputs[name]
            require(raw == (out / "sources" / name).read_bytes(), "dependency drift")
        # Evaluate every visit before calling any(), including siblings.
        deps = [visit(dep) for dep in families.imports(raw)]
        rebuild = name in audits or any(deps)
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        obj = Path(name).with_suffix(".olean")
        if rebuild:
            if name in audits:
                data = _audit_module(dest, name, raw)
            else:
                path.write_bytes(raw)
                # Keep the largest concrete kernel decisions sequential.
                data = _lean(dest, [dest], "-DElab.async=false", "-o", str(obj), name)
                require(path.read_bytes() == raw, "changed family dependency")
            log = (origin / name).with_suffix(".log")
            require(
                data == (log.read_bytes() if log.exists() else b""),
                "changed family replay log",
            )
        else:
            shutil.copyfile(origin / obj, dest / obj)
        built[name] = rebuild
        return rebuild

    visit(root)
    require(
        all(built.get(k) for k in audits | WITNESSES[group].keys()),
        "incomplete family rebuild",
    )
    return [work, dest]


def _prove(out, work):
    require(
        os.pathsep not in str(work) and os.pathsep not in str(out),
        "Lean path separator",
    )
    work.mkdir(mode=0o700)
    (work / "lean-toolchain").write_bytes((model.LEAN / "lean-toolchain").read_bytes())
    require(_lean(work, [], "--githash").decode().strip() == REVISION, "Lean revision")
    inputs = families.inputs(
        {**families.manifest()["inputs"], **wasm.manifest()["inputs"]}
    )
    reach = work / REACH
    reach.parent.mkdir()
    require(inputs[REACH].startswith(b"import Lean\n"), "unexpected closure header")
    reach.write_bytes(
        b"import Lean.Elab.Command\nimport Lean.Util.FoldConsts\nimport Lean.Data.Json\n"
        + inputs[REACH].removeprefix(b"import Lean\n")
    )
    require(
        not _lean(work, [work], "-o", str(Path(REACH).with_suffix(".olean")), REACH),
        "unexpected closure compiler output",
    )
    # Import the same checked-in general semantics used by the path driver.
    # The bridge theorem quantifies over all valid relations and completed runs.
    simulation = work / "Simulation.lean"
    simulation.write_bytes((HERE / "Simulation.lean.in").read_bytes())
    require(
        not _lean(work, [work], "-o", "Simulation.olean", simulation.name),
        "unexpected simulation output",
    )
    proofs = {}
    for module, (group, namespace, roots) in MODULES.items():
        path = work / (module + ".lean")
        source = HERE / (path.name + ".in")
        text = source.read_bytes()
        require(
            [s.decode() for s in re.findall(rb"^theorem (\S+)", text, re.M)]
            == roots.split(),
            "unreviewed roots",
        )
        path.write_bytes(text)
        paths = _family_paths(out, work, group, inputs)
        require(
            not _lean(work, paths, "-o", module + ".olean", path.name),
            "unexpected Lean output",
        )
        audit = _audit(
            work, paths, module, [namespace + "." + n for n in roots.split()]
        )
        require(source.read_bytes() == path.read_bytes() == text, "proof source drift")
        proofs[module] = {"source": sha(text), "closure": audit}
        if group:
            before, after = MUTATIONS[module]
            require(text.count(before.encode()) == 1, "invalid control")
            mutant = text.replace(before.encode(), after.encode())
            failure = work / ("Fault_" + path.name)
            failure.write_bytes(mutant)
            _lean(work, paths, failure.name, expect_mismatch=True)
            proofs[module]["rejected_claim"] = sha(mutant)
    require(sha(_json(proofs)) == PROOFS, "changed family proof records")
    return proofs


def _checker():
    # Retain the exact local proof driver, its imported legacy helpers and all
    # checked Lean templates. All path selection happens inside the trusted checkout.
    paths = {Path(__file__).resolve(), HERE.parent / "guest/legacy.py"}
    paths.add(HERE / "Simulation.lean.in")
    paths.update(HERE / (module + ".lean.in") for module in MODULES)
    for imported in tuple(sys.modules.values()):
        file = getattr(imported, "__file__", None)
        if file and Path(file).parent == ROOT / "tools/functional":
            paths.add(Path(file))
    return {p.relative_to(ROOT).as_posix(): sha(p.read_bytes()) for p in paths}


def _compose(out, work, result, bundle):
    # Called only after wasm.run and record return. There is no CLI for importing
    # saved evidence, arbitrary Lean, or externally supplied objects.
    graph = _check_graph(out, result)
    subjects = _subjects(out, result["observations"])
    proofs = _prove(out, work)
    require(
        _check_graph(out, result) == graph
        and _subjects(out, result["observations"]) == subjects,
        "changed replay graph",
    )
    return {
        "version": 1,
        "kind": "fixed-family-reproof",
        "authority": False,
        "checker": _checker(),
        "lean": REVISION,
        "compiler": result["observations"]["compiler"],
        "observer_inputs": observations.SOURCES,
        "m3": families.MANIFEST_SHA,
        "m4": wasm.MANIFEST_SHA,
        "guest_legacy": sha(_json(bundle)),
        "graph": graph,
        "subjects": subjects,
        "parser_comparison": {"pre_lt01": "refuted", "aligned": "experimental-only"},
        "proofs": proofs,
    }


def _json(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    target = parser.parse_args().output
    out = target.resolve()
    require(
        Path.cwd() == ROOT
        and not target.is_symlink()
        and not out.exists()
        and os.pathsep not in str(out),
        "fresh workspace output required",
    )
    before = _checker()
    result = wasm.run(out, 2)
    bundle = record(out, result)
    evidence = _compose(out, out / "families", result, bundle)
    require(evidence["checker"] == before, "changed checker inputs")
    for name, item in (("guest-legacy", bundle), ("families", evidence)):
        with (out / (name + ".json")).open("xb") as file:
            file.write(_json(item))
    count = sum(len(p["closure"]) for p in evidence["proofs"].values())
    print(f"Checked {count} family theorems. No execution authority.")


if __name__ == "__main__":
    main()
