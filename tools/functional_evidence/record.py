"""Bind one research manifest to a reviewed pilot and local checked proof inputs."""

import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

import admission
import approval
import companion
import endpoint as model
import tomllib
from baseline import require
from model import check_tests
from supervisor import bounded, encode

from functional_evidence import audit, service
from functional_evidence.audit import sha

VERSION = "sigil-functional-service-evidence-v1"
MAX_MANIFEST = 512 << 10
MAX_WORKER = 512 << 20
PILOT_INPUTS = "50f2b782ffd94b2af3edcb68f505be31ba10a899a7d6d9c5c2965f254ce8452f"
ARTIFACTS = "afbe588b257f5892dcde594068996061952f679d336a5b4eafeb01e79b4a45b2"
STABLE = "0f4b82e9872b7bd2a27b68e847fa76fae2ba71b13c2815cd6f798f521891f4a0"
RUNTIME = {
    "darwin-arm64-external": "d54cbfe5f605274b51e52dd7e31431ad829d29e20f5fa52319f9a877994c80b5",
    "linux-x86_64-address-space": "d6afd687d8ed23d620e7d061f9f1305650b20ba4f9baf390cb6733025591ffbe",
}
DECISIONS = {"echo": (688, 0), "line": (467, 565), "advance": (467, 565)}
TEST_NAMES = "caf0be9591217ec194e3281effbe327afd575e047692ebb74f6aaa02654d3189"
TESTS = {
    "identity": 3,
    "solver-off": 3,
    "solver-on": 6,
    "associations": 3,
    "gates": 3,
    "parity": 1,
    "pipeline": 1,
    "launcher": 19,
    "isolation": 10,
}
SECTION = (
    "source_name",
    "source",
    "provider",
    "typed",
    "desugared",
    "air",
    "a1",
    "a2",
    "csir_v9",
    "profile",
    "entry",
    "inner",
    "outer",
)
IMPLEMENTATION = (
    "audit.py",
    "child.py",
    "Inventory.lean",
    "record.py",
    "replay.py",
    "service.py",
    "transport.py",
    "self_test.py",
    "supervise.py",
)
COMMAND = Path("tools/validate_functional_evidence.py")
ASSUMPTIONS = (
    "Operator-supplied pilot pin, public classification, policy and authenticity",
    "Trusted checkout, dependencies, tools, Lean kernel and compiled evaluators",
    "Validated compiler capture and correspondence of observed Rust operations",
    "Truthful clock, private FIFO, loader, worker isolation, host and Wasmtime",
    "Paired public failure classes or completed in-policy receives, shared deterministic launcher",
)
PENDING = (
    "independent-release-provenance",
    "aggregate-memory-and-external-enforcement",
    "cross-platform-and-timing-evidence",
    "production-admission-and-replica-retirement",
    "concurrent-observations-and-logs",
    "source-and-general-library-correspondence",
    "real-effects-actors-and-native-machine-code",
    "v9-release-gates",
)


def image_hash(path):
    # The operator supplies a local file. Never launch a program named by evidence.
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as f:
        before = os.fstat(fd)
        require(
            stat.S_ISREG(before.st_mode) and 0 < before.st_size <= MAX_WORKER,
            "bad worker file",
        )
        digest = hashlib.sha256()
        left = before.st_size
        while left:
            part = f.read(min(left, 1 << 20))
            require(part, "short worker")
            left -= len(part)
            digest.update(part)
        after = os.fstat(fd)
        require(
            not f.read(1)
            and before.st_size == after.st_size
            and before.st_mtime_ns == after.st_mtime_ns,
            "changed worker file",
        )
        return digest.hexdigest()


def toolchain():
    def lean(flag):
        return subprocess.check_output(
            ["lean", flag], cwd=model.LEAN, text=True, timeout=10
        ).strip()

    prefix = Path(lean("--print-prefix"))
    return {
        "lean": lean("--version"),
        "lean_executable_sha256": image_hash(prefix / "bin/lean"),
        "python": sys.version,
        "python_executable_sha256": image_hash(Path(sys.executable).resolve()),
        "lake_lock_sha256": sha(bounded(model.LEAN / "lake-manifest.json")),
        "cargo_lock_sha256": sha(bounded(Path("Cargo.lock"))),
    }


def check_isolation(rows, names, worker):
    require(len(rows) == 11 + len(names), "isolation line count")
    require(
        rows[:4]
        == [
            "",
            "successes:",
            "",
            "---- every_pilot_decision_matches_across_processes stdout ----",
        ]
        and rows[7:]
        == [
            f"isolated worker {worker} signed decisions {list(DECISIONS.values())}",
            "",
            "",
            "successes:",
            *["    " + name for name in names],
        ],
        "isolation identity or inventory",
    )
    seen = set()
    for row in rows[4:7]:
        match = re.fullmatch(
            r"(echo|line|advance) fresh workers, ([0-9]{3}) completions, "
            r"microseconds p50 ([1-9][0-9]{0,18}) p95 ([1-9][0-9]{0,18}) maximum ([1-9][0-9]{0,18})",
            row,
        )
        require(match, "isolation timing")
        name, count, median, tail, maximum = match.groups()
        require(
            count == str(DECISIONS[name][0])
            and int(median) <= int(tail) <= int(maximum),
            "isolation samples",
        )
        seen.add(name)
    require(seen == DECISIONS.keys(), "isolation subjects")


def check_log(key, data, worker=None):
    text = data.decode()
    n = TESTS[key]
    names = sorted(re.findall(r"^test (\S+) \.\.\. ok$", text, re.MULTILINE))
    check_tests(text, key, n, names)
    rows = text.split("\n")
    require(
        rows[:2] == ["", f"running {n} test" + ("s" if n != 1 else "")],
        "wrong test start",
    )
    require(
        sorted(rows[2 : 2 + n]) == [f"test {name} ... ok" for name in names],
        "wrong test body",
    )
    output = rows[2 + n : -4]
    if key == "isolation":
        check_isolation(output, names, worker)
    else:
        require(not output, "extra test output")
    filtered = {
        "identity": 488,
        "associations": 488,
        "pipeline": 10,
        "launcher": 91,
    }.get(key, 0)
    summary = f"test result: ok. {n} passed; 0 failed; 0 ignored; 0 measured; {filtered} filtered out; finished in "
    require(
        rows[-4] == ""
        and rows[-2:] == ["", ""]
        and re.fullmatch(
            re.escape(summary) + r"(0|[1-9][0-9]{0,5})\.[0-9]{2}s", rows[-3]
        ),
        "wrong test summary",
    )
    return names


def check_runtime(target, claimed, actual):
    require(
        target in RUNTIME and claimed == actual == RUNTIME[target],
        "changed target or runtime dependencies",
    )


def invocation(seals):
    expected = []
    for key, (ok, refused) in DECISIONS.items():
        count = ok + refused
        cp = seals[key]
        expected.append(
            f"{key} matched {count} fresh invocations, initialization charge 0\n"
            f"matched {count} restricted invocations\n"
            f"reviewed {ok} completions and {refused} refusals\n"
            f"deployed {ok} completions and {refused} refusals\n"
            f"companion {cp.hex()}\n"
        )
    return "".join(expected).encode()


def pilot_results(pilot, report, live):
    # Fix all non-timing bytes for this reviewed cohort, including refusals.
    # Check variable-time test logs separately with a closed inventory.
    stable = {
        k: v
        for k, v in report["evidence"].items()
        if k not in {t + ".log" for t in TESTS}
    }
    require(sha(encode(report["artifacts"])) == ARTIFACTS, "changed pilot artifacts")
    actual = bounded(pilot / "invocation.log")
    require(
        actual == invocation(live) and stable["invocation.log"] == sha(actual),
        "wrong invocation results",
    )
    # Regenerate the frozen observation separately. The exact live digest
    # remains in pilot_files and the real companions in the Lean fixtures.
    stable["invocation.log"] = sha(invocation(service.reference(live)))
    target = report["isolated_target"]
    runtime = bounded(pilot / "runtime-dependencies.json")
    require(target == model.profile_target(), "pilot host differs")
    check_runtime(target, stable.pop("runtime-dependencies.json"), sha(runtime))
    require(sha(encode(stable)) == STABLE, "changed pilot evidence")
    deps = json.loads(runtime)
    sizes = {"default": 167, "solver": 169, "functional-pilot": 172}
    require(deps.keys() == sizes.keys(), "runtime profiles")
    for key, n in sizes.items():
        names = deps[key]
        require(
            len(names) == n
            and names == sorted(set(names))
            and "ring" in names
            and ("sigil-compiler" in names) == (key == "functional-pilot")
            and all((name in names) == (key != "default") for name in ("z3", "z3-sys")),
            "runtime dependencies",
        )
    return {
        "runtime_dependency_counts": sizes,
        "decisions": {
            k: {"completed": ok, "refused": refused}
            for k, (ok, refused) in DECISIONS.items()
        },
    }


def rust_tests(pilot, report):
    tests = {}
    for key in TESTS:
        name = key + ".log"
        data = bounded(pilot / name)
        require(report["evidence"][name] == sha(data), "wrong test log")
        tests[key] = check_log(key, data, report["isolated_worker"])
    require(sha(encode(tests)) == TEST_NAMES, "changed test identity")
    return tests


def subject(pilot, report, key):
    bundle = bounded(pilot / f"{key}.bundle", 4 << 20)
    parts = model.split_record(bundle)
    source = bounded(approval.SOURCES[key], 65536)
    host = bytes.fromhex(bounded(model.HOST).decode())
    require(
        parts[1] == approval.NAME and parts[2] == source and parts[3] == host,
        "source or host drift",
    )
    for tag, label in {6: "air", **model.STAGES}.items():
        require(parts[tag] == bounded(pilot / f"{key}.{label}"), "changed stage")
    require(
        parts[11][:2] == b"\0\x08" and parts[12] and parts[13] == b"", "entry shape"
    )
    cp = bounded(pilot / f"{key}.fcp", 189)
    require(
        cp[:29] == companion.header(key) and cp[29:61] == approval.digest(bundle),
        "companion mismatch",
    )
    return {
        "theorem": "service_" + key,
        "premise": f"Functional.Wasm.Binding.verify record_{key} = true",
        "contract": "echo" if key == "echo" else "first-line-through-LF",
        "source_path": str(approval.SOURCES[key]),
        "record_sha256": sha(bundle),
        "sections": {
            label: {"bytes": len(parts[i]), "sha256": sha(parts[i])}
            for i, label in enumerate(SECTION, 1)
        },
        "companion_sha256": sha(cp),
        "stable_v9_sha256": report["evidence"][key + ".v9"],
        "generation": 1,
        "public_bytes": 4096,
        "ceiling": 2**64 - 1,
        "minimum_fuel": "0" if key == "echo" else "input_length+1",
        "grants": [],
    }


def reviewer_inputs(sources):
    folder = Path("tools/functional_evidence")
    package = {folder / f for f in IMPLEMENTATION}
    actual = {p for p in folder.rglob("*") if p.suffix in {".py", ".lean"}}
    require(actual == package, "changed validator file set")
    paths = package | {COMMAND, service.transport.REVIEW}
    paths.update(model.LEAN / name for name in sources)
    return {str(p): sha(bounded(p)) for p in sorted(paths)}


def bind(pilot, pin, worker):
    report = approval.reviewed(pilot, pin)
    require(
        report["status"] == "research-only" and report["input_digest"] == PILOT_INPUTS,
        "unreviewed pilot inputs",
    )
    require(
        len(report["proof_inputs"]) == 789
        and len(report["artifacts"]) == 44
        and len(report["evidence"]) == 22
        and len(report["companions"]) == 3,
        "pilot counts",
    )
    require(report["isolated_worker"] == "sha256:" + image_hash(worker), "wrong worker")
    sources = service.libraries(report)
    live = service.companions(pilot, report)
    with tempfile.TemporaryDirectory() as name:
        generated, _ = service.fixtures(pilot, Path(name), live)
    engine = tomllib.loads(bounded(model.ENGINE).decode())
    return {
        "commit": report["commit"],
        "platform": report["isolated_target"],
        "compiler_identity": report["compiler"],
        "toolchain": toolchain(),
        "report_sha256": pin.hex(),
        "pilot_input_sha256": report["input_digest"],
        "pilot_files": {
            **report["artifacts"],
            **report["evidence"],
            **report["companions"],
        },
        "service_fixtures": {
            name: sha(generated[name]) for name in ("Concrete.lean", "fixtures.sha256")
        },
        "retained_pilot_results": pilot_results(pilot, report, live),
        "pilot_tests": rust_tests(pilot, report),
        "worker": report["isolated_worker"],
        "profile_sha256": model.ENGINE_SHA256,
        "entry": {
            k: engine[k]
            for k in (
                "entry",
                "function_index",
                "ring",
                "signature",
                "profile",
                "profile_fingerprint",
                "external_grants",
                "versions",
            )
        },
        "proof_and_validator_inputs": reviewer_inputs(sources),
        "subjects": {key: subject(pilot, report, key) for key in audit.SUBJECTS},
    }


def decision_counts(calls):
    outcomes = [line.split()[4] for line in calls]
    counts = {
        key: outcomes.count(key) for key in ("ok", "rejected", "assumptions_unmet")
    }
    require(
        counts == {"ok": 75, "rejected": 327, "assumptions_unmet": 30},
        "decision coverage",
    )
    return counts


def check_outputs(logs, binding):
    require(logs.keys() == service.OUTPUTS.keys(), "output set")
    # binding is recomputed by the supervisor, never read from the submitted manifest.
    live = binding["service_fixtures"]
    require(live.keys() == {"Concrete.lean", "fixtures.sha256"}, "fixture inventory")
    for name, digest in {
        **live,
        "build.log": service.BUILD,
        "concrete.log": service.EVALUATED,
        "audit.log": sha(service.CENSUS),
        "refusal.log": sha(service.BAD),
    }.items():
        require(sha(logs[name]) == digest, "changed output " + name)
    text = logs["concrete.log"].decode()
    calls = admission.check(text)
    counts = decision_counts(calls)
    rows = text.splitlines()
    expected = [
        f"Stream {k}-{i} 3 complete schedules and 27 faults matched"
        for k in audit.SUBJECTS
        for i in range(7)
    ]
    require([r for r in rows if r.startswith("Stream ")] == expected, "stream coverage")
    for k, (steps, first, second) in model.RAW.items():
        require(
            rows.count(f"Raw {k} steps {steps} sites {first}/{second}, three refusals")
            == 1,
            "raw binding",
        )
    roots = audit.verify(logs["statements.jsonl"], logs["dependencies.jsonl"])
    return {
        "roots": roots,
        "declarations": 15421,
        "modules": 157,
        "runtime_record_checks": len(model.RAW),
        "invalid_proof_refusals": 1,
        "call_decisions": len(calls),
        "outcomes": counts,
        "admission_faults": 24 * len(audit.SUBJECTS),
        "fixture_files": 133,
        "stream_successes": len(expected) * 3,
        "stream_faults": len(expected) * 27,
    }


def measurements(value):
    require(
        type(value) is dict and value.keys() == {"wall_ns", "largest_child_rss_bytes"},
        "measurement fields",
    )
    for key, maximum in (
        ("wall_ns", service.LIMITS["wall_seconds"] * 10**9),
        ("largest_child_rss_bytes", 2**63),
    ):
        require(type(value[key]) is int and 0 < value[key] < maximum, "invalid " + key)
    return value


def manifest(binding, logs, metrics):
    return {
        "schema": VERSION,
        "scope": "Public pilot, conditional modeled Wasm service",
        "status": "research-only",
        "authorizes_execution": False,
        "release_eligible": False,
        "pending": list(PENDING),
        "assumptions": list(ASSUMPTIONS),
        "limits": service.LIMITS,
        "measurements": measurements(metrics),
        "binding": binding,
        "checked": check_outputs(logs, binding),
        "retained": {
            name: {"bytes": len(data), "sha256": sha(data)}
            for name, data in logs.items()
        },
    }
