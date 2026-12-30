"""Check fresh M1 compiler observations against the M2 AIR proofs and refutations."""

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

import tomllib
from baseline import require

LEAN = Path("proofs/lean")
FEATURE = "functional-capture"
ENGINE = Path("crates/sigil-compiler/src/functional/engine-v1.toml")
ENGINE_SHA256 = "8c9fc0ff2c4e30ca551cb58155507bf2a0fc814f8213aaa1502a25aa77f8d472"
HOST = Path("docs/formal/functional/host-v1.hex")

# Independent of the exporter. A changed compiler or record requires review.
EXPECTED = {
    "echo.air": "7996dcbd43c7eff0e7b8defe87e3470351108e38938c00762574238873e0d9fc",
    "echo.bundle": "d2683bebd455cc967a98a982347d82ed4a495ffeff51c0da02dd61a361219cb5",
    "line.air": "a01a6c0b79a35db790e5f4ce4175366da4a003f19b13c9fa641be9035cc5b978",
    "line.bundle": "ca0033cfad3a1fcba7791c1eccc46b2e0ff307172c653c7f7fec891ceadc7f73",
    "advance.air": "b9de02d9bfdfaedb20045d5136e70eb2b9e016ffedf8206d274f8f700478cdf2",
    "advance.bundle": "26130462ed5dc03868c080389c681b4beac5f139a7e74b99db3b4f3f06877f89",
    "omit.air": "71f8e251ddc4d50b23caa06e917363b4d93dedd8fbf8965b0336147915c2ab23",
    "omit.bundle": "85f29d642af0eced1667378ed2d61376cbde1fd4ba255983c28ea402336f5b1e",
    "empty.air": "2c8b2b529b4e94ca9073591ddb4dbfebaf31d66b68793faaa4277d0bfb540b70",
    "empty.bundle": "9ffb9d689bc2a0a006a252aece5a0d9eac3e2f620fd7092fce9d01d85c1ae010",
    "stuck.air": "ca986f6bd08100d5fa56502da110d5d23ce6085d28527caa2adc536bdd61afdc",
    "stuck.bundle": "767dfec329bbf81f776f52418adbf0f1ecd4655b76cdcd3ed3cb912fd3ba9502",
    "error.rejected": "cedc46bb6539877acb59cd41a0f50e94dce88390e01edba2abcbf8bf248a2eec",
    "trap.rejected": "b393544c3d9553c334ca858b9bade1bb9671796cf9269eff6be35b1a594a0c0d",
}
SUBJECTS = {
    "echo": "echo",
    "line": "lineCode .normal",
    "advance": "lineCode .early",
    "omit": "wrongCode .omit",
    "empty": "wrongCode .empty",
    "stuck": "wrongCode .stuck",
    "error": "wrongCode .error",
    "trap": "wrongCode .trap",
}
DIAGNOSTICS = {"error", "trap"}
AUDIT_HASHES = {
    "axioms.log": "02204a2b95d72fde485061a0db064ee497487a7686a226d2c8f8115eb370cfad",
    "dependencies.json": "1d04a85821898134f76bf34069ee13a6f013a5b8bf7a46298d42bde8f18cafc5",
    "Subjects.lean": "b1c39593fd94fff912afe5b2f92e5da07de42eac54e9c15216cce98bda97edf0",
    "replay.log": "4aedc4fe07e6266b79d3dde61998315e62bdc97380e9779ea7dfb83c2e876a44",
}


def check_profile(raw, host, locked):
    require(hashlib.sha256(raw).hexdigest() == ENGINE_SHA256, "unreviewed engine")
    engine = tomllib.loads(raw.decode())
    require(hashlib.sha256(host).hexdigest() == engine["profile_fingerprint"], "host")
    require(engine["status"] == "observation-only", "claim change")
    # Follow direct dependency edges. Wasmtime also pulls in newer versions
    # of wasmparser and wasm-encoder that are not the compiler's versions.
    versions = engine["versions"]
    for parent, children in {
        "sigil-compiler": ["wasmparser", "wasm-encoder"],
        "sigil-runtime": ["wasmparser", "wasmtime"],
        "wasmtime": ["wasmtime-environ", "wasmtime-internal-cranelift"],
    }.items():
        (owner,) = [
            p
            for p in locked
            if p["name"] == parent
            and (parent not in versions or p["version"] == versions[parent])
        ]
        for child in children:
            candidates = [p for p in locked if p["name"] == child]
            (edge,) = [d for d in owner["dependencies"] if d.split(" ", 1)[0] == child]
            (target,) = [
                p
                for p in candidates
                if edge == child or edge == f"{child} {p['version']}"
            ]
            require(target["version"] == versions[child], f"unpinned {parent}/{child}")
    return engine


def profile():
    return check_profile(
        ENGINE.read_bytes(),
        bytes.fromhex(HOST.read_text()),
        tomllib.loads(Path("Cargo.lock").read_text())["package"],
    )


def check_tests(text, key, count, required):
    require(
        re.findall(r"test result: ok\. (\d+) passed; 0 failed; 0 ignored;", text)
        == [str(count)],
        key,
    )
    passed = re.findall(r"^test (\S+) \.\.\. ok$", text, re.MULTILINE)
    require(len(passed) == len(set(passed)) == count, f"{key} test inventory")
    require(
        len(required) == count and set(required) == set(passed),
        f"{key} changed required tests",
    )


def run_tests(out, key, package, features, args, count, required):
    cmd = [
        "cargo",
        "test",
        "--locked",
        "--release",
        "-p",
        package,
        "--features",
        features,
        *args,
    ]
    # Inspect captured harness output only after Cargo exits successfully.
    path = out / (key + ".log")
    with path.open("xb") as log:
        subprocess.run(cmd, stdout=log, check=True, timeout=2400)
    text = path.read_text()
    print(text, flush=True)
    check_tests(text, key, count, required)


def build_example(package, features, name):
    build = subprocess.check_output(
        [
            "cargo",
            "build",
            "--locked",
            "--release",
            "--message-format=json",
            "-p",
            package,
            "--features",
            features,
            "--example",
            name,
        ],
        text=True,
        timeout=2400,
    )
    (example,) = [
        item["executable"]
        for item in map(json.loads, build.splitlines())
        if item.get("executable") and item["target"]["name"] == name
    ]
    return example


def rust(out):
    capture = [
        "captures_and_replays_only_fresh_solver_subjects",
        "rejections_and_diagnostics_survive_observation",
        "identical_results_do_not_excuse_secret_ct_control_flow",
    ]
    run_tests(
        out,
        "identity",
        "sigil-compiler",
        FEATURE,
        ["--lib", "package::compiler_identity_coverage_tests::"],
        3,
        [
            "package::compiler_identity_coverage_tests::" + name
            for name in (
                "compiler_identity_records_capture_configuration",
                "compiler_identity_covers_every_compiler_source_exactly_once",
                "solver_feature_flip_changes_compiler_identity",
            )
        ],
    )
    run_tests(
        out,
        "solver-off",
        "sigil-compiler",
        FEATURE,
        ["--no-default-features", "--test", "functional_capture"],
        3,
        capture,
    )
    run_tests(
        out,
        "solver-on",
        "sigil-compiler",
        FEATURE,
        ["--test", "functional_capture"],
        6,
        [
            *capture,
            "malformed_or_stale_data_cannot_replay",
            "unsupported_profiles_and_operations_are_named",
            "refinement_observations_bypass_both_verdict_caches",
        ],
    )
    run_tests(
        out,
        "associations",
        "sigil-compiler",
        FEATURE,
        ["--lib", "functional::artifact::"],
        3,
        [
            "functional::artifact::stale_subjects_fail_before_use",
            "functional::artifact::binding::tests::independent_associations_reject_projection_drift",
            "functional::artifact::wasm::tests::import_entry_code_and_profile_are_independently_checked",
        ],
    )
    run_tests(
        out,
        "parity",
        "sigil-runtime",
        "solver,sigil-compiler/solver,sigil-compiler/functional-capture",
        ["--test", "functional_capture"],
        1,
        ["observation_preserves_m0_decisions_diagnostics_and_both_modules"],
    )
    run_tests(
        out,
        "gates",
        "sigil-compiler",
        FEATURE,
        ["--test", "formal_rollout_contract"],
        3,
        [
            "required_ci_keeps_proof_scaling_and_solver_pressure",
            "v8_constructor_manifest_is_an_exact_numeric_inventory",
            "v9_integration_cannot_silently_retire_the_dual_gates",
        ],
    )
    run_tests(
        out,
        "pipeline",
        "sigil-runtime",
        "solver",
        [
            "--test",
            "soundness_contract",
            "compiler_security_pipeline_is_complete_and_ordered",
        ],
        1,
        ["compiler_security_pipeline_is_complete_and_ordered"],
    )
    example = build_example("sigil-compiler", FEATURE, "functional_export")
    compiler = subprocess.check_output(
        [example, "compiler-identity"], text=True, timeout=180
    ).strip()
    require(re.fullmatch(r"sha256:[0-9a-f]{64}", compiler), "compiler identity")
    for name in SUBJECTS:
        forms = ["rejected"] if name in DIAGNOSTICS else ["air", "bundle"]
        for form in forms:
            data = subprocess.check_output([example, name, form], timeout=180)
            (out / f"{name}.{form}").write_bytes(data)
    return compiler


def fields(raw):
    """Decode only the outer framing. Never reconstruct compiler objects."""
    require(len(raw) <= 4 << 20 and raw[:9] == b"SIGIL-FC\x01", "artifact version")
    at = 9
    sections = {}
    for tag in range(1, 14):
        require(at + 5 <= len(raw) and raw[at] == tag, f"tag {tag}")
        size = int.from_bytes(raw[at + 1 : at + 5], "little")
        at += 5
        require(at + size <= len(raw), f"length {tag}")
        sections[tag] = raw[at : at + size]
        at += size
    require(at == len(raw), "trailing bytes")
    return sections


def records(out):
    hashes = {}
    for name in SUBJECTS:
        if name in DIAGNOSTICS:
            for ext in ("air", "bundle"):
                require(not (out / f"{name}.{ext}").exists(), "diagnostic admitted")
            key = f"{name}.rejected"
            hashes[key] = hashlib.sha256((out / key).read_bytes()).hexdigest()
            continue
        raw = (out / f"{name}.bundle").read_bytes()
        air = (out / f"{name}.air").read_bytes()
        parts = fields(raw)
        require(parts[1] == b"pilot.sigil", "source name")
        require(parts[3] == bytes.fromhex(HOST.read_text()), "host profile")
        require(parts[4] == parts[5], "changed typed program")
        require(parts[6] == air == parts[7], "AIR association")
        require(parts[11][:2] == bytes([0, 8]), "inner entry")
        require(parts[12].startswith(b"\0asm") and not parts[13], "ring selection")
        hashes[f"{name}.air"] = hashlib.sha256(air).hexdigest()
        hashes[f"{name}.bundle"] = hashlib.sha256(raw).hexdigest()
    require(hashes == EXPECTED, "changed M2 subject")
    return hashes


def literal(key, data):
    chunks = [list(data[i : i + 40]) for i in range(0, len(data), 40)]
    return f"def {key} : List UInt8 := ({chunks} : List (List UInt8)).flatten"


def subjects(out):
    """Only unsigned decimal byte literals cross into the generated proof."""
    rows = [
        "import Functional.Pilot.Reject",
        "open Functional Functional.Pilot",
        "set_option maxRecDepth 4096",
    ]
    for name, program in SUBJECTS.items():
        form = "rejected" if name in DIAGNOSTICS else "air"
        rows.append(literal(f"raw_{name}", (out / f"{name}.{form}").read_bytes()))
        rows.append(f"theorem exact_{name} : encode ({program}) = raw_{name} := by rfl")
        rows.append(f"#print axioms exact_{name}")
    return "\n".join(rows) + "\n"


def checked_write(out, name, text):
    data = text.encode()
    require(hashlib.sha256(data).hexdigest() == AUDIT_HASHES[name], f"changed {name}")
    (out / name).write_bytes(data)


def dependencies(rows):
    graph = {}
    for row in rows:
        name, direct = json.loads(row)
        require(name not in graph, f"duplicate declaration {name}")
        graph[name] = direct
    require(
        all(d in graph for deps in graph.values() for d in deps), "missing declaration"
    )
    for root, required in {
        "Pilot.checkLine_sound": [
            "decode",
            "Pilot.firstLine",
            "Pilot.conditions_sound",
            "Pilot.line_correct",
            "Pilot.verifiedScan",
            "Pilot.reach",
            "Pilot.scan_sound",
        ],
        "Pilot.echo_correct": ["decode", "Pilot.echo_steps", "Pilot.packed_output"],
        "Pilot.wrong_rejected": ["Pilot.bad_run", "Pilot.counterexample_sound"],
    }.items():
        pending = [f"Functional.{root}"]
        seen = set()
        while pending:
            name = pending.pop()
            if name not in seen:
                require(name in graph, name)
                seen.add(name)
                pending.extend(graph[name])
        for dep in ["initial", "run", "exec", "output", *required]:
            target = f"Functional.{dep}"
            require(target in seen, f"{root} lost {dep}")
    return graph


def lean(out):
    obj = out / "olean"
    (obj / "Functional/Pilot").mkdir(parents=True)

    def invoke(*args, objects=obj, refusal=None):
        proc = subprocess.run(
            ["lean", "-DwarningAsError=true", *args],
            cwd=LEAN,
            env={**os.environ, "LEAN_PATH": str(objects)},
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=300,
        )
        if refusal is None:
            if proc.returncode:
                print(proc.stdout, flush=True)
            proc.check_returncode()
        else:
            require(proc.returncode == 1 and refusal in proc.stdout, proc.stdout)
            print("Refused as expected", refusal, flush=True)
        return proc.stdout

    for module in [
        "Air",
        "Machine",
        "Pilot/Echo",
        "Pilot/Rules",
        "Pilot/Scan",
        "Pilot/Line",
        "Pilot/Check",
        "Pilot/Reject",
    ]:
        invoke("-o", obj / f"Functional/{module}.olean", f"Functional/{module}.lean")
    audit = invoke("Functional/Audit.lean")
    names = re.findall(r"^Audited (\S+) ", audit, re.M)
    require(len(names) == len(set(names)) == 64, "theorem inventory")
    graph = dependencies(
        line[6:] for line in audit.splitlines() if line.startswith("GRAPH ")
    )
    checked_write(out, "dependencies.json", json.dumps(graph, sort_keys=True) + "\n")
    checked_write(
        out,
        "axioms.log",
        "".join(
            line
            for line in audit.splitlines(keepends=True)
            if not line.startswith("GRAPH ")
        ),
    )
    checked_write(out, "Subjects.lean", subjects(out))
    equalities = invoke("-s65536", out / "Subjects.lean")
    require(
        equalities.splitlines()
        == [f"'exact_{name}' does not depend on any axioms" for name in SUBJECTS],
        "missing kernel equality",
    )
    (out / "subjects.log").write_text(equalities)
    replay = invoke("--run", "Functional/Replay.lean", out)
    checked_write(out, "replay.log", replay)
    print(replay, end="")
    # These are isolated negative controls. Never put their objects on the
    # search path of a positive replay or alter the original audit.
    with tempfile.TemporaryDirectory(dir=out) as directory:
        bad = Path(directory)
        for path in [*out.glob("*.air"), *out.glob("*.rejected")]:
            shutil.copyfile(path, bad / path.name)
        raw = (out / "echo.air").read_bytes()
        mul = struct.pack("<5Q", 3, 3, 0, 4, 0)
        require(raw.count(mul) == 1, "missing echo multiplication")
        # Commuting the inputs preserves the answer and yields valid AIR.
        (bad / "echo.air").write_bytes(
            raw.replace(mul, struct.pack("<5Q", 3, 3, 4, 0, 0))
        )
        stale = invoke(
            "--run",
            "Functional/Replay.lean",
            bad,
            refusal="echo proof subject mismatch",
        )
        shutil.copyfile(out / "echo.air", bad / "echo.air")
        shutil.copyfile(out / "omit.air", bad / "line.air")
        stale += invoke(
            "--run",
            "Functional/Replay.lean",
            bad,
            refusal="line proof subject mismatch",
        )
        shutil.copytree(obj / "Functional", bad / "Functional")
        source = Path("Functional/Pilot/Echo.lean")
        text = (LEAN / source).read_text()
        require(text.count("by decide +kernel") == 1, "decoder witness drift")
        (bad / source).write_text(
            text.replace(
                "namespace Functional.Pilot",
                "axiom planted : False\nnamespace Functional.Pilot",
            ).replace("by decide +kernel", "False.elim planted")
        )
        invoke(
            "-R",
            bad,
            "-o",
            (bad / source).with_suffix(".olean"),
            bad / source,
            objects=bad,
        )
        assumption = invoke(
            "Functional/Audit.lean",
            objects=bad,
            refusal="Unexpected assumption planted in Functional.Pilot.echo_decodes",
        )
        (out / "refusals.log").write_text(stale + assumption)
    return names


def run(out: Path):
    out = out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    profile()
    compiler = rust(out)
    hashes = records(out)
    theorems = lean(out)
    require(records(out) == hashes, "records changed during replay")
    summary = {
        "status": "observations-only",
        "scope": "decoded A0",
        "proved": ["echo", "line", "advance"],
        "refuted": ["omit", "empty", "stuck", "error", "trap"],
        "audit": AUDIT_HASHES,
        "artifacts": hashes,
        "compiler": compiler,
        "lean": (LEAN / "lean-toolchain").read_text().strip(),
        "theorems": theorems,
    }
    (out / "report.json").write_text(json.dumps(summary, indent=2) + "\n")
    return compiler


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    run(parser.parse_args().output)
