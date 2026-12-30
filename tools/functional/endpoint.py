"""Replay M1 capture, M2 AIR, M4 lowering and the M5 guest security model."""

import hashlib
import json
import os
import re
import resource
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import admission
import companion
import model
import raw_claims
import spectec
import supervisor
from baseline import require
from model import build_example, profile, run_tests
from wasm import catalogue, manifest

LEAN = Path("proofs/lean")
FEATURE = "functional-capture"
ENGINE = Path("crates/sigil-compiler/src/functional/engine-v1.toml")
ENGINE_SHA256 = "8c9fc0ff2c4e30ca551cb58155507bf2a0fc814f8213aaa1502a25aa77f8d472"
HOST = Path("docs/formal/functional/host-v1.hex")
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
WASM = {"echo": ".echo", "line": ".line .normal", "advance": ".line .early"}
# First completion, retained output instruction, v9 declaration site.
RAW = {"echo": (4, 40, 88), "line": (10, 227, 358), "advance": (10, 228, 326)}
STAGES = {7: "a1", 8: "a2", 11: "entry", 12: "wasm", 13: "outer"}
DIAGNOSTICS = {"error", "trap"}
PILOT = Path("crates/sigil-runtime/src/ephemeral/pilot")
CATALOGUE = PILOT / "catalogue.rs"


def runtime_dependencies(out):
    """Normal dependency edges only. The test suite also needs the compiler."""
    results = {}
    for features in ("", "solver", "functional-pilot"):
        lines = subprocess.check_output(
            [
                "cargo",
                "tree",
                "--locked",
                "--prefix",
                "none",
                "--edges",
                "normal",
                "--format",
                "{p} {f}",
                "-p",
                "sigil-runtime",
                "--features",
                features,
            ],
            text=True,
            timeout=120,
        ).splitlines()
        names = {line.split()[0] for line in lines}
        pilot = features == "functional-pilot"
        direct = subprocess.check_output(
            [
                "cargo",
                "tree",
                "--locked",
                "--prefix",
                "none",
                "--depth",
                "1",
                "--edges",
                "normal",
                "-p",
                "sigil-runtime",
                "--features",
                features,
            ],
            text=True,
            timeout=120,
        ).splitlines()
        require(
            any(
                line.startswith("ring v0.17.14 ") or line == "ring v0.17.14"
                for line in direct
            )
            == pilot,
            "unexpected direct approval dependency",
        )
        require(("sigil-compiler" in names) == pilot, "optional compiler isolation")
        for dep in ["z3", "z3-sys"]:
            require((dep in names) == bool(features), f"runtime {dep} isolation")
        if pilot:
            (compiler,) = [line for line in lines if line.startswith("sigil-compiler ")]
            require(
                {"functional-capture", "solver", "json"}
                <= set(compiler.split()[-1].split(",")),
                "incomplete pilot compiler",
            )
            require("solver" in lines[0].split()[-1].split(","), "wrong pilot host")
        results[features or "default"] = sorted(names)
    (out / "runtime-dependencies.json").write_text(json.dumps(results, indent=2) + "\n")


def rust(out):
    runtime_dependencies(out)
    compiler = model.rust(out)
    model.records(out)
    for name in SUBJECTS.keys() - DIAGNOSTICS:
        parts = model.fields((out / f"{name}.bundle").read_bytes())
        for tag, form in STAGES.items():
            with (out / f"{name}.{form}").open("xb") as f:
                f.write(parts[tag])
    return manifest()["images"], compiler


def verify_records(out, hashes):
    require(hashes == manifest()["images"], "changed pilot images")
    expected = {
        f"{name}.{form}"
        for name in SUBJECTS
        for form in (
            ["rejected"] if name in DIAGNOSTICS else ["air", "bundle", *STAGES.values()]
        )
    }
    require(hashes.keys() == expected, "incomplete replay inventory")
    for key, digest in hashes.items():
        raw = supervisor.bounded(out / key, 4 << 20)
        require(hashlib.sha256(raw).hexdigest() == digest, f"changed record {key}")


def proof_inputs():
    # Include the compiler's security passes, both solver paths and the
    # linked checker sources. These local digests do not authenticate a build.
    crates = [
        Path("crates") / name
        for name in (
            "sigil-compiler",
            "sigil-runtime",
            "sigil-abi",
            "sigil-formal-bridge",
        )
    ]
    paths = [
        *companion.proof_files(),
        *companion.host_files(),
        *sorted((LEAN / "LambdaSigil").rglob("*.lean")),
        LEAN / "LambdaSigil.lean",
        LEAN / "lean-toolchain",
        LEAN / "lakefile.toml",
        LEAN / "lake-manifest.json",
        *(root / "Cargo.toml" for root in crates),
        *(file for root in crates for file in sorted((root / "src").rglob("*.rs"))),
        Path("crates/sigil-compiler/build.rs"),
        Path("crates/sigil-formal-bridge/build.rs"),
        Path("crates/sigil-formal-bridge/native/bridge.c"),
        *sorted(Path("stdlib").rglob("*.sigil")),
        *sorted(HOST.parent.rglob("*.sigil")),
        HOST.parent / "cases.jsonl",
        HOST.parent / "coverage.tsv",
        HOST.parent / "surfaces.sha256",
        HOST.parent / "security.json",
        HOST.parent / "m4-launcher.tsv",
        HOST.parent / "m4-launcher.sha256",
        *(
            file
            for folder in ("tools", "tests/compile", "tests/reject", "tests/attack")
            for file in sorted(Path(folder).glob("*.sigil"))
        ),
        spectec.MANIFEST,
        LEAN / "m4-replay.json",
        Path("crates/sigil-compiler/examples/functional_export.rs"),
        Path("crates/sigil-compiler/tests/formal_rollout_contract.rs"),
        Path(".github/workflows/ci.yml"),
        Path(".github/workflows/functional.yml"),
        Path("docs/release-evidence/csir-v8-dual-gate.toml"),
        Path("docs/release-evidence/csir-v9-dual-gate.toml"),
        LEAN / "csir-v8-constructor-manifest.tsv",
        Path("crates/sigil-compiler/tests/functional_capture.rs"),
        Path("crates/sigil-compiler/tests/support/functional_profile.rs"),
        *sorted(Path("crates/sigil-compiler/tests/z3_corpus").glob("*.sigil")),
        Path("crates/sigil-runtime/examples/functional_invocation.rs"),
        Path("crates/sigil-runtime/examples/functional_review.rs"),
        Path("crates/sigil-runtime/examples/functional_approval.rs"),
        Path("crates/sigil-serve/examples/functional_shutdown.rs"),
        Path("crates/sigil-runtime/tests/support/functional_subject.rs"),
        Path("crates/sigil-runtime/tests/support/functional_grants.rs"),
        Path("crates/sigil-runtime/tests/functional_capture.rs"),
        Path("crates/sigil-runtime/tests/current_pair.rs"),
        LEAN / "ResultLowering/fixtures/PreLT01.b64.in",
        Path("crates/sigil-runtime/tests/functional_worker.rs"),
        Path("crates/sigil-runtime/tests/support/functional_inputs.rs"),
        Path("crates/sigil-runtime/tests/soundness_contract.rs"),
        Path("Cargo.toml"),
        Path("Cargo.lock"),
        ENGINE,
        HOST,
    ]
    return {
        str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(set(paths))
    }


def invocation(out, hashes, compiler):
    require(CATALOGUE.read_bytes() == catalogue(out), "unproved launcher catalogue")
    companion.check_materials(out)
    run_tests(
        out,
        "launcher",
        "sigil-runtime",
        "functional-pilot",
        ["--lib", "ephemeral::pilot::"],
        19,
        [
            "ephemeral::pilot::tests::" + name
            for name in (
                "complete_section_tuple_is_the_cache_precondition",
                "legacy_profile_and_fallback_selection_never_qualify",
                "unsupported_source_and_wrong_contract_are_distinct_from_exhaustion",
                "every_grant_category_refuses_before_execution",
                "shared_code_preserves_entry_state_across_eviction_and_concurrency",
                "only_the_unit_debit_is_callable_and_refusal_is_distinct",
                "recompiles_at_use_including_warm_hits_and_refusals",
                "companion_refuses_all_changed_bytes_lengths_and_missing_evidence",
                "reviewed_program_binds_exact_source_contract_and_generation",
                "reviewed_policy_enforces_the_whole_completion_domain",
            )
        ]
        + [
            "ephemeral::pilot::companion::required::public_refusals_hide_worker_and_payload_details",
        ]
        + [
            "ephemeral::pilot::companion::deployment::tests::" + name
            for name in (
                "generations_fail_closed_on_reload_interruption_and_drop",
                "certificate_must_match_before_publication_and_at_use",
                "deployment_never_falls_back_to_unreviewed_execution",
                "withdrawal_drains_existing_call_and_closes_new_arrivals",
            )
        ]
        + [
            "ephemeral::pilot::companion::deployment::isolated::" + name
            for name in (
                "process::tests::worker_concurrency_is_bounded_and_recoverable",
                "process::tests::deadline_bounds_request_response_and_wait",
                "process::tests::waiting_for_launch_uses_the_original_deadline",
                "tests::response_is_bound_to_the_exact_request_and_operation",
            )
        ],
    )
    run_tests(
        out,
        "isolation",
        "sigil-runtime",
        "functional-pilot",
        ["--test", "functional_worker", "--", "--show-output", "--test-threads=1"],
        10,
        [
            "signed_approval_rejects_substitutions_and_never_downgrades",
            "valid_approval_cannot_override_security_or_unproved_output",
            "durable_owner_excludes_contenders_and_recovers_after_process_exit",
            "durable_copies_require_exact_role_tool_generation_and_floor",
            "durable_replacement_drains_retires_and_latches_storage_faults",
            "every_pilot_decision_matches_across_processes",
            "isolated_install_and_execution_keep_compilation_out_of_the_parent",
            "isolated_replacement_refuses_mixed_or_unproved_subjects",
            "malformed_worker_frames_are_silent",
            "private_worker_is_pinned_before_use",
        ],
    )
    worker_identity(out)
    example = build_example(
        "sigil-runtime",
        "functional-pilot",
        "functional_review",
    )
    logs = []
    records = {}
    for name in WASM:
        key = f"{name}.wasm"
        raw = supervisor.bounded(out / key, 4 << 20)
        require(hashlib.sha256(raw).hexdigest() == hashes[key], "changed replay image")
        result = subprocess.check_output(
            [example, name], input=raw, timeout=180
        ).decode()
        certificate, result = result.split("\n", 1)
        require(re.fullmatch("v9 [0-9a-f]{2,131072}", certificate), "stable v9")
        (out / f"{name}.v9").write_bytes(bytes.fromhex(certificate[3:]))
        count = 688 if name == "echo" else 1032
        success, refused = (688, 0) if name == "echo" else (467, 565)
        binding = companion.expected(out, name, compiler, b"\0\0")
        require(
            result == f"matched {count} fresh invocations, initialization charge 0\n"
            f"matched {count} restricted invocations\n"
            f"reviewed {success} completions and {refused} refusals\n"
            f"deployed {success} completions and {refused} refusals\n"
            f"companion {binding.hex()}\n",
            result,
        )
        path = out / f"{name}.fcp"
        path.write_bytes(binding)
        records[path.name] = hashlib.sha256(binding).hexdigest()
        logs.append(f"{name} {result}")
        print(logs[-1], end="", flush=True)
    (out / "invocation.log").write_text("".join(logs))
    return records


def literal(key, data):
    chunks = [list(data[i : i + 40]) for i in range(0, len(data), 40)]
    return f"def {key} : List UInt8 := ({chunks} : List (List UInt8)).flatten"


def split_record(data):
    require(len(data) <= 4 << 20 and data[:9] == b"SIGIL-FC\x01", "M1 header")
    pos = 9
    parts = {}
    for tag in range(1, 14):
        require(pos + 5 <= len(data) and data[pos] == tag, "M1 tag")
        size = int.from_bytes(data[pos + 1 : pos + 5], "little")
        pos += 5
        require(size <= len(data) - pos, "M1 section")
        parts[tag] = data[pos : pos + size]
        pos += size
    require(pos == len(data), "M1 trailing bytes")
    return parts


def bind_record(out, name, contract):
    """Reconstruct every frame in the kernel, reusing the checked Wasm sections."""
    data = supervisor.bounded(out / f"{name}.bundle", 4 << 20)
    parts = split_record(data)
    require(parts[3] == bytes.fromhex(HOST.read_text()), "provider")
    require(len(data) <= 32768, "pilot literal budget")
    rows = [literal(f"bundle_{name}", data)]
    payloads = []
    for tag, payload in parts.items():
        if tag in STAGES or tag == 6:
            payloads.append(f"raw_{name}_{STAGES.get(tag, 'air')}")
        elif tag == 3:
            payloads.append("ephemeralHost")
        else:
            payloads.append(f"section_{name}_{tag}")
            rows.append(literal(payloads[-1], payload))
    rows.extend(
        [
            f"def record_{name} : Wasm.Binding.Record := ⟨{','.join(payloads)}⟩",
            f"theorem frame_{name} : record_{name}.encode = bundle_{name} := by rfl",
            f"#print axioms frame_{name}",
            f"theorem binding_{name} (run : Wasm.Binding.verify record_{name} = true) :",
            f"    Wasm.Binding.Certified {contract} bundle_{name} ephemeralHost record_{name} :=",
            f"  Wasm.Binding.certify (by decide +kernel) frame_{name} rfl rfl rfl catalogue_{name} run",
            f"#print axioms binding_{name}",
            f"theorem admission_{name} (run : Wasm.Binding.verify record_{name} = true) :",
            f"    Wasm.Admission.AtRecord {contract} bundle_{name} ephemeralHost record_{name} :=",
            f"  Wasm.Admission.for_record (binding_{name} run)",
            f"#print axioms admission_{name}",
        ]
    )
    return rows


def bind_images(out):
    """Emit numeric literals only. The kernel checks every byte by reduction."""
    lines = [
        "import Functional.Pilot.Reject",
        "import Functional.BindingReplay",
        "import Functional.AdmissionReplay",
        "open Functional Functional.Pilot",
        "set_option maxRecDepth 65536",
        literal("ephemeralHost", bytes.fromhex(HOST.read_text())),
    ]
    for name, program in SUBJECTS.items():
        suffix = "rejected" if name in DIAGNOSTICS else "air"
        images = [(suffix, f"encode ({program})")]
        if name not in DIAGNOSTICS:
            images.extend(
                [
                    ("a1", f"encode ({program})"),
                    ("a2", f"Lowering.imageBytes (Lowering.lower ({program}))"),
                ]
            )
        if name in WASM:
            subject = WASM[name]
            images.extend(
                [
                    ("entry", "Wasm.entry"),
                    ("wasm", f"Wasm.binary (Wasm.body ({subject}))"),
                    ("outer", "([] : List UInt8)"),
                ]
            )
        for form, expr in images:
            data = (out / f"{name}.{form}").read_bytes()
            require(not data if form == "outer" else 0 < len(data) <= 43544, name)
            key = f"{name}_{form}"
            lines.extend(
                [
                    literal(f"raw_{key}", data),
                    f"theorem exact_{key} : {expr} = raw_{key} := by rfl",
                    f"#print axioms exact_{key}",
                ]
            )
        proof = {
            "echo": "echo_decodes",
            "line": "(line_decodes .normal)",
            "advance": "(line_decodes .early)",
        }.get(name)
        if proof:
            required = ".echo" if name == "echo" else ".firstLine"
            lines.extend(
                [
                    f"theorem linked_{name} : Lowering.validate raw_{name}_air.toByteArray",
                    f"    raw_{name}_a1.toByteArray raw_{name}_a2.toByteArray = some ({program}) := by",
                    f"  rw [← exact_{name}_air, ← exact_{name}_a1, ← exact_{name}_a2]",
                    f"  exact Lowering.validates_reference {proof}",
                    f"#print axioms linked_{name}",
                    f"theorem checked_{name} : Wasm.check ({WASM[name]}) raw_{name}_air.toByteArray",
                    f"    raw_{name}_a1.toByteArray raw_{name}_a2.toByteArray raw_{name}_entry.toByteArray",
                    f"    raw_{name}_wasm.toByteArray raw_{name}_outer.toByteArray = true := by",
                    f"  rw [← exact_{name}_entry, ← exact_{name}_wasm, ← exact_{name}_outer]",
                    f"  exact Wasm.accepts ({WASM[name]}) linked_{name}",
                    f"#print axioms checked_{name}",
                    f"theorem catalogue_{name} : Wasm.Catalogue.matchesContract {required}",
                    f"    ⟨raw_{name}_air.toByteArray,raw_{name}_a1.toByteArray,raw_{name}_a2.toByteArray,",
                    f"      raw_{name}_entry.toByteArray,raw_{name}_wasm.toByteArray,raw_{name}_outer.toByteArray⟩ = true :=",
                    f"  Wasm.Catalogue.of_checked {required} checked_{name} rfl",
                    f"#print axioms catalogue_{name}",
                    f"theorem semantics_{name} (xs : Array UInt8) (hx : xs.size ≤ 4096)",
                    "    (b : Nat) (hb : b < 2^64) :",
                    f"    Wasm.Spec.Corresponds ({WASM[name]}) raw_{name}_air.toByteArray",
                    f"      raw_{name}_a1.toByteArray raw_{name}_a2.toByteArray raw_{name}_entry.toByteArray",
                    f"      raw_{name}_wasm.toByteArray raw_{name}_outer.toByteArray xs b :=",
                    f"  Wasm.Spec.checked_semantics checked_{name} xs hx b hb",
                    f"#print axioms semantics_{name}",
                    f"theorem security_{name} : ∃ s, Wasm.Catalogue.contract s = {required} ∧",
                    "    Wasm.Security.ModelSecurity s",
                    f"      ⟨raw_{name}_air.toByteArray,raw_{name}_a1.toByteArray,raw_{name}_a2.toByteArray,",
                    f"        raw_{name}_entry.toByteArray,raw_{name}_wasm.toByteArray,raw_{name}_outer.toByteArray⟩ := by",
                    f"  obtain ⟨s,eq,proof,_⟩ := Wasm.Security.catalogue_security catalogue_{name}",
                    "  exact ⟨s,eq,proof⟩",
                    f"#print axioms security_{name}",
                    f"theorem header_{name} : Wasm.Review.header ⟨{required},1,4096,2^64-1⟩ =",
                    f"    {list(companion.header(name))} := by rfl",
                    f"#print axioms header_{name}",
                    f"theorem policy_{name} : Wasm.Review.Policy.Valid ⟨{required},1,4096,2^64-1⟩ := by",
                    "  unfold Wasm.Review.Policy.Valid",
                    "  decide",
                    f"#print axioms policy_{name}",
                    f"theorem review_{name} : Wasm.Review.Covers {required}",
                    f"    ⟨raw_{name}_air.toByteArray,raw_{name}_a1.toByteArray,raw_{name}_a2.toByteArray,",
                    f"      raw_{name}_entry.toByteArray,raw_{name}_wasm.toByteArray,raw_{name}_outer.toByteArray⟩ :=",
                    f"  Wasm.Review.covers catalogue_{name}",
                    f"#print axioms review_{name}",
                    f"theorem deployment_{name} : Wasm.Deployment.Deployable {required}",
                    f"    ⟨raw_{name}_air.toByteArray,raw_{name}_a1.toByteArray,raw_{name}_a2.toByteArray,",
                    f"      raw_{name}_entry.toByteArray,raw_{name}_wasm.toByteArray,raw_{name}_outer.toByteArray⟩ :=",
                    f"  Wasm.Deployment.deployable catalogue_{name}",
                    f"#print axioms deployment_{name}",
                    f"theorem restart_{name} : Wasm.Restart.Restartable {required}",
                    f"    ⟨raw_{name}_air.toByteArray,raw_{name}_a1.toByteArray,raw_{name}_a2.toByteArray,",
                    f"      raw_{name}_entry.toByteArray,raw_{name}_wasm.toByteArray,raw_{name}_outer.toByteArray⟩ :=",
                    f"  Wasm.Restart.restartable catalogue_{name}",
                    f"#print axioms restart_{name}",
                    f"theorem approval_{name} : Wasm.Approval.ForImage {required}",
                    f"    ⟨raw_{name}_air.toByteArray,raw_{name}_a1.toByteArray,raw_{name}_a2.toByteArray,",
                    f"      raw_{name}_entry.toByteArray,raw_{name}_wasm.toByteArray,raw_{name}_outer.toByteArray⟩ :=",
                    f"  Wasm.Approval.for_image catalogue_{name}",
                    f"#print axioms approval_{name}",
                ]
            )
            lines.extend(bind_record(out, name, required))
    lines.append("def main : IO Unit := do")
    for name in WASM:
        steps, old, new = RAW[name]
        wire = split_record((out / f"{name}.bundle").read_bytes())[9]
        host = wire.index(b"sigil-ephemer")
        export = wire.index(b"tool__tool_main")
        lines.append(
            f'  checkBinding "{name}" record_{name} {steps} {host} {export} {old} {new}'
        )
        label = ".echo" if name == "echo" else ".firstLine"
        lines.append(f'  checkAdmission "{name}" {label} record_{name} bundle_{name}')
    (out / "Subjects.lean").write_text("\n".join(lines) + "\n")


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
        "Wasm.Admission.for_record": [
            "Wasm.Admission.AtRecord",
            "Wasm.Admission.delivered",
            "Wasm.Admission.agrees",
            "Wasm.Admission.Agrees",
            "Wasm.Admission.PresentedExactly",
            "Wasm.Admission.presentation_iff",
            "Wasm.Admission.route_iff",
            "Wasm.Admission.worker_gate",
            "Wasm.Admission.worker_failure",
            "Wasm.Admission.dispatch_iff",
            "Wasm.Admission.success",
            "Wasm.Admission.funded",
            "Wasm.Admission.equal_length",
            "Wasm.Admission.began",
            "Wasm.Admission.prepared",
            "Wasm.Admission.received",
            "Wasm.Admission.settled",
            "Wasm.Admission.same_iff",
            "Wasm.Admission.no_grants",
            "Wasm.Admission.low",
            "Wasm.Admission.serial_low",
            "Wasm.Admission.initial_loss",
            "Wasm.Admission.lease_loss",
            "Wasm.Admission.latched",
            "Wasm.Admission.final_lease_wins",
            "Wasm.Admission.Together",
            "Wasm.Admission.Paired",
            "Wasm.Admission.run",
            "Wasm.Admission.series",
            "Wasm.Review.eligible",
            "Wasm.Review.Completion.every",
            "Wasm.Binding.aligned",
            "Wasm.Binding.Raw",
            "Wasm.Security.ModelSecurity",
            "Wasm.Approval.gate",
            "Wasm.Restart.reader",
            "Wasm.unpackResult",
            "Wasm.Catalogue.output",
            "Wasm.Catalogue.cost",
        ],
        "Wasm.Binding.certify": [
            "Wasm.Binding.Record.encode",
            "Wasm.Binding.Record.sections",
            "Wasm.Binding.frames",
            "Wasm.Binding.verify",
            "Wasm.Binding.verified",
            "Wasm.Binding.violation_nonzero",
            "Wasm.Binding.interface",
            "Wasm.Binding.toolRoot",
            "Wasm.Binding.raw",
            "Wasm.Witness.realized",
            "Wasm.Witness.activity",
            "Wasm.Witness.formed",
            "Wasm.Witness.release_self",
            "Wasm.Approval.for_image",
            "Wasm.Security.catalogue_security",
            "LambdaSigil.Combined.V9.decode",
            "LambdaSigil.Combined.V9.OccurrenceKernel.verifyBytes",
            "LambdaSigil.Combined.V9.OccurrenceKernel.verifyProgram",
            "LambdaSigil.Combined.V9.OccurrenceKernelSecurity.v9_occurrence_verifier_sound",
            "LambdaSigil.Combined.V9.OccurrenceDataflowInvocation.analyze?",
            "LambdaSigil.Combined.V9.OccurrenceKernel.rawSemanticProgram",
            "LambdaSigil.Combined.Semantic.semanticProgramOf",
            "LambdaSigil.Combined.Semantic.verifyProgramWithRawSemantics",
            "LambdaSigil.Combined.linked_raw_semantic_verifier_acceptance_iff",
            "LambdaSigil.Combined.RawClaimSurface.secretCT_delimited_release_trace_equality",
            "LambdaSigil.Combined.RawClaimSurface.public_delimited_release_noninterference",
        ],
        "Wasm.Binding.aligned": [
            "Wasm.Binding.Raw",
            "Wasm.Binding.Certified",
            "Wasm.Binding.Record.sections",
            "Wasm.Approval.aligned",
            "Wasm.Approval.gate_iff",
            "Wasm.Restart.reader",
            "Wasm.freshRequest",
            "Wasm.Review.Completion",
        ],
        "Wasm.Binding.unambiguous": [
            "Wasm.Binding.unique",
            "Wasm.Binding.frames_unique",
            "Wasm.Security.chosen_subject",
        ],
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
        "Lowering.validated_line": [
            "Pilot.checkLine_sound",
            "Lowering.validate",
            "Lowering.imageBytes",
            "Lowering.tick",
            "Lowering.prefixes",
            "Lowering.terminal_agreement",
        ],
        "Wasm.validated_execution": [
            "Wasm.check",
            "Wasm.parse",
            "Wasm.readModule",
            "Wasm.expression",
            "Wasm.declarations",
            "Wasm.profile",
            "Wasm.typed",
            "Wasm.checked",
            "Wasm.wasm_result",
            "Wasm.line_walk",
            "Wasm.echo_walk",
            "Wasm.instructionStep",
            "Wasm.page",
            "Wasm.observe",
            "Wasm.air_result",
            "Wasm.metered_result",
            "Pilot.line_correct",
            "Lowering.terminal_agreement",
        ],
        "Wasm.Approval.for_image": [
            "Wasm.Approval.nonempty",
            "Wasm.Approval.message_length",
            "Wasm.Approval.put_length",
            "Wasm.Approval.exact_endorsement",
            "Wasm.Approval.gate",
            "Wasm.Restart.restartable",
            "Wasm.Restart.next_owner",
            "Wasm.Review.whole_domain",
        ],
        "Wasm.Approval.aligned": [
            "Wasm.Approval.gate_iff",
            "Wasm.Approval.exact_endorsement",
            "Wasm.Approval.endorsed",
            "Wasm.Approval.message",
            "Wasm.Approval.unique",
            "Wasm.Approval.put_eq",
            "Wasm.Approval.gate",
            "Wasm.Review.header_unique",
            "Wasm.Restart.reader",
            "Wasm.Deployment.running",
            "Wasm.Deployment.admits",
            "Wasm.Deployment.checked",
        ],
        "Wasm.Restart.restartable": [
            "Wasm.Restart.recover_iff",
            "Wasm.Restart.interruption",
            "Wasm.Restart.recover_after_issue",
            "Wasm.Restart.restored",
            "Wasm.Restart.high_mono",
            "Wasm.Restart.past",
            "Wasm.Restart.still_retired",
            "Wasm.Restart.never_repeat",
            "Wasm.Restart.after_loss",
            "Wasm.Restart.reader",
            "Wasm.Restart.exhausted",
            "Wasm.Restart.next_owner",
            "Wasm.Restart.recover",
            "Wasm.Restart.History",
            "Wasm.Restart.WriteImage",
            "Wasm.Restart.protectedBy",
            "Wasm.Deployment.deployable",
            "Wasm.Deployment.running",
        ],
        "Wasm.Deployment.deployable": [
            "Wasm.Deployment.watermark_mono",
            "Wasm.Deployment.sound_path",
            "Wasm.Deployment.retirement_persists",
            "Wasm.Deployment.no_reentry",
            "Wasm.Deployment.no_reuse",
            "Wasm.Deployment.no_wrap",
            "Wasm.Deployment.reader_preserved",
            "Wasm.Deployment.drained",
            "Wasm.Deployment.install_iff",
            "Wasm.Deployment.active_approved",
            "Wasm.Deployment.admits_iff",
            "Wasm.Deployment.running",
            "Wasm.Deployment.can_enter",
            "Wasm.Deployment.checked",
            "Wasm.Deployment.admits",
            "Wasm.Deployment.Step",
            "Wasm.Review.covers",
            "Wasm.Review.preflight",
            "Wasm.Review.completion",
            "Wasm.Security.catalogue_security",
        ],
        "Wasm.Review.covers": [
            "Wasm.Review.be_roundtrip",
            "Wasm.Review.header_unique",
            "Wasm.Review.companion_length",
            "Wasm.Review.preflight",
            "Wasm.Review.same_preflight",
            "Wasm.Review.eligible",
            "Wasm.Review.whole_domain",
            "Wasm.Review.no_substitution",
            "Wasm.Review.funds",
            "Wasm.Review.completion",
            "Wasm.Security.catalogue_security",
            "Wasm.Security.authority",
            "Wasm.Spec.Context.rule_agreement",
            "Wasm.Catalogue.selection_iff",
            "Pilot.firstLF_bound",
            "Wasm.invoke",
            "Wasm.unpackResult",
        ],
        "Wasm.Security.catalogue_security": [
            "Wasm.Catalogue.selection_iff",
            "Wasm.Spec.checked_semantics",
            "Wasm.Spec.Context.Derives",
            "Wasm.Spec.Context.FrameRule",
            "Wasm.Spec.Context.rule_agreement",
            "Wasm.Spec.Context.all_choices",
            "Wasm.Spec.Context.schedules",
            "Wasm.Spec.Instantiation.staged",
            "Wasm.invoke",
            "Wasm.invoked",
            "Wasm.selected",
            "Wasm.engine",
            "Wasm.charge",
            "Wasm.launch_bound",
            "all_prefixes_accounted",
            "Wasm.Security.binding",
            "Wasm.Security.closed_subject",
            "Wasm.Security.pack_closed",
            "Wasm.Security.tail_closed",
            "Wasm.Security.atom_closed",
            "Wasm.Security.host_closed",
            "Wasm.Security.preserves",
            "Wasm.Security.inner_step",
            "Wasm.Security.inner_execution",
            "Wasm.Security.atom_effect",
            "Wasm.Security.host_effect",
            "Wasm.Security.local_effect",
            "Wasm.Security.boundary",
            "Wasm.Security.visible_debits",
            "Wasm.Security.visible_reads",
            "Wasm.Security.accounted_air",
            "Wasm.Security.shorten",
            "Wasm.Security.source_at",
            "Wasm.Security.ledger",
            "Wasm.Security.extend",
            "Wasm.Security.every_edge",
            "Wasm.Security.successor",
            "Wasm.Security.pending",
            "Wasm.Security.permitted",
            "Wasm.Security.no_others",
            "Wasm.Security.no_attempts",
            "Wasm.Security.output_safe",
            "Wasm.Security.engine_parent",
            "Wasm.Security.meter_exact",
            "Wasm.Security.engine_safe",
            "Wasm.Security.isolated",
            "Wasm.Security.safe_path",
            "Wasm.Security.authority",
            "Wasm.Security.actual_invocation",
            "Wasm.Security.checked_invocation",
            "Wasm.Security.no_bad_result",
            "Wasm.Security.strip_append",
            "Wasm.Security.under_scopes",
            "Wasm.Security.actual_choice",
            "Wasm.Security.valid_choice",
            "Wasm.Security.schedule_total",
            "Wasm.Security.lockstep",
            "Wasm.Security.enabled_same",
            "Wasm.Security.refusal_unwinds",
            "Wasm.Security.frozen_readout",
            "Wasm.Security.alternatives",
            "Wasm.Security.common_observations",
            "Wasm.Security.strong_funded",
            "Wasm.Security.replay_choices",
            "Wasm.Security.matched_prefix",
            "Wasm.Security.funded_edge",
            "Wasm.Security.atom_no_trap",
            "Wasm.Security.enters_trap",
            "Wasm.Security.refused_command",
            "Wasm.Security.event_edge",
            "Wasm.Security.path_journal",
            "Wasm.Security.paid_journal",
            "Wasm.Security.complete_success",
            "Wasm.Security.success_projection",
            "Wasm.Security.same_projection",
            "Wasm.Security.public_agreement",
            "Wasm.Security.raw_exact",
            "Wasm.Security.engine_exact",
            "Wasm.Security.trace_extends",
            "Wasm.Security.observations",
            "Wasm.Security.RawExact",
            "Wasm.Security.EngineExact",
            "Wasm.Security.Observations",
            "Wasm.Security.pending_observation",
            "Wasm.Security.same_trace",
            "Wasm.Security.chosen_subject",
            "Wasm.Security.every_schedule",
            "Wasm.Security.ct_agreement",
            "Wasm.Security.useful",
            "Wasm.Security.model_security",
            "Wasm.Security.allowed",
            "Wasm.Security.closedCode",
            "Wasm.Security.interfaceV1",
            "Wasm.Security.linkedFuel",
            "Wasm.Security.Confined",
            "Wasm.Security.IsInner",
            "Wasm.Security.Command",
            "Wasm.Security.command",
            "Wasm.Security.current",
            "Wasm.Security.Effect",
            "Wasm.Security.Boundary",
            "Wasm.Security.Ledger",
            "Wasm.Security.Permitted",
            "Wasm.Security.otherTarget",
            "Wasm.Security.targets",
            "Wasm.Security.meterAt",
            "Wasm.Security.EngineSafe",
            "Wasm.Security.Accepts",
            "Wasm.Security.Isolated",
            "Wasm.Security.SafePath",
            "Wasm.Security.Authority",
            "Wasm.Security.Choice",
            "Wasm.Security.strip",
            "Wasm.Security.trimTerm",
            "Wasm.Security.chosen",
            "Wasm.Security.ChosenRule",
            "Wasm.Security.Follows",
            "Wasm.Security.Enabled",
            "Wasm.Security.Matched",
            "Wasm.Security.Packet",
            "Wasm.Security.packets",
            "Wasm.Security.journal",
            "Wasm.Security.outstanding",
            "Wasm.Security.publicTrace",
            "Wasm.Security.expandEvents",
            "Wasm.Security.finishedPackets",
            "Wasm.Security.Success",
            "Wasm.Security.successEvents",
            "Wasm.Security.PublicView",
            "Wasm.Security.publicView",
            "Wasm.Security.projection",
            "Wasm.Security.PublicAgreement",
            "Wasm.Security.RawView",
            "Wasm.Security.rawView",
            "Wasm.Security.EngineView",
            "Wasm.Security.engineView",
            "Wasm.Security.PrefixPair",
            "Wasm.Security.Schedulable",
            "Wasm.Security.CTAgreement",
            "Wasm.Security.candidate",
            "Wasm.Security.ModelSecurity",
        ],
        "Wasm.Catalogue.sound": [
            "Wasm.Catalogue.matchesContract",
            "Wasm.Catalogue.selection_iff",
            "Wasm.Catalogue.row_iff",
            "Wasm.Catalogue.cost",
            "Wasm.Catalogue.output",
            "Wasm.Spec.checked_semantics",
            "Wasm.invoked",
            "Wasm.validated_output",
            "Wasm.validated_prefixes",
        ],
        "Wasm.Spec.checked_semantics": [
            "Wasm.check",
            "Wasm.Spec.checked_derivation",
            "Wasm.Spec.module_bytes",
            "Wasm.Spec.no_data",
            "Wasm.Spec.precise",
            "Wasm.Spec.groups_unique",
            "Wasm.Spec.unsigned_unique",
            "Wasm.Spec.integer_unique",
            "Wasm.Spec.sized_unique",
            "Wasm.Spec.section_unique",
            "Wasm.Spec.series_unique",
            "Wasm.Spec.vector_unique",
            "Wasm.Spec.equal_map",
            "Wasm.Spec.name_unique",
            "Wasm.Spec.type_byte_unique",
            "Wasm.Spec.result_unique",
            "Wasm.Spec.type_unique",
            "Wasm.Spec.import_unique",
            "Wasm.Spec.external_unique",
            "Wasm.Spec.export_unique",
            "Wasm.Spec.table_unique",
            "Wasm.Spec.memory_unique",
            "Wasm.Spec.global_unique",
            "Wasm.Spec.element_unique",
            "Wasm.Spec.vector_section_unique",
            "Wasm.Spec.header_unique",
            "Wasm.Spec.local_unique",
            "Wasm.Spec.immediate_unique",
            "Wasm.Spec.stream_lead",
            "Wasm.Spec.same_form",
            "Wasm.Spec.stream_unique",
            "Wasm.Spec.function_unique_aux",
            "Wasm.Spec.function_unique",
            "Wasm.Spec.module_unique_aux",
            "Wasm.Spec.module_unique",
            "Wasm.Spec.sectionOrder",
            "Wasm.Spec.magicBytes",
            "Wasm.Spec.versionBytes",
            "Wasm.Spec.functionTypeByte",
            "Wasm.Spec.functionImportByte",
            "Wasm.Spec.funcRefByte",
            "Wasm.Spec.mutableByte",
            "Wasm.Spec.openLimitsByte",
            "Wasm.Spec.boundedLimitsByte",
            "Wasm.Spec.funcExportByte",
            "Wasm.Spec.memExportByte",
            "Wasm.Spec.globalExportByte",
            "Wasm.Spec.explicitTableMode",
            "Wasm.Spec.elementKindByte",
            "Wasm.Spec.singleLimit",
            "Wasm.Spec.localBits",
            "Wasm.Spec.implicitMemoryBits",
            "Wasm.Spec.spaces",
            "Wasm.Spec.header_bytes",
            "Wasm.Spec.derives_stream",
            "Wasm.Spec.opcode",
            "Wasm.Spec.typed_sound",
            "Wasm.Spec.Validation.exclude",
            "Wasm.Spec.Validation.difference",
            "Wasm.Spec.Validation.exclude_mem",
            "Wasm.Spec.Validation.difference_mem",
            "Wasm.Spec.Validation.initialized_at",
            "Wasm.Spec.Validation.single_rule",
            "Wasm.Spec.Validation.forget_writes",
            "Wasm.Spec.Validation.sequence_rule",
            "Wasm.Spec.Validation.defaultable",
            "Wasm.Spec.Validation.validate_function",
            "Wasm.Spec.Validation.all_derivations",
            "Wasm.Spec.Linking.numeric_closed",
            "Wasm.Spec.Linking.close_eq",
            "Wasm.Spec.Linking.expand_roll",
            "Wasm.Spec.Linking.roll_ok",
            "Wasm.Spec.Linking.groups_ok",
            "Wasm.Spec.Linking.imports_exist",
            "Wasm.Spec.Linking.import_length",
            "Wasm.Spec.Linking.selection",
            "Wasm.Spec.Linking.declared_eq",
            "Wasm.Spec.Linking.phases",
            "Wasm.Spec.Linking.all_functions",
            "Wasm.Spec.Linking.in_range",
            "Wasm.Spec.Linking.body_lookup",
            "Wasm.Spec.Linking.element_expr",
            "Wasm.Spec.Linking.active_ok",
            "Wasm.Spec.Linking.extern_closed",
            "Wasm.Spec.Linking.lookup_ok",
            "Wasm.Spec.Linking.exports_exist",
            "Wasm.Spec.Linking.closure_eq",
            "Wasm.Spec.Linking.reconstruct",
            "Wasm.Spec.Linking.imports_unique",
            "Wasm.Spec.Linking.lookup_unique",
            "Wasm.Spec.Linking.exports_unique",
            "Wasm.Spec.Linking.import_step",
            "Wasm.Spec.Linking.pilot_imports",
            "Wasm.Spec.Linking.pilot_exports",
            "Wasm.Spec.Linking.pilot_interface",
            "Wasm.Spec.Linking.checked_module",
            "Wasm.Spec.Linking.host_agrees",
            "Wasm.Spec.Linking.lookup_agrees",
            "Wasm.Spec.Linking.export_agrees",
            "Wasm.Spec.Linking.interface_agrees",
            "Wasm.Spec.Linking.stage",
            "Wasm.Spec.Linking.prior",
            "Wasm.Spec.Linking.added",
            "Wasm.Spec.Linking.refOrder",
            "Wasm.Spec.Linking.refFuncs",
            "Wasm.Spec.Linking.refMembers",
            "Wasm.Spec.Linking.refNullable",
            "Wasm.Spec.Linking.targetTables",
            "Wasm.Spec.Linking.funcExports",
            "Wasm.Spec.Linking.memExports",
            "Wasm.Spec.Linking.globalExports",
            "Wasm.Spec.Linking.EntryOK",
            "Wasm.Spec.Linking.Definition",
            "Wasm.Spec.Linking.roll",
            "Wasm.Spec.Linking.expand",
            "Wasm.Spec.Linking.Imported",
            "Wasm.Spec.Linking.GroupsOK",
            "Wasm.Spec.Linking.Bound",
            "Wasm.Spec.Linking.Checked",
            "Wasm.Spec.Linking.Judged",
            "Wasm.Spec.Linking.Constant",
            "Wasm.Spec.Linking.ConstExpr",
            "Wasm.Spec.Linking.HeapSub",
            "Wasm.Spec.Linking.Sub",
            "Wasm.Spec.Linking.Active",
            "Wasm.Spec.Linking.supply",
            "Wasm.Spec.Linking.contextAt",
            "Wasm.Spec.Linking.Exported",
            "Wasm.Spec.Linking.Lookup",
            "Wasm.Spec.Linking.closure",
            "Wasm.Spec.Linking.Agrees",
            "Wasm.Spec.Linking.typedHost",
            "Wasm.Spec.Linking.interface",
            "Wasm.Spec.Linking.expectedExports",
            "Wasm.Spec.Linking.externalAt",
            "Wasm.Spec.Linking.exportType",
            "Wasm.Spec.Instantiation.externaddr_ok",
            "Wasm.Spec.Instantiation.zeroed",
            "Wasm.Spec.Instantiation.remapped",
            "Wasm.Spec.Instantiation.installed_ok",
            "Wasm.Spec.Instantiation.installed_code",
            "Wasm.Spec.Instantiation.active_ops",
            "Wasm.Spec.Instantiation.initialized",
            "Wasm.Spec.Instantiation.lookup_ready",
            "Wasm.Spec.Instantiation.frame_order",
            "Wasm.Spec.Instantiation.initial_zero",
            "Wasm.Spec.Instantiation.call_entry",
            "Wasm.Spec.Instantiation.placed_fresh",
            "Wasm.Spec.Instantiation.input_written",
            "Wasm.Spec.Instantiation.outside",
            "Wasm.Spec.Instantiation.stage_ok",
            "Wasm.Spec.Instantiation.staged_entry",
            "Wasm.Spec.Instantiation.transfer_ok",
            "Wasm.Spec.Instantiation.allocated_projection",
            "Wasm.Spec.Instantiation.activated_projection",
            "Wasm.Spec.Instantiation.launch_ok",
            "Wasm.Spec.Instantiation.launch_projection",
            "Wasm.Spec.Instantiation.faithful",
            "Wasm.Spec.Instantiation.checked_instance",
            "Wasm.Spec.Instantiation.pageBytes",
            "Wasm.Spec.Instantiation.fillByte",
            "Wasm.Spec.Instantiation.globalAddress",
            "Wasm.Spec.Instantiation.memAddress",
            "Wasm.Spec.Instantiation.funcAddress",
            "Wasm.Spec.Instantiation.exportFuncs",
            "Wasm.Spec.Instantiation.moduleFuncs",
            "Wasm.Spec.Instantiation.evalFuncs",
            "Wasm.Spec.Instantiation.keepGlobals",
            "Wasm.Spec.Instantiation.Op",
            "Wasm.Spec.Instantiation.segment",
            "Wasm.Spec.Instantiation.exceeds",
            "Wasm.Spec.Instantiation.advanceTable",
            "Wasm.Spec.Instantiation.advanceElem",
            "Wasm.Spec.Instantiation.arities",
            "Wasm.Spec.Instantiation.makeLocals",
            "Wasm.Spec.Instantiation.Instance",
            "Wasm.Spec.Instantiation.Impl",
            "Wasm.Spec.Instantiation.Func",
            "Wasm.Spec.Instantiation.Mem",
            "Wasm.Spec.Instantiation.Table",
            "Wasm.Spec.Instantiation.Store",
            "Wasm.Spec.Instantiation.boot",
            "Wasm.Spec.Instantiation.supplied",
            "Wasm.Spec.Instantiation.linked",
            "Wasm.Spec.Instantiation.fresh",
            "Wasm.Spec.Instantiation.addresses",
            "Wasm.Spec.Instantiation.remap",
            "Wasm.Spec.Instantiation.allocateStore",
            "Wasm.Spec.Instantiation.owner",
            "Wasm.Spec.Instantiation.installed",
            "Wasm.Spec.Instantiation.transfer",
            "Wasm.Spec.Instantiation.runOps",
            "Wasm.Spec.Instantiation.instantiate",
            "Wasm.Spec.Instantiation.ready",
            "Wasm.Spec.Instantiation.Frame",
            "Wasm.Spec.Instantiation.kindOf",
            "Wasm.Spec.Instantiation.initialValue",
            "Wasm.Spec.Instantiation.callGuest",
            "Wasm.Spec.Instantiation.write",
            "Wasm.Spec.Instantiation.staged",
            "Wasm.Spec.Instantiation.stage",
            "Wasm.Spec.Instantiation.project",
            "Wasm.Spec.Instantiation.launch",
            "Wasm.Spec.Instantiation.visible",
            "Wasm.Spec.Instantiation.Faithful",
            "Wasm.Spec.Instantiation.Realizes",
            "Wasm.Spec.Builtin.wrap_mod",
            "Wasm.Spec.Builtin.scalar32",
            "Wasm.Spec.Builtin.scalar8",
            "Wasm.Spec.Builtin.least",
            "Wasm.Spec.Builtin.next",
            "Wasm.Spec.Builtin.join",
            "Wasm.Spec.Builtin.round_trip",
            "Wasm.Spec.Builtin.singleton",
            "Wasm.Spec.Builtin.unique",
            "Wasm.Spec.Builtin.octet_limit",
            "Wasm.Spec.Builtin.inverse_ok",
            "Wasm.Spec.Builtin.byte_width",
            "Wasm.Spec.Builtin.bounds",
            "Wasm.Spec.Builtin.read8_eq",
            "Wasm.Spec.load_page",
            "Wasm.Spec.Builtin.mask",
            "Wasm.Spec.Builtin.wrap",
            "Wasm.Spec.Builtin.vectorBits",
            "Wasm.Spec.Builtin.extendU",
            "Wasm.Spec.Builtin.low",
            "Wasm.Spec.Builtin.rest",
            "Wasm.Spec.Builtin.byteLimit",
            "Wasm.Spec.Builtin.combine",
            "Wasm.Spec.Builtin.exceeds",
            "Wasm.Spec.Builtin.width",
            "Wasm.Spec.Builtin.decompose",
            "Wasm.Spec.Builtin.assemble",
            "Wasm.Spec.Builtin.inverse",
            "Wasm.Spec.Builtin.read8",
            "Wasm.Spec.wrap_word",
            "Wasm.Spec.extend_word",
            "Wasm.Spec.Context.arities",
            "Wasm.Spec.Context.block_scope",
            "Wasm.Spec.Context.loop_scope",
            "Wasm.Spec.Context.selected",
            "Wasm.Spec.Context.branch_if",
            "Wasm.Spec.Context.depth",
            "Wasm.Spec.Context.discard_iff",
            "Wasm.Spec.Context.nested",
            "Wasm.Spec.Context.lifted",
            "Wasm.Spec.Context.returning_step",
            "Wasm.Spec.Context.bare_trap",
            "Wasm.Spec.Context.refused_step",
            "Wasm.Spec.Context.local_step",
            "Wasm.Spec.Context.branch_step",
            "Wasm.Spec.Context.request_step",
            "Wasm.Spec.Context.answer_step",
            "Wasm.Spec.Context.operation_step",
            "Wasm.Spec.Context.region_step",
            "Wasm.Spec.Context.simulate",
            "Wasm.Spec.Context.pilot_step",
            "Wasm.Spec.Context.signals_nest",
            "Wasm.Spec.Context.signals_pack",
            "Wasm.Spec.Context.aligned",
            "Wasm.Spec.Context.pending_safe",
            "Wasm.Spec.Context.stretch",
            "Wasm.Spec.Context.elapsed",
            "Wasm.Spec.Context.every_tick",
            "Wasm.Spec.Context.synchronizes",
            "Wasm.Spec.Context.end_related",
            "Wasm.Spec.Context.end_reached",
            "Wasm.Spec.Context.total_time",
            "Wasm.Spec.Context.every_state",
            "Wasm.Spec.Context.path_eq",
            "Wasm.Spec.Context.stop_bound",
            "Wasm.Spec.Context.valid",
            "Wasm.Spec.Context.witness",
            "Wasm.Spec.Context.no_divergence",
            "Wasm.Spec.Context.replies",
            "Wasm.Spec.Context.finished",
            "Wasm.Spec.Context.checked",
            "Wasm.Spec.Context.entry",
            "Wasm.Spec.Context.discard",
            "Wasm.Spec.Context.blockArity",
            "Wasm.Spec.Context.blockContinuation",
            "Wasm.Spec.Context.loopArity",
            "Wasm.Spec.Context.loopContinuation",
            "Wasm.Spec.Context.selectArm",
            "Wasm.Spec.Context.taken",
            "Wasm.Spec.Context.outerDepth",
            "Wasm.Spec.Context.Scope",
            "Wasm.Spec.Context.Scope.resume",
            "Wasm.Spec.Context.outer",
            "Wasm.Spec.Context.Term",
            "Wasm.Spec.Context.pack",
            "Wasm.Spec.Context.Action",
            "Wasm.Spec.Context.World",
            "Wasm.Spec.Context.memory",
            "Wasm.Spec.Context.direct",
            "Wasm.Spec.Context.response",
            "Wasm.Spec.Context.atom",
            "Wasm.Spec.Context.plain",
            "Wasm.Spec.Context.under",
            "Wasm.Spec.Context.inspect",
            "Wasm.Spec.Context.Phase",
            "Wasm.Spec.Context.Machine",
            "Wasm.Spec.Context.frame",
            "Wasm.Spec.Context.tick",
            "Wasm.Spec.Context.startAt",
            "Wasm.Spec.Context.run",
            "Wasm.Spec.Context.history",
            "Wasm.Spec.Context.Local",
            "Wasm.Spec.Context.Local.scope",
            "Wasm.Spec.Context.Local.label",
            "Wasm.Spec.Context.scopes",
            "Wasm.Spec.Context.nest",
            "Wasm.Spec.Context.inside",
            "Wasm.Spec.Context.fuelType",
            "Wasm.Spec.Context.Related",
            "Wasm.Spec.Context.Segment",
            "Wasm.Spec.Context.Legal",
            "Wasm.Spec.Context.Request",
            "Wasm.Spec.Context.signals",
            "Wasm.Spec.Context.readout",
            "Wasm.Spec.Context.waiting",
            "Wasm.Spec.Context.Timing",
            "Wasm.Spec.Context.pairing",
            "Wasm.Spec.Context.finalState",
            "Wasm.Spec.Context.Step",
            "Wasm.Spec.Context.Path",
            "Wasm.Spec.Context.reaches",
            "Wasm.Spec.Context.Replies",
            "Wasm.Spec.Context.Checked",
            "Wasm.Spec.Context.fromFrame",
            "Wasm.Spec.Context.enterNested",
            "Wasm.Spec.Context.tail_smaller",
            "Wasm.Spec.Context.count_nest",
            "Wasm.Spec.Context.smaller",
            "Wasm.Spec.Context.quiet",
            "Wasm.Spec.Context.positive_iff",
            "Wasm.Spec.Context.clean",
            "Wasm.Spec.Context.diamond",
            "Wasm.Spec.Context.equivalent",
            "Wasm.Spec.Context.progress",
            "Wasm.Spec.Context.refine_prefix",
            "Wasm.Spec.Context.active_of_rank",
            "Wasm.Spec.Context.active_iff",
            "Wasm.Spec.Context.matched_path",
            "Wasm.Spec.Context.eventually",
            "Wasm.Spec.Context.infinite_map",
            "Wasm.Spec.Context.no_request",
            "Wasm.Spec.Context.response_safe",
            "Wasm.Spec.Context.safe_match",
            "Wasm.Spec.Context.maximal",
            "Wasm.Spec.Context.eventually_stops",
            "Wasm.Spec.Context.no_skip",
            "Wasm.Spec.Context.all_choices",
            "Wasm.Spec.Context.ordered",
            "Wasm.Spec.Context.visits",
            "Wasm.Spec.Context.axes",
            "Wasm.Spec.Context.joint_of_chain",
            "Wasm.Spec.Context.observed_pair",
            "Wasm.Spec.Context.waits",
            "Wasm.Spec.Context.moving",
            "Wasm.Spec.Context.splice",
            "Wasm.Spec.Context.join_path",
            "Wasm.Spec.Context.reindex",
            "Wasm.Spec.Context.within_step",
            "Wasm.Spec.Context.trim",
            "Wasm.Spec.Context.stable_terminal",
            "Wasm.Spec.Context.all_prefixes",
            "Wasm.Spec.Context.schedules",
            "Wasm.Spec.Context.length",
            "Wasm.Spec.Context.Tail",
            "Wasm.Spec.Context.Cleanup",
            "Wasm.Spec.Context.Move",
            "Wasm.Spec.Context.pendingCount",
            "Wasm.Spec.Context.rank",
            "Wasm.Spec.Context.Matches",
            "Wasm.Spec.Context.Prefix",
            "Wasm.Spec.Context.Refinement",
            "Wasm.Spec.Context.AllChoices",
            "Wasm.Spec.Context.Point",
            "Wasm.Spec.Context.advances",
            "Wasm.Spec.Context.together",
            "Wasm.Spec.Context.Chain",
            "Wasm.Spec.Context.Ordered",
            "Wasm.Spec.Context.Joint",
            "Wasm.Spec.Context.within",
            "Wasm.Spec.Context.PrefixAgreement",
            "Wasm.Spec.Context.Schedules",
            "Wasm.Spec.Context.append_empty",
            "Wasm.Spec.Context.append_length",
            "Wasm.Spec.Context.append_ne",
            "Wasm.Spec.Context.append_tail",
            "Wasm.Spec.Context.decompose",
            "Wasm.Spec.Context.rule_step",
            "Wasm.Spec.Context.frame_step",
            "Wasm.Spec.Context.lift_rule",
            "Wasm.Spec.Context.cut_rule",
            "Wasm.Spec.Context.atom_class",
            "Wasm.Spec.Context.plain_rule",
            "Wasm.Spec.Context.host_rule",
            "Wasm.Spec.Context.label_rule",
            "Wasm.Spec.Context.inspect_rule",
            "Wasm.Spec.Context.valid_frame",
            "Wasm.Spec.Context.move_rule",
            "Wasm.Spec.Context.outgoing",
            "Wasm.Spec.Context.to_prefix",
            "Wasm.Spec.Context.paths_iff",
            "Wasm.Spec.Context.path_prefix",
            "Wasm.Spec.Context.terminal_halted",
            "Wasm.Spec.Context.rule_agreement",
            "Wasm.Spec.Context.append",
            "Wasm.Spec.Context.Derives",
            "Wasm.Spec.Context.FrameRule",
            "Wasm.Spec.Context.Classify",
            "Wasm.Spec.Context.Explains",
            "Wasm.Spec.Context.Trace",
            "Wasm.Spec.Context.RunsByRules",
            "Wasm.Spec.Context.Halted",
            "Wasm.Spec.Context.RuleAgreement",
            "Wasm.Spec.Validation.terms",
            "Wasm.Spec.Validation.updates",
            "Wasm.Spec.Validation.Single",
            "Wasm.Spec.Validation.Sequence",
            "Wasm.Spec.Validation.Sub",
            "Wasm.Spec.Validation.InScope",
            "Wasm.Spec.Validation.Judgement",
            "Wasm.Spec.Validation.Validated",
            "Wasm.Spec.Validation.defaultInt",
            "Wasm.Spec.Validation.pageBits",
            "Wasm.Spec.Validation.reserved",
            "Wasm.Spec.Validation.memarg",
            "Wasm.Spec.Validation.get",
            "Wasm.Spec.Validation.assign",
            "Wasm.Spec.Validation.call",
            "Wasm.Spec.Validation.jump",
            "Wasm.Spec.Validation.branch",
            "Wasm.Spec.Validation.ret",
            "Wasm.Spec.Validation.load",
            "Wasm.Spec.Validation.blockLabel",
            "Wasm.Spec.Validation.block",
            "Wasm.Spec.Validation.loopLabel",
            "Wasm.Spec.Validation.loop",
            "Wasm.Spec.Validation.condLabel_1",
            "Wasm.Spec.Validation.condLabel_2",
            "Wasm.Spec.Validation.cond",
            "Wasm.Spec.scalar",
            "Wasm.Spec.entered",
            "Wasm.Spec.link",
            "Wasm.Spec.tableInit",
            "Wasm.Spec.finishes",
            "Wasm.Spec.starts_small",
            "Wasm.Spec.branch_space",
            "Wasm.Spec.operation_space",
            "Wasm.Spec.reduce_space",
            "Wasm.Spec.segments_bound",
            "Wasm.Spec.jump_small",
            "Wasm.Spec.space_bound",
            "Wasm.Spec.step_sim",
            "Wasm.Spec.operation_sim",
            "Wasm.Spec.host_sim",
            "Wasm.Spec.branch",
            "Wasm.Spec.more_groups",
            "Wasm.Spec.positive_groups",
            "Wasm.Spec.signed_defined",
            "Wasm.Spec.signedValue",
            "Wasm.Spec.Equation.Expr.run",
            "Wasm.Spec.Equation.Test.run",
            "Wasm.Spec.Equation.Clause.apply",
            "Wasm.Spec.Equation.size32",
            "Wasm.Spec.Equation.size64",
            "Wasm.Spec.Equation.trueBit",
            "Wasm.Spec.Equation.falseBit",
            "Wasm.Spec.Equation.unsignedLast",
            "Wasm.Spec.Equation.unsignedWidth",
            "Wasm.Spec.Equation.unsignedMore",
            "Wasm.Spec.Equation.signedLast",
            "Wasm.Spec.Equation.signedWidth",
            "Wasm.Spec.Equation.signedMore",
            "Wasm.Spec.Equation.inverse",
            "Wasm.Spec.Equation.nonnegative",
            "Wasm.Spec.Equation.negative",
            "Wasm.Spec.Equation.iadd",
            "Wasm.Spec.Equation.imul",
            "Wasm.Spec.Equation.ieq",
            "Wasm.Spec.Equation.ieqz",
            "Wasm.Spec.Equation.ilt",
            "Wasm.Spec.reduce",
            "Wasm.Spec.both_ways",
            "Wasm.Spec.chain_reductions",
            "Wasm.Spec.host_only",
            "Wasm.Schedule.coherent",
            "Wasm.Schedule.no_leap",
            "Wasm.Schedule.every_prefix",
            "Wasm.Schedule.refused_sticky",
            "Wasm.Schedule.stays_refused",
            "Wasm.Schedule.refusal_of_finish",
            "Wasm.Schedule.refusals",
            "Wasm.Schedule.requests",
            "Wasm.Schedule.reaches_debit",
            "Wasm.Schedule.split_debit",
            "Wasm.Schedule.pending",
            "Wasm.Schedule.Responds",
            "Wasm.Schedule.align",
            "Wasm.Schedule.back",
            "Wasm.Schedule.previous",
            "Wasm.Schedule.same_finish",
            "Wasm.Schedule.prior",
            "Wasm.Schedule.Forward",
            "Wasm.Schedule.source_history",
            "Wasm.Schedule.meter_history",
            "Wasm.Schedule.wasm_history",
            "Wasm.Schedule.focused_history",
            "Wasm.invocation_exists",
            "Wasm.invoked",
            "Wasm.authorized_reads",
            "Wasm.validated_prefixes",
            "Wasm.validated_output",
        ],
        "Wasm.invoked": [
            "Wasm.validated_launch",
            "Wasm.selected",
            "Wasm.initialized",
            "Wasm.pin",
            "Wasm.select",
            "Wasm.instantiate",
            "Wasm.invoke",
        ],
        "Wasm.invocation_exists": [
            "Wasm.validated_launch",
            "Wasm.selects_fresh",
            "Wasm.initialized",
            "Wasm.invoke",
        ],
        "Wasm.validated_launch": [
            "Wasm.validated_output",
            "Wasm.engine_bound",
            "Wasm.charge",
            "Wasm.loopCheck",
            "Wasm.limit",
        ],
        "Wasm.validated_output": [
            "Wasm.validated_execution",
            "Wasm.unpack_exact",
            "Wasm.placed",
            "Pilot.firstLine",
        ],
        "Wasm.authorized_reads": [
            "Wasm.validated_execution",
            "Wasm.validated_prefixes",
            "Wasm.matching_prefix",
            "Wasm.chain_wasm",
            "Wasm.chain_metered",
            "Wasm.chain_air",
            "all_prefixes_accounted",
        ],
        "Lowering.validated_echo": [
            "Pilot.echo_correct",
            "Lowering.validate",
            "Lowering.imageBytes",
            "Lowering.terminal_agreement",
        ],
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
            target = dep if dep.startswith("LambdaSigil.") else f"Functional.{dep}"
            require(target in seen, f"{root} lost {dep}")
    return graph


def lean(out):
    obj = out / "olean"
    (obj / "Functional/Pilot").mkdir(parents=True)
    (obj / "Functional/Wasm").mkdir(parents=True)

    raw_claims.rebuild(obj)
    packages = raw_claims.packages()

    def invoke(*args, objects=obj, refusal=None):
        proc = subprocess.run(
            ["lean", "-DwarningAsError=true", *args],
            cwd=LEAN,
            env={**os.environ, "LEAN_PATH": os.pathsep.join([str(objects), *packages])},
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=300,
        )
        if refusal is None:
            for line in proc.stdout.splitlines():
                if not line.startswith("GRAPH "):
                    print(line, flush=True)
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
        "Lowering",
        "Wasm/Binary",
        "Wasm/Decode",
        "Wasm/Check",
        "Wasm/Machine",
        "Wasm/Line",
        "Wasm/Agreement",
        "Wasm/Prefixes",
        "Wasm/Output",
        "Wasm/Engine",
        "Wasm/Invocation",
        "Wasm/Formula",
        "Wasm/SpecTable",
        "Wasm/Grammar",
        "Wasm/Module",
        "Wasm/Unique",
        "Wasm/Typing",
        "Wasm/Validation",
        "Wasm/Linking",
        "Wasm/Builtins",
        "Wasm/Reduction",
        "Wasm/Space",
        "Wasm/Simulation",
        "Wasm/Schedule",
        "Wasm/Instantiation",
        "Wasm/Context",
        "Wasm/Nesting",
        "Wasm/ContextHistory",
        "Wasm/Cleanup",
        "Wasm/Joint",
        "Wasm/Closure",
        "Wasm/Init",
        "Wasm/Catalogue",
        "Wasm/Inner",
        "Wasm/Authority",
        "Wasm/Choices",
        "Wasm/Public",
        "Wasm/Relational",
        "Wasm/Review",
        "Wasm/Deployment",
        "Wasm/Restart",
        "Wasm/Approval",
        "Wasm/Witness",
        "Wasm/Binding",
        "Wasm/Admission",
        "BindingReplay",
        "AdmissionReplay",
    ]:
        invoke("-o", obj / f"Functional/{module}.olean", f"Functional/{module}.lean")
    audit = invoke("Functional/EndpointAudit.lean")
    require(audit.count("Statement Functional.") == 599, "missing theorem statements")
    require(audit.count("Audited Functional.") == 599, "missing theorem checks")
    require(
        audit.count("Audited Functional.Lowering.") == 15, "missing lowering checks"
    )
    require(audit.count("Audited Functional.Pilot.") == 46, "missing pilot checks")
    require(audit.count("Audited Functional.Wasm.") == 520, "missing Wasm checks")
    require(
        audit.count("Audited Functional.Wasm.Admission.") == 23,
        "missing admission checks",
    )
    require(audit.count("Audited Functional.Wasm.Binding.") == 9, "missing v9 binding")
    require(
        audit.count("Audited Functional.Wasm.Witness.") == 4, "missing raw witnesses"
    )
    require(
        audit.count("Audited Functional.Wasm.Approval.") == 9,
        "missing approval checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Restart.") == 13,
        "missing recovery checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Deployment.") == 14,
        "missing deployment checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Review.") == 12, "missing policy checks"
    )
    require(
        audit.count("Audited Functional.Wasm.Schedule.") == 27,
        "missing schedule checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Catalogue.") == 4,
        "missing catalogue checks",
    )
    require(audit.count("Audited Functional.Wasm.Spec.") == 275, "missing rule checks")
    require(
        audit.count("Audited Functional.Wasm.Spec.Linking.") == 32,
        "missing module checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Spec.Instantiation.") == 23,
        "missing instantiation checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Spec.Builtin.") == 14,
        "missing numeric builtin checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Spec.Context.") == 100,
        "missing control context checks",
    )
    require(
        audit.count("Audited Functional.Wasm.Security.") == 73,
        "missing pilot security checks",
    )
    graph = dependencies(
        line[6:] for line in audit.splitlines() if line.startswith("GRAPH ")
    )
    (out / "dependencies.json").write_bytes(supervisor.encode(graph) + b"\n")
    (out / "axioms.log").write_text(
        "".join(
            line
            for line in audit.splitlines(keepends=True)
            if not line.startswith("GRAPH ")
        )
    )
    replay = invoke("--run", "Functional/LoweringReplay.lean", out)
    require("M1 replay passed." in replay, "empty replay")
    require("Echo A0 matches the checked theorem." in replay, "echo mismatch")
    require("A1 and A2 replay passed" in replay, "pass validation")
    require(
        "M2 replay passed" in replay and replay.count("Refuted ") == 5, "loop proofs"
    )
    (out / "replay.log").write_text(replay)
    wasm_replay = invoke("--run", "Functional/WasmReplay.lean", out)
    require("Wasm replay passed. 2221 byte changes" in wasm_replay, "Wasm edits")
    require("All 256 octets matched at the page boundary." in wasm_replay, "byte loads")
    require("1032 funded and 688 underfunded" in wasm_replay, "Wasm executions")
    require("1720 focused executions matched" in wasm_replay, "rule comparisons")
    require("1720 nested executions matched" in wasm_replay, "control reductions")
    require("1705 short schedules matched" in wasm_replay, "schedule comparisons")
    require("27 cold/warm pairs and 36 refusals" in wasm_replay, "invocation checks")
    require(
        "Checked pending, paid, refused and split cleanup traces for both layouts."
        in wasm_replay,
        "guest interaction checks",
    )
    require(
        "Same output with unequal branch costs confirmed." in wasm_replay,
        "branch control",
    )
    (out / "wasm-replay.log").write_text(wasm_replay)
    bind_images(out)
    subjects = invoke(
        "-s65536",
        "-R",
        out,
        "-o",
        obj / "Subjects.olean",
        "--run",
        out / "Subjects.lean",
    )
    for name in WASM:
        steps, old, new = RAW[name]
        expected = f"Raw {name} steps {steps} sites {old}/{new}, three refusals"
        require(subjects.splitlines().count(expected) == 1, "missing raw execution")
        for pin in ("header", "policy", "frame"):
            require(f"'{pin}_{name}' does not depend on any axioms" in subjects, name)
        for theorem in (
            "linked",
            "checked",
            "catalogue",
            "semantics",
            "security",
            "review",
            "deployment",
            "restart",
            "approval",
            "binding",
            "admission",
        ):
            require(
                re.search(
                    rf"^'{theorem}_{name}' (?:does not depend on any axioms|depends on axioms: "
                    r"\[(?:propext|Quot\.sound|Classical\.choice)(?:, (?:propext|Quot\.sound|Classical\.choice))*\])$",
                    subjects,
                    re.MULTILINE,
                ),
                f"{theorem} assumptions for {name}",
            )
    for name in SUBJECTS:
        forms = ["rejected"] if name in DIAGNOSTICS else ["air", "a1", "a2"]
        if name in WASM:
            forms.extend(["entry", "wasm", "outer"])
        for form in forms:
            require(
                f"'exact_{name}_{form}' does not depend on any axioms" in subjects, name
            )
    admission.check(subjects)
    (out / "subjects.log").write_text(subjects)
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
            "Functional/LoweringReplay.lean",
            bad,
            refusal="echo proof subject mismatch",
        )
        shutil.copyfile(out / "echo.air", bad / "echo.air")
        shutil.copyfile(out / "omit.air", bad / "line.air")
        stale += invoke(
            "--run",
            "Functional/LoweringReplay.lean",
            bad,
            refusal="line proof subject mismatch",
        )
        shutil.copytree(obj / "Functional", bad / "Functional")
        shutil.copytree(obj / "LambdaSigil", bad / "LambdaSigil")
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
            "Functional/EndpointAudit.lean",
            objects=bad,
            refusal="Unexpected assumption planted in Functional.Pilot.echo_decodes",
        )
        (out / "refusals.log").write_text(stale + assumption)


def worker_identity(root):
    lines = supervisor.bounded(root / "isolation.log").decode().splitlines()
    messages = [line for line in lines if line.startswith("isolated worker ")]
    require(len(messages) == 1, "missing or repeated worker identity")
    match = re.fullmatch(
        r"isolated worker (sha256:[0-9a-f]{64}) signed decisions "
        r"\[\(688, 0\), \(467, 565\), \(467, 565\)\]",
        messages[0],
    )
    require(match, "changed isolated worker results")
    return match[1]


def log_hashes(root):
    paths = [
        *companion.EVIDENCE,
        *(f"{name}.v9" for name in WASM),
        "runtime-dependencies.json",
        "materials.rs",
        *(
            f"{key}.log"
            for key in (
                "identity",
                "solver-off",
                "solver-on",
                "associations",
                "parity",
                "gates",
                "pipeline",
                "launcher",
                "isolation",
                "invocation",
                "replay",
                "wasm-replay",
                "refusals",
            )
        ),
    ]
    result = {}
    for name in sorted(paths):
        data = supervisor.bounded(
            root / name, 65536 if name.endswith(".v9") else supervisor.MAX_EVIDENCE
        )
        require(data, f"empty evidence {name}")
        result[name] = hashlib.sha256(data).hexdigest()
    return result


def input_digest(inputs):
    return hashlib.sha256(supervisor.encode(inputs)).hexdigest()


def replay(root):
    """The child never writes a final report."""
    profile()
    inputs = proof_inputs()
    records, compiler = rust(root)
    verify_records(root, records)
    lean(root)
    verify_records(root, records)
    companions = invocation(root, records, compiler)
    verify_records(root, records)
    companion.verify(root, companions, compiler)
    require(inputs == proof_inputs(), "changed proof inputs")
    return {
        "artifacts": records,
        "companions": companions,
        "compiler": compiler,
        "input_digest": input_digest(inputs),
        "evidence": log_hashes(root),
        "peak_child_rss_bytes": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        * (1 if sys.platform == "darwin" else 1024),
    }


def confirm(root, inputs, result):
    require(
        isinstance(result, dict)
        and result.keys()
        == {
            "artifacts",
            "companions",
            "compiler",
            "input_digest",
            "evidence",
            "peak_child_rss_bytes",
        },
        "worker fields",
    )
    rss = result["peak_child_rss_bytes"]
    require(type(rss) is int and 0 < rss < 2**63, "worker memory measurement")
    require(
        isinstance(result["compiler"], str)
        and re.fullmatch(r"sha256:[0-9a-f]{64}", result["compiler"]),
        "worker compiler",
    )
    require(
        isinstance(result["artifacts"], dict)
        and isinstance(result["companions"], dict),
        "worker inventories",
    )
    require(input_digest(inputs) == result["input_digest"], "worker input mismatch")
    require(log_hashes(root) == result["evidence"], "changed replay logs")
    admission.check(supervisor.bounded(root / "subjects.log").decode())
    verify_records(root, result["artifacts"])
    companion.verify(root, result["companions"], result["compiler"])
    for name in WASM:
        parts = split_record(supervisor.bounded(root / f"{name}.bundle", 4 << 20))
        require(
            raw_claims.certificate(parts, ENGINE.read_bytes())
            == supervisor.bounded(root / f"{name}.v9", 65536),
            f"v9 certificate differs from bound record for {name}",
        )
    require(CATALOGUE.read_bytes() == catalogue(root), "changed launcher catalogue")
    require(inputs == proof_inputs(), "changed supervisor inputs")


def profile_target():
    version = (sys.platform, os.uname().machine)
    if version == ("darwin", "arm64"):
        return "darwin-arm64-external"
    require(version == ("linux", "x86_64"), "unapproved replay host")
    return "linux-x86_64-address-space"


def report_data(root, inputs, result, seconds):
    return {
        **result,
        "proof_inputs": inputs,
        "lean": (LEAN / "lean-toolchain").read_text().strip(),
        "commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], text=True, timeout=10
        ).strip(),
        "wall_seconds": seconds,
        "worker_deadline_seconds": supervisor.WALL_SECONDS,
        "worker_cpu_seconds_per_process": supervisor.CPU_SECONDS,
        "worker_max_file_bytes": supervisor.MAX_FILE,
        "status": "research-only",
        "differential_invocations": 2752,
        "restricted_invocations": 2752,
        "reviewed_completions": 1622,
        "reviewed_refusals": 1130,
        "deployed_completions": 1622,
        "deployed_refusals": 1130,
        "isolated_worker": worker_identity(root),
        "isolated_deployment": "signed-v1",
        "isolated_target": profile_target(),
        "isolated_completions": 1622,
        "isolated_refusals": 1130,
        "scope": "decoded A0 through pilot Wasm model, conditional on launch",
        "raw_security": {
            "stable_certificate": "independent reconstruction from M1 and production sources",
            "check": "v9 occurrence verifier and retained prefix with raw semantics",
            "binding": "one exact framed M1 record per pilot image",
            "assumptions": "trusted projection and execution of the production checks",
            "witness": "zero payload entry, each machine separately",
        },
        "modeled_security": [
            "inner-only operations and unit fuel host",
            "owned input, packed output and both fuel meters",
            "Public successful traces for equal Public bytes",
            "raw prefix alignment under public cleanup choices",
            "required call decisions and serial observations under paired public conditions",
        ],
        "validated_lowerings": [
            "A0 to A1 identity",
            "A1 to A2 loop fuel",
            "A2 to modeled Wasm outcomes and observable prefixes",
            "Wasm to focused pilot rules with the fixed host",
            "Focused to nested pilot rules including partial trap cleanup",
        ],
        "proved": ["echo", "line", "advance"],
        "refuted": ["omit", "empty", "stuck", "error", "trap"],
    }


def main(root):
    start = time.monotonic()
    with supervisor.deadline(supervisor.WALL_SECONDS) as check:
        profile()
        root.mkdir(mode=0o700, parents=True, exist_ok=False)
        inputs = proof_inputs()
        command = [sys.executable, "-I", "-S", "-B", supervisor.__file__, str(root)]
        result = supervisor.supervise(command, check, root)
        confirm(root, inputs, result)
        check()
        report = report_data(root, inputs, result, time.monotonic() - start)
        supervisor.publish(root, report, check)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("expected one new private output directory")
    main(Path(sys.argv[1]).absolute())
