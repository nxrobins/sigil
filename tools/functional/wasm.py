"""Check metering, exact guest images, invocation and additional Wasm proofs."""

import argparse
import json
import re
import subprocess
from pathlib import Path

import extensions
import families
import model
import spectec
from baseline import digest, require

WASM = ("echo", "line", "advance")
STAGES = {7: "a1", 8: "a2", 11: "entry", 12: "wasm", 13: "outer"}
CATALOGUE = Path("crates/sigil-runtime/src/ephemeral/pilot/catalogue.rs")
MANIFEST_SHA = "87657e6be74e06146a697420b066424a8b6b17fb7e6941602c0f31a31b727810"
LAUNCHER_TESTS = (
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


def manifest():
    data = (model.LEAN / "m4-replay.json").read_bytes()
    require(digest(data) == MANIFEST_SHA, "changed M4 proof manifest")
    return json.loads(data)


def extract(m2, expected):
    model.records(m2)
    records = {name: (m2 / name).read_bytes() for name in model.EXPECTED}
    for name in model.SUBJECTS.keys() - model.DIAGNOSTICS:
        fields = model.fields(records[f"{name}.bundle"])
        for tag, ext in STAGES.items():
            records[f"{name}.{ext}"] = fields[tag]
    require(
        {k: digest(v) for k, v in records.items()} == expected, "changed M4 sections"
    )
    return records


def subjects(template, records):
    def replace(m):
        name, ext = m.groups()
        return model.literal(f"raw_{name}_{ext}", records[f"{name}.{ext}"])

    text, count = re.subn(
        r"^@@([a-z]+)_([a-z0-9]+)@@$", replace, template.decode(), flags=re.M
    )
    require(count == 29, "incomplete concrete M4 linkage")
    return text.encode()


def catalogue(out):
    """Reproduce the launcher's literal byte arrays from the kernel-checked subjects."""
    lines = [
        "//! Exact pilot sections compared by tools/functional/wasm.py after Lean replay.",
        "//! Update only when adding independently proved subjects.",
    ]

    def literal(symbol, data):
        lines.extend(["", f'pub(super) const {symbol}: &[u8] = b"\\'])
        for i in range(0, len(data), 20):
            chunk = data[i : i + 20]
            lines.append("    " + "".join(f"\\x{b:02x}" for b in chunk) + "\\")
        lines[-1] = lines[-1][:-1] + '";'

    entry = (out / "echo.entry").read_bytes()
    literal("ENTRY", entry)
    for key in WASM:
        raw = {s: (out / f"{key}.{s}").read_bytes() for s in ["air", *STAGES.values()]}
        require(raw["air"] == raw["a1"], "A1 diverged")
        require(
            raw["entry"] == entry and raw["outer"] == b"", "pilot declaration drift"
        )
        for section in ["air", "a2", "wasm"]:
            literal(f"{key}_{section}".upper(), raw[section])
    return ("\n".join(lines) + "\n").encode()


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


def launcher(root, records):
    runtime_dependencies(root)
    model.run_tests(
        root,
        "launcher",
        "sigil-runtime",
        "functional-pilot",
        ["--lib", "ephemeral::pilot::tests::"],
        len(LAUNCHER_TESTS),
        ["ephemeral::pilot::tests::" + s for s in LAUNCHER_TESTS],
    )
    program = model.build_example(
        "sigil-runtime", "functional-pilot", "functional_invocation"
    )
    return b"".join(
        name.encode()
        + b" "
        + subprocess.check_output(
            [program, name], input=records[f"{name}.wasm"], timeout=240
        )
        for name in WASM
    )


def check(out, pins):
    """Check each raw section before using it as a test input or a Lean literal."""
    root = out / "wasm"
    root.mkdir(mode=0o700)
    objects = out / "objects"
    sources = out / "sources"
    records = extract(out / "m2", pins["images"])
    files = families.inputs(pins["inputs"])
    families.snapshot(root, records)
    require(CATALOGUE.read_bytes() == catalogue(root), "unproved launcher catalogue")

    def save(name, raw):
        require(digest(raw) == pins["outputs"][name], f"changed M4 evidence {name}")
        with (root / name).open("xb") as f:
            f.write(raw)

    save("Subjects.lean", subjects(files["Functional/Lowered.lean.in"], records))
    families.snapshot(
        root, {"lean-toolchain": (sources / "lean-toolchain").read_bytes()}
    )
    proof = families.invoke(
        root, objects, ["-o", objects / "Subjects.olean", "Subjects.lean"]
    )
    save("subjects.log", proof)
    require(
        families.closure(root, objects, "Subjects.lean", proof) == 41, "M4 subjects"
    )
    for name, log in [
        ("LoweringReplay", "replay.log"),
        ("WasmReplay", "wasm-replay.log"),
    ]:
        module = f"Functional/{name}.lean"
        require((sources / module).read_bytes() == files[module], "changed control")
        save(log, families.invoke(sources, objects, ["--run", module, root]))
    save("invocation.log", launcher(root, records))
    require(
        all((root / k).read_bytes() == v for k, v in records.items()),
        "changed M4 record",
    )
    require(
        pins == manifest() and files == families.inputs(pins["inputs"]),
        "changed M4 inputs",
    )
    print(
        "Verified 44 artifacts, 29 byte equalities, 12 linkage proofs and 2752 invocations.",
        flush=True,
    )


def run(out, jobs):
    out = out.resolve()
    pins = manifest()
    spectec.pins()
    report = families.run(out, jobs, guest=(extensions, pins))
    check(out, pins)
    result = {
        "status": "research-only",
        "images": pins["images"],
        "evidence": pins["outputs"],
        "observations": report,
    }
    (out / "wasm/report.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n"
    )
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=3)
    args = parser.parse_args()
    run(args.output, args.jobs)
