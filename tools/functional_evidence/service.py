"""Supervised replay of the pinned service statements. No worker binary is executed."""

import hashlib
import json
import os
import re
import resource
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import approval
import companion
import endpoint as model
import raw_claims
import supervisor
from baseline import require
from supervisor import bounded

from functional_evidence import audit, transport

HERE = Path(__file__).resolve().parent
SOURCES = "3b0f46d73a0a05bd20f45801c938d3da46099b2c240e6b81d63d86efcf718b7c"
BUILD = "4ed649d8dac8ee1e7c18eba4cc79b65889a0fa2852334bb8245824e1df32f011"
FIXTURES = "0a4edfd36bddb011abce5a679763dc62e4fb99d87be28235e64e26b75c371bed"
ELABORATED = "2d65907a5d8cb04fb942dabfca0057a2df65c1c6bb1a17107fe2024c6759b23e"
EVALUATED = "cdbab56ba97e6926209fc426b26cf1bbbc53bc4a7a5cd87886a528822872acab"
BAD = b"Bad.lean:28:0: error: unexpected assumption fake_service [planted, propext, Classical.choice, Quot.sound]\n"
CENSUS = b"Audited 147 theorems and 15421 declarations\n"
LIMITS = {
    "wall_seconds": 1200,
    "cpu_seconds_per_process": 900,
    "file_bytes": 1 << 30,
    "core_bytes": 0,
    "address_space_bytes_linux": 16 << 30,
    "per_lean_command_seconds": 300,
}
OUTPUTS = {
    "build.log": 256 << 10,
    "Concrete.lean": 512 << 10,
    "fixtures.sha256": 32 << 10,
    "concrete.log": 64 << 10,
    "dependencies.jsonl": 12 << 20,
    "statements.jsonl": 256 << 10,
    "audit.log": 1024,
    "refusal.log": 1024,
}


def libraries(report):
    """Resolve only the checked service import closure in dependency order."""
    sources = {}
    manifest = bounded(transport.REVIEW)
    require(audit.sha(manifest) == transport.MANIFEST, "worker manifest")
    workers = json.loads(manifest)["inputs"]
    inputs = report["proof_inputs"]
    require(
        inputs == model.proof_inputs()
        and model.input_digest(inputs) == report["input_digest"],
        "pilot proof inputs",
    )

    def visit(name):
        if name.startswith(("Mathlib.", "Init.", "Std.")) or name in ("Init", "Std"):
            return
        require(
            re.fullmatch(
                r"(LambdaSigil|Functional|WorkerReply|WorkerRequest|WorkerStream)(\.\w+)+",
                name,
            ),
            "unexpected service import",
        )
        path = Path(name.replace(".", "/") + ".lean")
        if path in sources:
            return
        file = model.LEAN / path
        data = bounded(file)
        expected = (
            workers[str(path)]
            if path.parts[0].startswith("Worker")
            else inputs[str(file)]
        )
        require(audit.sha(data) == expected, "unreviewed service input " + str(file))
        for dep in re.findall(rb"^import (\S+)", data, re.M):
            visit(dep.decode())
        sources[path] = data

    for main in (
        "Functional.Pilot.Reject",
        "Functional.BindingReplay",
        "Functional.AdmissionReplay",
        "WorkerReply.Fixtures",
        "WorkerRequest.Fixtures",
        "WorkerStream.Fixtures",
    ):
        visit(main)
    require(
        {model.LEAN / p for p in sources if p.parts[0] == "LambdaSigil"}
        == set(raw_claims.sources()),
        "production proof inventory",
    )
    for family, n in [("WorkerReply", 9), ("WorkerRequest", 16), ("WorkerStream", 13)]:
        files = {model.LEAN / p for p in sources if p.parts[0] == family}
        require(
            files == set((model.LEAN / family).rglob("*.lean")) and len(files) == n,
            "worker proof inventory",
        )
    listing = "".join(
        f"{audit.sha(data)}  {name}\n" for name, data in sorted(sources.items())
    )
    require(
        len(sources) == 157 and audit.sha(listing.encode()) == SOURCES,
        "service dependency inventory",
    )
    return sources


def invoke(work, *args):
    result = subprocess.run(
        ["lean", "-s65536", *args],
        cwd=work,
        env={
            **os.environ,
            "LEAN_PATH": os.pathsep.join([str(work), *raw_claims.packages()]),
        },
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=LIMITS["per_lean_command_seconds"],
    )
    if result.returncode:
        print(result.stdout.decode(errors="replace"), flush=True)
        result.check_returncode()
    return result.stdout


def rebuild(work, sources, report):
    file = model.LEAN / "lean-toolchain"
    toolchain = bounded(file)
    require(audit.sha(toolchain) == report["proof_inputs"][str(file)], "Lean toolchain")
    (work / "lean-toolchain").write_bytes(toolchain)
    log = bytearray()
    manifest = bounded(transport.REVIEW)
    require(audit.sha(manifest) == transport.MANIFEST, "worker manifest")
    expected = json.loads(manifest)["audits"]
    audits = {}
    for name, data in sources.items():
        local = work / name
        local.parent.mkdir(parents=True, exist_ok=True)
        local.write_bytes(data)
        log.extend(f"{audit.sha(data)} {name}\n".encode())
        production = name.parts[0] == "LambdaSigil"
        flags = [] if production else ["-DwarningAsError=true"]
        result = invoke(work, *flags, "-o", name.with_suffix(".olean"), name)
        require(local.with_suffix(".olean").is_file(), "missing service proof")
        if str(name) in expected:
            audits[str(name)] = [result.count(b"Audited "), audit.sha(result)]
            log.extend(result)
        elif not production:
            require(not result, "unexpected diagnostic " + str(name))
    require(
        audits == expected and sum(n for n, _ in audits.values()) == 144,
        "service theorem audit",
    )
    require(bounded(work / "lean-toolchain") == toolchain, "changed toolchain")
    return bytes(log)


# Only the issuer seal (bytes 61..92) varies by native build. Use the original
# issuer to regenerate the reviewed fixture pins in memory. Never compile or
# publish the reference records in place of the actual ones.
REFERENCE_COMPILER = (
    "sha256:de3548b81acc6ddf9233e2023a906824db49388d4b902edbbe26f6b6f49239cb"
)


def compiler_identity(inputs):
    """Reproduce the native release exporter's identity without executing a submitted binary."""
    digest = hashlib.sha256(b"SIGIL-COMPILER-IDENTITY\0V1\0")

    def add(label, data):
        for blob in (label.encode(), data):
            digest.update(struct.pack(">Q", len(blob)))
            digest.update(blob)

    root = Path("crates/sigil-compiler/src")
    text = bounded(root / "package.rs").decode()
    table = (
        text.split("const COMPILER_ID_INPUTS:", 1)[1]
        .split("= &[", 1)[1]
        .split("];", 1)[0]
    )
    entry = re.compile(r'\(\s*"([^"]+)"\s*,\s*include_bytes!\("([^"]+)"\)\s*,?\s*\),')
    pairs = entry.findall(table)
    require(
        pairs and not entry.sub("", table).strip() and len(dict(pairs)) == len(pairs),
        "compiler input list",
    )
    for label, relative in pairs:
        path = (root / relative).resolve().relative_to(Path.cwd())
        require(str(path) in inputs, "unreviewed compiler input")
        blob = bounded(path)
        require(audit.sha(blob) == inputs[str(path)], "changed compiler input")
        add(label, blob)

    def version(*args):
        return subprocess.check_output(args, text=True, timeout=10).strip()

    rustc = version("rustc", "--version", "--verbose")
    (host,) = re.findall(r"^host: (\S+)$", rustc, re.M)
    add("build/rustc", rustc.replace("\n", "\\n").encode())
    add(
        "build/target-profile",
        f"target={host};host={host};profile=release;opt_level=3;debug=false".encode(),
    )
    add("build/features", b"solver,json,functional-capture")
    try:
        z3 = version("z3", "--version")
    except (FileNotFoundError, subprocess.CalledProcessError):
        z3 = version("pkg-config", "--modversion", "z3")
    add("build/native-z3", z3.replace("\n", "\\n").encode())
    add("build/native-formal-checker", raw_claims.checker_identity().encode())
    add("build/lean-toolchain", bounded(model.LEAN / "lean-toolchain"))
    return "sha256:" + digest.hexdigest()


def companions(pilot, report):
    issuer = compiler_identity(report["proof_inputs"])
    require(report["compiler"] == issuer, "different native compiler identity")
    result = {}
    for key in audit.SUBJECTS:
        name = key + ".fcp"
        raw = bounded(pilot / name, 189)
        require(
            raw == companion.expected(pilot, key, issuer, b"\0\0")
            and audit.sha(raw) == report["companions"][name],
            "changed service companion",
        )
        result[key] = raw
    return result


def reference(live):
    require(
        set(live) == set(audit.SUBJECTS)
        and all(len(raw) == 189 for raw in live.values()),
        "service seal inventory",
    )
    seal = approval.digest(
        b"SIGIL-FCP/compiler/v1\0default-options\0" + REFERENCE_COMPILER.encode()
    )
    return {key: raw[:61] + seal + raw[93:] for key, raw in live.items()}


def proof_data(pilot):
    # Both passes consume precisely one snapshot. Never fetch live evidence
    # a second time between checking the reference and building the real proof.
    return (
        bounded(pilot / "Subjects.lean"),
        bounded(pilot / "subjects.log"),
        {
            key: (
                bounded(pilot / f"{key}.bundle", 4 << 20),
                bounded(pilot / f"{key}.v9", 65536),
                bounded(approval.SOURCES[key], 65536),
            )
            for key in audit.SUBJECTS
        },
    )


def material(pilot, seals):
    return render(proof_data(pilot), seals)


def render(inputs, seals):
    """Construct the three service witnesses and their deterministic protocol tests."""
    script, transcript, subjects = inputs
    main = b"def main : IO Unit := do\n"
    require(script.count(main) == 1, "missing pilot replay")
    head, body = script.split(main)
    prefix, first, rest = transcript.partition(b"Raw echo steps ")
    require(first, "missing raw proof checks")
    files = {}
    claims = ["", "", ""]
    tests = ["", "", ""]
    results = ["", "", ""]
    for key in audit.SUBJECTS:
        ct = ".echo" if key == "echo" else ".firstLine"
        record, cert, source = subjects[key]
        fields = model.split_record(record)
        cp = seals[key]
        require(
            source == fields[2] and cp[29:61] == approval.digest(record),
            "service input mismatch",
        )
        text = json.dumps(source.decode(), ensure_ascii=False)
        files[key + ".fcp"] = cp
        files[key + ".v9"] = cert
        claims[
            0
        ] += f"""theorem worker_{key} (run : Wasm.Binding.verify record_{key} = true) :
    WorkerReply.ForRecord {ct} bundle_{key} ephemeralHost record_{key} :=
  WorkerReply.linked (binding_{key} run)
#print axioms worker_{key}
"""
        claims[1] += (
            model.literal("stable_" + key, cert)
            + "\n"
            + model.literal("digests_" + key, cp[29:])
            + "\n"
        )
        claims[1] += f"""def endpoint_{key} := WorkerRequest.published {ct} record_{key}
    bundle_{key} stable_{key} digests_{key}
theorem child_{key} (run : Wasm.Binding.verify record_{key} = true) :
    WorkerRequest.AtEndpoint endpoint_{key} record_{key} ephemeralHost :=
  WorkerRequest.for_pilot (binding_{key} run) policy_{key} (by decide +kernel)
    (ByteArray.validateUTF8_eq_true_iff.mpr ({text} : String).isValidUTF8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms child_{key}
"""
        claims[
            2
        ] += f"""theorem service_{key} (run : Wasm.Binding.verify record_{key} = true) :
    WorkerStream.AtService endpoint_{key} record_{key} ephemeralHost :=
  WorkerStream.for_pilot (child_{key} run).1
#print axioms service_{key}
"""
        tests[0] += (
            f'  WorkerReply.checkFixture "{key}" {ct} record_{key} bundle_{key}\n'
        )
        tests[1] += f'  WorkerRequest.checkChild "{key}" endpoint_{key} record_{key}\n'
        tests[2] += f'  WorkerStream.checkService "{key}" endpoint_{key} record_{key}\n'
        tail = cp + b"".join(map(transport.field, (fields[1], fields[2], record, cert)))
        for n, data in enumerate(
            (
                b"",
                b"\xff\0\r",
                b"\n\0",
                b"\xff\n\xfe\n",
                b"x" * 4095 + b"\n",
                b"\xff" * 4096,
                b"",
            )
        ):
            name = f"{key}-{n}"
            nonce = approval.digest(name.encode())
            request = transport.VERSION + nonce + bytes([n != 6]) + tail
            if n != 6:
                request += struct.pack(">Q", transport.MAX) + transport.field(data)
            tag = approval.digest(request)
            response = transport.VERSION + tag
            if n != 6:
                cost, payload = transport.answer(key, data)
                response += struct.pack(">Q", cost) + transport.field(payload)
            for label, raw in {
                "input": data,
                "nonce": nonce,
                "request": request,
                "digest": tag,
                "different": approval.digest(request + b"\0"),
                "response": response,
            }.items():
                files[f"{name}.{label}"] = raw
            row = f"{name} request {len(request)} reply {len(response)} matched\n"
            if n != 6:
                results[0] += "Worker " + row
            results[1] += "Child " + row
            results[2] += f"Stream {name} 3 complete schedules and 27 faults matched\n"
    imports = b"import WorkerStream.Fixtures\nimport WorkerRequest.Fixtures\nimport WorkerReply.Fixtures\n"
    files["Concrete.lean"] = (
        imports
        + head
        + "".join(claims).encode()
        + main
        + body
        + "".join(tests).encode()
    )
    axioms = "".join(
        f"'{role}_{key}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        for role in ("worker", "child", "service")
        for key in audit.SUBJECTS
    )
    log = prefix + axioms.encode() + first + rest + "".join(results).encode()
    require(len(files) == 133, "service fixture count")
    return files, log


def fixture_list(files):
    return "".join(
        f"{audit.sha(data)}  {name}\n" for name, data in sorted(files.items())
    ).encode()


def check_files(work, files):
    for name, expected in files.items():
        require(bounded(work / name) == expected, "changed fixture " + name)


def fixtures(pilot, work, live):
    inputs = proof_data(pilot)
    reviewed, expected_log = render(inputs, reference(live))
    require(
        audit.sha(fixture_list(reviewed)) == FIXTURES
        and audit.sha(reviewed["Concrete.lean"]) == ELABORATED
        and audit.sha(expected_log) == EVALUATED,
        "changed reference service fixtures",
    )
    files, log = render(inputs, live)
    require(log == expected_log, "different service outcomes")
    for name, data in files.items():
        with (work / name).open("xb") as out:
            out.write(data)
    check_files(work, files)
    return {
        "fixtures.sha256": fixture_list(files),
        "Concrete.lean": files["Concrete.lean"],
        "concrete.log": log,
    }, files


def invalid_proof(work, inventory):
    # Require the same declaration walker to reject the same service
    # type when a planted axiom supplies its proof.
    bad = (
        inventory.replace(
            b"open Lean",
            b"""open Lean

axiom planted : False
theorem fake_service (_run : Functional.Wasm.Binding.verify record_echo = true) :
    WorkerStream.AtService endpoint_echo record_echo ephemeralHost := False.elim planted""",
        )
        .replace(b"#[\x60service_echo,", b"#[\x60fake_service,")
        .replace(b"statements.jsonl", b"badstatements.jsonl")
        .replace(b"dependencies.jsonl", b"baddependencies.jsonl")
    )
    (work / "Bad.lean").write_bytes(bad)
    env = {
        **os.environ,
        "LEAN_PATH": os.pathsep.join([str(work), *raw_claims.packages()]),
    }
    result = subprocess.run(
        ["lean", "-s65536", "-DwarningAsError=true", "Bad.lean"],
        cwd=work,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=LIMITS["per_lean_command_seconds"],
    )
    require(result.returncode == 1 and result.stdout == BAD, "invalid proof control")
    return result.stdout


def compile_service(work, pilot, report):
    sources = libraries(report)
    inventory = bounded(HERE / "Inventory.lean")
    build = rebuild(work, sources, report)
    require(audit.sha(build) == BUILD, "changed compiler or audit transcript")
    generated, files = fixtures(pilot, work, companions(pilot, report))
    actual = invoke(
        work, "-DwarningAsError=true", "-o", "Concrete.olean", "--run", "Concrete.lean"
    )
    require(actual == generated["concrete.log"], "changed executable evidence")
    require((work / "Concrete.olean").is_file(), "missing concrete proof object")
    check_files(work, files)
    summary_path = work / "Inventory.lean"
    summary_path.write_bytes(inventory)
    summary = invoke(work, "-DwarningAsError=true", "Inventory.lean")
    require(summary == CENSUS, "changed service inventory")
    refusal = invalid_proof(work, inventory)
    for name, raw in sources.items():
        require(bounded(work / name) == raw, "changed private proof")
    require(bounded(summary_path) == inventory, "changed inventory code")
    require(libraries(report) == sources, "changed proof inputs")
    return {
        **generated,
        "concrete.log": actual,
        "build.log": build,
        "audit.log": summary,
        "refusal.log": refusal,
        **{
            k: bounded(work / k, OUTPUTS[k])
            for k in ("statements.jsonl", "dependencies.jsonl")
        },
    }


def constrain():
    ceilings = {
        resource.RLIMIT_CPU: LIMITS["cpu_seconds_per_process"],
        resource.RLIMIT_FSIZE: LIMITS["file_bytes"],
        resource.RLIMIT_CORE: LIMITS["core_bytes"],
    }
    if sys.platform == "linux":
        ceilings[resource.RLIMIT_AS] = LIMITS["address_space_bytes_linux"]
    for key, cap in ceilings.items():
        old = resource.getrlimit(key)
        value = min([cap] + [n for n in old if n != resource.RLIM_INFINITY])
        resource.setrlimit(key, (value, value))
        require(resource.getrlimit(key) == (value, value), "limit readback")


def worker(pilot, pin, output, fd):
    os.set_inheritable(fd, False)
    constrain()
    start = time.monotonic_ns()
    report = approval.reviewed(pilot, pin)
    with tempfile.TemporaryDirectory(dir=output) as temp:
        artifacts = compile_service(Path(temp), pilot, report)
    require(artifacts.keys() == OUTPUTS.keys(), "worker output inventory")
    for name, data in artifacts.items():
        require(0 < len(data) <= OUTPUTS[name], "worker output bounds")
        with (output / name).open("xb") as f:
            require(f.write(data) == len(data), "short worker write")
            f.flush()
            os.fsync(f.fileno())
    require(approval.reviewed(pilot, pin) == report, "changed pilot")
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    response = supervisor.encode(
        {
            "logs": {name: audit.sha(data) for name, data in artifacts.items()},
            "wall_ns": time.monotonic_ns() - start,
            "largest_child_rss_bytes": rss * (1 if sys.platform == "darwin" else 1024),
        }
    )
    require(0 < len(response) <= supervisor.MAX_RESULT, "oversize worker result")
    require(os.write(fd, response) == len(response), "short worker result")
