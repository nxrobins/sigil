"""Replay modeled worker protocols against fresh M5 records. No real worker runs.

Only the bundle and v9 encodings are compiler observations. All companion
seals, nonces, clocks and scheduling traces are deterministic model inputs.
"""

import hashlib
import json
import os
import struct
import subprocess
from graphlib import TopologicalSorter

import families
import model
import raw_claims
from baseline import digest, require

MAX = 2**64 - 1
VERSION = b"SIGIL-W\x01"
PINS = {
    "echo": "950a6eb9543fe7e149cf7de1abffa7db9dd870e4c968fd75d15fafc3e99b651d",
    "line": "051743903aaed9eccb819deb72b6c4e8240e5dc76fff4335b929c32f870e60cc",
    "advance": "c59785eb938c37d676142f68eed78d87e25b3ea4bb759eb475746fb69f61eab2",
}
SUBJECTS = "51efaaaee932cd9adc4df5ac5bbf57f98bc6bfff682486e29051dc48fbd6accc"
MANIFEST = "de771264bb748848e189e7542ba78f36e0cbb0732193ff97ba801596512f46ab"


def sha(data):
    return hashlib.sha256(data).digest()


def synthetic(label):
    return sha(b"SIGIL offline worker model only\0" + label.encode("ascii"))


def companion(key, purpose, generation, ceiling):
    policy = struct.pack(">BQHQ", 1 if key == "echo" else 2, generation, 4096, ceiling)
    record = bytes.fromhex(model.EXPECTED[key + ".bundle"])
    seals = b"".join(
        synthetic(purpose + "/" + role)
        for role in ("compiler", "runtime", "proof", "kernel")
    )
    return b"SIGIL-FCP\x01" + policy + record + seals


def field(data):
    return struct.pack(">I", len(data)) + data


def answer(key, data):
    if key == "echo":
        return 0, data
    head, sep, _ = data.partition(b"\n")
    return len(head) + 1, head + sep


def packets(key, bundle, cert):
    """Independent byte oracle for six calls and one install in each suite."""
    parts = model.fields(bundle)
    cp = companion(key, "endpoint", 1, MAX)
    files = {key + ".fcp": cp, key + ".v9": cert}
    tail = cp + b"".join(map(field, [parts[1], parts[2], bundle, cert]))
    cases = [
        b"",
        b"\xff\0\r",
        b"\n\0",
        b"\xff\n\xfe\n",
        b"x" * 4095 + b"\n",
        b"\xff" * 4096,
        b"",
    ]
    for n, xs in enumerate(cases):
        base = f"{key}-{n}"
        nonce = synthetic(base)
        request = VERSION + nonce + bytes([n != 6]) + tail
        if n != 6:
            request += struct.pack(">Q", MAX) + field(xs)
        tag = sha(request)
        response = VERSION + tag
        if n != 6:
            charge, output = answer(key, xs)
            response += struct.pack(">Q", charge) + field(output)
        for label, value in {
            "input": xs,
            "nonce": nonce,
            "request": request,
            "digest": tag,
            "different": sha(request + b"\0"),
            "response": response,
        }.items():
            files[f"{base}.{label}"] = value
    return files


def events(size, pending=False):
    """Interrupt, block for one millisecond, then split after two bytes."""
    if size is None:
        return "-"
    parts = ["I@0", "B@1"]
    if size:
        parts.append("2@1000001")
        if size > 2:
            parts.append(f"{size - 2}@1000002")
    parts.append("T@10000000000" if pending else "E@1000003")
    return ",".join(parts)


def inputs():
    for length in range(5):
        for bits in range(4**length):
            yield bytes((0, 10, 13, 255)[bits // 4**i % 4] for i in range(length))
    yield from [b"a" * 136, b"a" * 4096, b"\xff" * 4095 + b"\n"]


def reads():
    """Public model traces. Budget checks use the full input length."""
    for key in PINS:
        yield f"{key} signed install {events(40)}"
        if key == "line":
            for name, n in [
                ("before_read", 0),
                ("short_read", 2),
                ("before_eof", 56),
                ("after_holds", 56),
            ]:
                yield f"line control {name} {events(n, name != 'after_holds')}"
        i = 0
        for data in inputs():
            cost, output = answer(key, data)
            echo = key == "echo"
            for budget in [0, MAX] if echo else [cost, cost - 1, MAX]:
                size = 52 + len(output) if echo or budget >= len(data) + 1 else None
                yield f"{key} signed {i} {events(size)}"
                i += 1
        yield f"{key} signed stale -"
        for route in ("forge", "mcp", "serve", "library"):
            base = f"{key} {route}"
            yield f"{base} install {events(40)}"
            cuts = ["ok", "present", "fuel", "grant", "oversize", "pipe", "recover"]
            if base == "echo forge":
                cuts += [
                    "busy",
                    "held0",
                    "held1",
                    "held2",
                    "held3",
                    "recovered",
                    "timeout",
                    "expired",
                    "clock",
                    "alive",
                ]
            no_wire = {
                "present",
                "fuel",
                "grant",
                "oversize",
                "pipe",
                "busy",
                "timeout",
                "masked",
                "latched",
                "stale",
            }
            for cut in [*cuts, "masked", "latched", "stale"]:
                size = None if cut in no_wire else (55 if key == "echo" else 54)
                yield f"{base} {cut} {events(size)}"
            yield f"{base} pipe_install -"
            if base == "echo forge":
                yield f"{base} expired_install {events(40)}"


def sends():
    """Both writer arms have seven fault or progress classes plus a normal path."""
    variants = [("normal", 2, 0)]
    for arm, label in enumerate(["install", "call"]):
        for i, kind in enumerate(
            [
                "zero",
                "prefix",
                "flushed",
                "late_zero",
                "late_prefix",
                "late_flushed",
                "split",
            ],
            1,
        ):
            variants.append((label + "_" + kind, arm, i))

    def wire(size, mode):
        return events([size, 0, 2, size, 0, 2, size, size][mode], mode in (4, 5, 6))

    for label, arm, mode in variants:
        for key in PINS:
            name = f"{key} {label}"
            yield f"{name} wrong -"
            yield f"{name} install {wire(40, mode if arm == 0 else 0)}"
            if arm == 0 and mode != 7:
                continue
            args = [("call", 4)]
            if mode in (0, 7):
                args += [
                    ("two", 2),
                    ("max", 4096),
                    ("lf", 3 if key == "echo" else 2),
                    ("empty", 0),
                ]
            for op, n in args:
                yield f"{name} {op} {wire(52 + n, mode if arm == 1 else 0)}"
            yield f"{name} stale -"


def launches(serial):
    """Two overlapping launches versus serialization with one delayed attempt."""
    for i in range(1711):
        x, y, z = 3 * i, 3 * i + 1, 3 * i + 2
        stamps = "-"
        if serial:
            stamps = "0,1000000,1000001" if i == 1 else "0,1"
        elif i == 0:
            x, y, z = 0, 2, 3
        elif i == 1:
            x, y, z = 1, 4, 5
        yield f"{i} model only schedule 0 1000001 {stamps} {x} {y} {z}"


def traces():
    return {
        label + ".log": ("\n".join(rows) + "\n").encode()
        for label, rows in (
            ("events", reads()),
            ("sender-events", sends()),
            ("reference", launches(False)),
            ("gated", launches(True)),
        )
    }


def field32(data):
    require(len(data) == 32, "worker digest width")
    return f"⟨{list(data)},by decide +kernel⟩"


def literal(name, data):
    return model.literal(name, data)


def generate(out):
    require(
        digest((out / "Subjects.lean").read_bytes()) == SUBJECTS,
        "worker proof subjects",
    )
    files = traces()
    records = {k: field32(bytes.fromhex(model.EXPECTED[k + ".bundle"])) for k in PINS}
    code = [
        """import Subjects
import WorkerReply.Fixtures
import WorkerRequest.Fixtures
import WorkerStream.Fixtures
import WorkerSend.Cases
import WorkerLaunch.Cases

namespace WorkerModel
open Functional
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
""",
        "def modelRecords : List WorkerReply.Digest := ["
        + ",".join(records.values())
        + "]",
    ]
    tests = []
    readers = []
    senders = []
    for key, pin in PINS.items():
        ct = ".echo" if key == "echo" else ".firstLine"
        bundle = (out / (key + ".bundle")).read_bytes()
        cert = (out / (key + ".v9")).read_bytes()
        require(
            digest(bundle) == model.EXPECTED[key + ".bundle"] and digest(cert) == pin,
            f"worker inputs {key}",
        )
        files.update(packets(key, bundle, cert))
        source = json.dumps(model.fields(bundle)[2].decode(), ensure_ascii=False)
        code += [
            literal("cert_" + key, cert),
            literal("seals_" + key, files[key + ".fcp"][29:]),
        ]
        code.append(f"""
def endpoint_{key} := WorkerRequest.published {ct} record_{key} bundle_{key} cert_{key} seals_{key}
theorem worker_{key} (run : Wasm.Binding.verify record_{key} = true) :
    WorkerReply.ForRecord {ct} bundle_{key} ephemeralHost record_{key} :=
  WorkerReply.linked (binding_{key} run)
theorem child_{key} (run : Wasm.Binding.verify record_{key} = true) :
    WorkerRequest.AtEndpoint endpoint_{key} record_{key} ephemeralHost :=
  WorkerRequest.for_pilot (binding_{key} run) policy_{key} (by decide +kernel)
    (ByteArray.validateUTF8_eq_true_iff.mpr ({source} : String).isValidUTF8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem service_{key} (run : Wasm.Binding.verify record_{key} = true) :
    WorkerStream.AtService endpoint_{key} record_{key} ephemeralHost :=
  WorkerStream.for_pilot (child_{key} run).1
""")
        tests += [
            f'WorkerReply.checkFixture "{key}" {ct} record_{key} bundle_{key}',
            f'WorkerRequest.checkChild "{key}" endpoint_{key} record_{key}',
            f'WorkerStream.checkService "{key}" endpoint_{key} record_{key}',
        ]
        for family, target, function, limits in [
            ("Lease", "Slot", "for_slot", [("first", 1, 4097), ("second", 2, 4097)]),
            (
                "Startup",
                "Startup",
                "at_startup",
                [("first", 1, 4097), ("second", 2, 4097)],
            ),
            (
                "Process",
                "Process",
                "at_process",
                [("limited", 1, 4097), ("wide", 1, MAX)],
            ),
            ("Read", "Read", "at_read", [("limited", 1, 4097), ("wide", 1, MAX)]),
            ("Send", "Send", "at_send", [("wide", 1, MAX)]),
            (
                "Launch",
                "Launch",
                "at_launch",
                [("baseline", 1, MAX), ("serialized", 1, MAX), ("limited", 1, 4097)],
            ),
        ]:
            who = f"{family.lower()}_{key}"
            suffix = "" if family == "Lease" else " modelRecords"
            implicit = "" if family == "Lease" else " _"
            code.append(f"""
theorem {who} (run : Wasm.Binding.verify record_{key} = true) :
    Worker{family}.At{target} endpoint_{key} record_{key} ephemeralHost{suffix} :=
  Worker{family}.{function} (child_{key} run).1{implicit}
""")
            args = []
            digests = []
            for mode, gen, ceiling in limits:
                tag = f"{who}_{mode}"
                purpose = (
                    "Launch/serialized"
                    if family == "Launch" and mode == "limited"
                    else family + "/" + mode
                )
                cp = companion(key, purpose, gen, ceiling)
                args.append("held_" + tag)
                digests.append(field32(sha(cp)))
                code.append(f"""
def policy_{tag} : Wasm.Review.Policy :=
  ⟨endpoint_{key}.frozen.policy.required,{gen},4096,{ceiling}⟩
def held_{tag} := WorkerLease.rebind endpoint_{key} policy_{tag} {list(cp[29:])}
theorem {tag} (run : Wasm.Binding.verify record_{key} = true) :
    Worker{family}.At{target} held_{tag} record_{key} ephemeralHost{suffix} ∧
    held_{tag}.frozen.original.companion = {list(cp)} :=
  ⟨Worker{family}.{function} (WorkerLease.same_subject (child_{key} run).1
      (policy := policy_{tag}) rfl (by unfold Wasm.Review.Policy.Valid; decide +kernel)
      (by decide +kernel)){implicit},by decide +kernel⟩
""")
            if family == "Lease":
                tests.append(f'WorkerLease.replayCuts "{key}" {args[0]} {args[1]}')
            elif family in ("Startup", "Process", "Read"):
                action = (
                    "WorkerStartup.replayCases"
                    if family == "Startup"
                    else "WorkerProcess.runCases"
                )
                tests.append(
                    f'{action} "{key}" {args[0]} {args[1]} modelRecords {records[key]} {digests[0]} {digests[1]}'
                )
                if family == "Read":
                    readers.append(f'("{key}",{args[0]},{args[1]})')
            elif family == "Send":
                senders.append(f'("{key}",{args[0]},{records[key]},{digests[0]})')
    code.append("end WorkerModel\n")
    tests += [
        "WorkerRead.checkLog [" + ",".join(readers) + "]",
        "WorkerSend.checkLog [" + ",".join(senders) + "] modelRecords",
        "WorkerLaunch.compare",
    ]
    files["Transport.lean"] = "\n".join(code).encode()
    files["Examples.lean"] = (
        "import Transport\nopen WorkerModel\nset_option maxRecDepth 32768\nset_option maxHeartbeats 50000000\n"
        + "".join(f"#eval {test}\n" for test in tests)
    ).encode()
    return files


# Walk checked declarations independently of the three built-in audit logs.
# Include named theorems from all nine families and every generated theorem.
INVENTORY = """import Transport

open Lean
private def allowed : Array Name := #[`Classical.choice, `Quot.sound, `propext]
private def workerNamespaces : Array Name := #[
  `WorkerReply, `WorkerRequest, `WorkerStream, `WorkerLease, `WorkerStartup,
  `WorkerProcess, `WorkerRead, `WorkerSend, `WorkerLaunch, `WorkerModel]

set_option maxHeartbeats 50000000
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true

run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (n,d) in env.constants.toList do
    if workerNamespaces.any (·.isPrefixOf n) && !n.isInternal then
      if let .axiomInfo _ := d then throwError "unexpected axiom {n}"
      if let .thmInfo _ := d then
        if (← findDeclarationRanges? n).isSome && !(← isProjectionFn n) then
          roots := roots.push n
  let names := roots.qsort Name.lt
  let mut work := names.toList
  let mut seen : Std.HashSet Name := {}
  let graph ← IO.FS.Handle.mk "dependencies.jsonl" .write
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    unless seen.contains n do
      seen := seen.insert n
      let some info := env.checked.get.find? n | throwError "missing declaration {n}"
      let ax := match info with | .axiomInfo _ => true | _ => false
      if ax && !allowed.contains n then throwError "unapproved axiom {n}"
      let deps := info.getUsedConstantsAsSet.toArray.qsort Name.lt
      graph.putStrLn (toJson (n.toString,ax,deps.map Name.toString)).compress
      work := deps.toList ++ work
  graph.flush
  let statements ← IO.FS.Handle.mk "statements.jsonl" .write
  for n in names do
    let some (.thmInfo th) := env.checked.get.find? n | throwError "missing theorem {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "unexpected assumption {n} {axioms}"
    let ty ← Elab.Command.liftTermElabM do Meta.ppExpr th.type
    statements.putStrLn (toJson (n.toString,ty.pretty 240,axioms.map Name.toString)).compress
  statements.flush
  IO.println s!"Audited {roots.size} theorems and {seen.size} declarations"
"""


def refusal(root, search):
    # A fresh transitive dependency outside the audited namespaces must be caught.
    bad = root / "refusal"
    planted = """axiom planted : False
theorem indirect : True := False.elim planted
theorem WorkerModel.exposed : True := indirect
"""
    src = INVENTORY.replace("run_cmd do", planted + "run_cmd do")
    families.snapshot(bad, {"Planted.lean": src.encode()})
    result = subprocess.run(
        ["lean", "-s65536", "-DwarningAsError=true", "Planted.lean"],
        cwd=bad,
        env={**os.environ, "LEAN_PATH": search},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=120,
    )
    (bad / "refusal.log").write_bytes(result.stdout)
    require(
        result.returncode == 1 and b"unapproved axiom planted" in result.stdout,
        "worker assumption control",
    )


REVIEW = model.LEAN / "worker-replay.json"
GENERATED = "5898c152b52b8a7f6590bf4cc27c1f6695618c629c31957949a0c5868a4069ce"
RESULTS = {
    "Examples.log": "fdb5eccd4b15c726b9a9276021858e712732ac3e04d4182966d3e35b05fe2ae4",
    "statements.jsonl": "111fca7687af794939e98f023fb981d12d8c2ed61d3f85b1ca278cbb26a8f893",
    "dependencies.jsonl": "beb30d618354beb03b9cb0e67a627e2536e317f0cc63e00fc0fee954b3918655",
}


def static():
    raw = REVIEW.read_bytes()
    require(digest(raw) == MANIFEST, "worker replay manifest")
    reviewed = json.loads(raw)
    files = families.inputs(reviewed["inputs"])
    require(len(files) == 85, "worker module count")
    return files, reviewed["audits"]


def build(root, search, files):
    """Only Worker* modules are new. Subjects and Wasm are the endpoint's fresh builds."""
    graph = TopologicalSorter()
    for name, data in files.items():
        deps = set(families.imports(data)) - {"Functional/Wasm/Admission.lean"}
        require(deps <= files.keys(), "unexpected worker import " + name)
        graph.add(name, *sorted(deps))
    logs = {}
    for name in graph.static_order():
        target = (root / name).with_suffix(".olean")
        log = families.invoke(root, search, ["-o", target, name])
        require(target.is_file(), name)
        if log:
            target.with_suffix(".log").write_bytes(log)
            logs[name] = log
    return logs


def run(out):
    out = out.resolve()
    root = out / "transport"
    root.mkdir(mode=0o700)
    static_files, audits = static()
    generated = generate(out)
    fingerprints = {k: digest(v) for k, v in generated.items()}
    require(
        digest(json.dumps(fingerprints, sort_keys=True).encode()) == GENERATED,
        "changed worker fixtures",
    )
    toolchain = (model.LEAN / "lean-toolchain").read_bytes()
    require(
        digest(toolchain) == families.manifest()["inputs"]["lean-toolchain"],
        "worker Lean toolchain",
    )
    files = {
        **static_files,
        **generated,
        "Inventory.lean": INVENTORY.encode(),
        "lean-toolchain": toolchain,
    }
    families.snapshot(root, files)
    search = os.pathsep.join([str(root), str(out / "olean"), *raw_claims.packages()])
    logs = build(root, search, static_files)
    require(families.audit(logs, audits) == 144, "worker static theorem logs")
    require(
        not families.invoke(root, search, ["-o", "Transport.olean", "Transport.lean"]),
        "worker witnesses",
    )
    audit = families.invoke(root, search, ["Inventory.lean"])
    (root / "Inventory.log").write_bytes(audit)
    require(
        audit == b"Audited 437 theorems and 16914 declarations\n",
        "worker dependency closure",
    )
    refusal(root, search)
    examples = families.invoke(root, search, ["Examples.lean"])
    (root / "Examples.log").write_bytes(examples)
    require(
        {name: digest((root / name).read_bytes()) for name in RESULTS} == RESULTS,
        "worker replay transcript",
    )
    require(
        all((root / k).read_bytes() == v for k, v in files.items()),
        "worker replay snapshot changed",
    )
    require(
        static() == (static_files, audits) and generate(out) == generated,
        "worker replay inputs changed",
    )
    print(
        "Worker model only. Checked 437 theorem roots, 567 stream faults and both launch schedules.",
        flush=True,
    )
    return {
        "status": "model-only",
        "manifest": MANIFEST,
        "modules": 85,
        "theorem_roots": 437,
        "declarations": 16914,
        "fixtures": GENERATED,
        "results": RESULTS,
    }
