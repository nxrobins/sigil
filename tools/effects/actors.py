"""Offline research replay for counter actors, transfers and batched drains.

Run from the repository root with a fresh directory. Inspection requires
the aggregate manifest digest from a previous trusted run. No release or
execution authority is granted by either action.
"""

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools/functional"), str(ROOT / "tools")]

import approval  # noqa: E402
import endpoint  # noqa: E402
import supervisor  # noqa: E402
from baseline import require  # noqa: E402
from supervisor import bounded, encode  # noqa: E402

from functional_evidence import audit, record, service, supervise  # noqa: E402
from functional_evidence.audit import sha  # noqa: E402

MANIFEST = Path("proofs/lean/m7-actors.json")
MANIFEST_PIN = "081b353d4df6d09a86cb48c8d3292878dd856b74d44c791d69ad971ed8e8ad36"
CLI = ROOT / "target/release/sigil"
SUITES = ("counter", "transfer", "batches")


def hashes(files):
    return {k: sha(v) for k, v in files.items()}


def command(args, cwd=ROOT, status=0):
    result = subprocess.run(
        args,
        cwd=cwd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=300,
        env={
            **os.environ,
            "SIGIL_Z3_CACHE": "off",
            "LEAN_PATH": str(cwd),
            "CARGO_TARGET_DIR": str(CLI.parents[1]),
            "CARGO_NET_OFFLINE": "true",
        },
    )
    require(
        result.returncode == status,
        f"{args[0]} exited {result.returncode}: {result.stdout[-512:]!r}",
    )
    return result.stdout


def reviewed():
    raw = bounded(MANIFEST)
    require(sha(raw) == MANIFEST_PIN, "actor inventory")
    meta = json.loads(raw)
    lean = endpoint.LEAN
    sources = {name: bounded(lean / name) for name in meta["inputs"]}
    require(hashes(sources) == meta["inputs"], "actor proof input")
    require(
        {
            str(p.relative_to(lean))
            for key in SUITES
            for p in (lean / ("Actor" + key.title())).iterdir()
            if p.suffix in {".lean", ".rs", ".sigil", ".py"}
        }
        == {n for n in sources if n.startswith("Actor")},
        "actor module set",
    )
    require(
        all(sha(bounded(Path(n))) == h for n, h in meta["tools"].items()),
        "actor tool input",
    )
    # Check the pinned engine and the direct runtime/Wasmtime lockfile edges.
    endpoint.profile()
    pilot = endpoint.proof_inputs()
    require(
        len(pilot) == 789 and endpoint.input_digest(pilot) == record.PILOT_INPUTS,
        "pilot input drift",
    )
    return meta, sources


def binding(meta):
    return {
        "inventory": MANIFEST_PIN,
        "tools": meta["tools"],
        "pilot_inventory": record.PILOT_INPUTS,
        "driver": sha(bounded(Path(__file__))),
        "commit": command(["git", "rev-parse", "HEAD"]).decode().strip(),
        "platform": [os.uname().sysname, os.uname().release, os.uname().machine],
        "toolchain": {
            **record.toolchain(),
            "rustc": command(["rustc", "-vV"]).decode().strip(),
            "cargo": command(["cargo", "--version"]).decode().strip(),
        },
        "cli": record.image_hash(CLI),
    }


def compiler():
    """Select only the solver CLI and its release libraries from this Cargo build."""
    raw = command(
        [
            "cargo",
            "build",
            "--quiet",
            "--locked",
            "--offline",
            "--release",
            "-p",
            "sigil",
            "--bin",
            "sigil",
            "--features",
            "solver",
            "--message-format=json",
        ]
    )
    artifacts = [
        x
        for x in map(json.loads, raw.splitlines())
        if x["reason"] == "compiler-artifact"
    ]
    require(
        [x["executable"] for x in artifacts if x["target"]["name"] == "sigil"]
        == [str(CLI)],
        "CLI selection",
    )
    deps = CLI.parent / "deps"
    args = ["rustc", "--edition=2024", "-O", "-Dwarnings", "-L", f"dependency={deps}"]
    for name, features in (
        ("sigil_abi", set()),
        ("sigil_runtime", {"default", "solver"}),
        ("sigil_compiler", {"json", "solver", "z3"}),
    ):
        selected = [x for x in artifacts if x["target"]["name"] == name]
        require(
            len(selected) == 1
            and selected[0]["profile"]["opt_level"] == "3"
            and set(selected[0]["features"]) == features,
            "library profile " + name,
        )
        paths = [Path(v) for v in selected[0]["filenames"] if v.endswith(".rlib")]
        require(
            len(paths) == 1
            and paths[0].parent == deps
            and paths[0].name.startswith("lib" + name + "-"),
            "library selection",
        )
        args += ["--extern", name + "=" + str(paths[0])]
    return args


def counter_cases():
    high = 2**64 - 1
    # Full production grant, synthetic smaller ledgers and rebootstrap.
    for budget in (136, 0, 1, 2, 3, 17, 136):
        yield (0, budget, 0, 0, 0, 0)
        yield (2, 0, 0, 0, 0, 0)
        value = 0
        for i in range(3):
            for n in (
                0,
                1,
                2,
                3,
                max(0, budget - 1),
                budget,
                budget + 1,
                135,
                136,
                137,
                2**63 - 1,
                2**63,
                high,
            ):
                variant = (i + n) % 4
                yield (1, 1, variant, 16, value, n)
                new = value + min(budget, n if n < 2**63 else 0)
                yield (1, 1, 3 - variant, 16, new + 1, 0)
                yield (1, 1, variant, 16, new, 0)
                for _ in range(3):
                    yield (2, 0, 0, 0, 0, 0)
                value = new
        for k in range(20):
            for tag in range(8):
                yield (1, 1, tag, k, value, 0)
            for _ in range(8):
                yield (2, 0, 0, 0, 0, 0)
        for dst in (0, 2, high):
            yield (1, dst, 7, 1, high, high)
        yield (2, 0, 0, 0, 0, 0)
        yield (1, 1, 0, 16, value, 1)
        yield (1, 1, 3, 16, value + 1, 2)


def counter_predictions():
    for op, dst, flags, n, x, y in counter_cases():
        reply = 2**64
        if op == 0:
            initial = dst
            count = 0
            balance = initial
            queue = []
            total = 2
            status = 0
        elif op == 1:
            if dst != 1:
                status = 2
            elif len(queue) == 65536:
                status = 3
            else:
                status = 1
                payload = (
                    x.to_bytes(8, "little") + y.to_bytes(8, "little") + bytes(3)
                )[:n]
                queue.append((flags, payload))
                total += 1
        elif not queue:
            status = 4
        else:
            tag, payload = queue.pop(0)
            if tag & 4:
                status = 5
            elif len(payload) != 16:
                status = 6
            else:
                balance = initial
                expected = int.from_bytes(payload[:8], "little")
                left = int.from_bytes(payload[8:], "little", signed=True)
                if expected != count:
                    status = 7
                else:
                    while balance and left > 0:
                        left -= 1
                        count = (count + 1) % (2**64)
                        balance -= 1
                    if not balance:
                        status = 8
                    else:
                        balance -= 1
                        reply = count
                        total += 1
                        status = 9
        yield [status, balance, len(queue), total, count, reply]


def transfer_cases():
    words = (0, 1, 2, 3, 4, 5, 6, 2**63 - 1, 2**63, 2**64 - 1)
    for seed in range(24):
        yield (0, 0, 0)
        count = 4
        resets = 0
        for i in range(12):
            # Use batches to exercise pending sends across errors.
            if i == seed % 4:
                yield (2, 0, 0)
            for j in range(10):
                steps = words[(i + j + seed) % 10]
                x = count + int((i * 10 + j + seed) % 11 == 0)
                yield (1, x, steps)
                work = steps if steps < 2**63 else 0
                stale = x != count
                if not stale:
                    count += min(5, work)
                if (stale or work >= 5) and resets < 2:
                    count = 0
                    resets += 1
            for _ in range(10):
                yield (2, 0, 0)
        yield (2, 0, 0)
        yield (2, 0, 0)


def transfer_predictions():
    for op, x, y in transfer_cases():
        raw = result = 2**64
        if op == 0:
            status, count, balance, total, resets = 0, 3, 0, 10, 0
            q = [(3, 1)]
        elif op == 1:
            q.append((x, y))
            status = 1
            total += 1
        elif not q:
            status = 3
        else:
            x, y = q.pop(0)
            balance = 5
            if x != count:
                status = 6
            else:
                n = int.from_bytes(y.to_bytes(8, "little"), "little", signed=True)
                while balance and n > 0:
                    balance -= 1
                    count = (count + 1) % 2**64
                    n -= 1
                if not balance:
                    status = 7
                else:
                    status = 8
                    balance -= 1
                    total += 1
                    result = count
            raw = count
            if result == 2**64 and resets < 2:
                resets += 1
                balance, count, status = 5, 0, 4
                total += 1
        yield [status, balance, len(q), total, resets, count, raw, result]


def batches_cases():
    # Each new bootstrap starts a fresh coordinator with four clients.
    word = 2**64
    seed = 17
    for session in range(32):
        yield (0, 0, 0, 0, 0)
        indices = [0] * 4

        def post(client, x, y, indices=indices):
            indices[client] += 1
            return (1, client, indices[client] - 1, x, y)

        def drain(n):
            return (2, 0, 0, n, 0)

        yield post(0, 4, 5)
        yield post(1, 6, 0)
        yield post(0, 0, 5)
        yield post(1, 5, 1)
        yield drain(0)
        yield drain((8, 1, 2, 3, 4, 5, 6, word - 1)[session % 8])
        yield drain(word - 1)
        yield drain(2)
        yield drain(2)
        # Each group starts at a known count. A stale job or exhaustion
        # is followed by another job with a meaningful expected value.
        value = 6
        for _ in range(48):
            seed = (6364136223846793005 * seed + 1442695040888963407) % word
            delta = (0, 1, 2, 3, 4, 5, 6, word // 2 - 1, word // 2, word - 1)[seed % 10]
            who = (seed >> 20) % 4
            yield post(who, value, 0)
            yield post((who + 1) % 4, value, 0)
            stale = (seed >> 32) % 4 == 0
            yield post(who, word - 1 if stale else value, delta)
            if not stale and delta < word // 2:
                value += min(delta, 5)
            yield post((who + 2) % 4, value, 1)
            value += 1
            yield drain((0, 1, 2, 3, 4, 5, word - 1)[(seed >> 40) % 7])
            yield drain(65536)
            yield drain(1)


def batches_predictions():
    for op, _, _, x, y in batches_cases():
        attempted = processed = 0
        notices = []
        if op == 0:
            pending = [(True, 3, 1)]
            tag, count, balance, total, resets = 0, 3, 0, 10, 0
        elif op == 1:
            pending.append((False, x, y))
            notices.append(1)
            tag = 1
        else:
            tag = 2
            for _ in range(min(x, len(pending))):
                parent, expect, steps = pending.pop(0)
                attempted += 1
                balance = 5
                if expect != count:
                    failure = 3
                else:
                    cost = 1 if steps >= 2**63 else steps + 1
                    count = (count + min(5, cost - 1)) % 2**64
                    balance = max(0, balance - cost)
                    if cost <= 5:
                        notices.append(2 if parent else 3)
                        continue
                    failure = 4
                if resets == 2:
                    tag = failure
                    break
                resets += 1
                notices.append(3 + resets)
                count, balance = 0, 5
            else:
                processed = attempted
        total += len(notices)
        yield (
            [tag, balance, len(pending), total, resets, attempted, processed, *notices],
            count,
        )


CASES = {"counter": counter_cases, "transfer": transfer_cases, "batches": batches_cases}
PREDICTIONS = {
    "counter": counter_predictions,
    "transfer": transfer_predictions,
    "batches": batches_predictions,
}


def plans(key):
    return "".join("\t".join(map(str, row)) + "\n" for row in CASES[key]()).encode()


def snapshot(meta, sources, key):
    suite = meta["suites"][key]
    prefix = "Actor" + key.title() + "/"
    if key == "batches":
        files = snapshot(meta, sources, "transfer")
        for name in ("Audit.lean", "Run.lean", "probe.rs", "plans.tsv"):
            files["ActorTransfer/" + name] = files.pop(name)
        original = files["ActorTransfer/probe.rs"]
        require(original.count(b"fn main() {") == 1, "probe boundary")
        files["ActorBatches/probe.rs"] = sources[prefix + "probe.rs"]
        files["probe.rs"] = (
            original.partition(b"fn main() {")[0] + files["ActorBatches/probe.rs"]
        )
    else:
        files = {name + ".lean": sources[name + ".lean"] for name in meta["deps"]}
        files["lean-toolchain"] = sources["lean-toolchain"]
        if key == "transfer":
            for name in ["Wire", "Image", "Machine", "Loop", "Iteration"]:
                path = "ActorCounter/" + name + ".lean"
                files[path] = sources[path]
        for name in ("probe.rs", key + ".sigil"):
            files[name] = sources[prefix + name]
    for name in suite["modules"]:
        path = prefix + name + ".lean"
        files[path] = sources[path]
    for name in ("Audit.lean", "Run.lean"):
        files[name] = sources[prefix + name]
    files["plans.tsv"] = plans(key)
    require(
        sha(encode(hashes(files))) == suite["files"], "unreviewed actor inputs " + key
    )
    return files


def compare(key, suite, machine, host):
    a, b = machine.splitlines(), host.splitlines()
    require(len(a) == len(b) == suite["proof"]["observations"]["rows"], "row count")
    for m, h, row in zip(a, b, PREDICTIONS[key](), strict=True):
        if key == "batches":
            visible, count = row
            row = [*visible, count]
        else:
            visible = row[: 4 if key == "counter" else 5]
        require(m == json.dumps(row).encode(), "machine result")
        require(h == json.dumps(visible).encode(), "host result")


def graph(key, suite, data):
    def rows(kind):
        values = list(map(json.loads, data[f"{key}-{kind}.jsonl"].splitlines()))
        require(len(dict(values)) == len(values), "duplicate theorem or declaration")
        return dict(values)

    roots = rows("statements")
    direct = rows("dependencies")
    closures = rows("closures")
    graph = {name: edges for name, (_, edges) in direct.items()}
    axioms = {name for name, (is_axiom, _) in direct.items() if is_axiom}
    prefix = "Actor" + key.title() + "."
    census = {
        "theorems": len(roots),
        "declarations": len(graph),
        "edges": sum(map(len, graph.values())),
    }
    require(
        census == suite["proof"]["proof"]
        and all(n.startswith(prefix) for n in roots)
        and roots.keys() == closures.keys()
        and axioms == audit.AXIOMS,
        "proof census",
    )
    seen = set()
    for name, (statement, claimed) in roots.items():
        reached = audit.closure(graph, name)
        require(
            statement and set(claimed) == set(closures[name]) == reached & axioms,
            "assumptions",
        )
        seen.update(reached)
    require(seen == graph.keys(), "unreachable declaration")
    for name, deps in suite["connections"].items():
        require(
            {prefix + k for k in deps.split()} <= audit.closure(graph, prefix + name),
            "missing connection " + name,
        )
    if key == "batches":
        require(
            {"ActorTransfer." + k for k in suite["parent"].split()}
            <= audit.closure(graph, prefix + "invariant"),
            "missing two-actor proof",
        )


def negative(key, script):
    name = "Actor" + key.title()
    return (
        script.replace(
            b"open Lean",
            f"open Lean\naxiom planted : False\ntheorem false_{key} : (1 : Nat) = 0 := False.elim planted".encode(),
        )
        .replace(
            b"  let statements",
            f"  roots := roots.map fun n => if n == `{name}.Witness.accepted then `false_{key} else n\n  let statements".encode(),
        )
        .replace(f'"{key}-'.encode(), b'"negative-')
    )


def variants(key, files):
    if key == "counter":
        name, wrong, before, after = "counter", "double", b"count + 1", b"count + 2"
    else:
        name, wrong, before, after = "transfer", "extra", b"Tick(3, 1)", b"Tick(3, 2)"
    src = files[name + ".sigil"]
    require(src.count(before) == 1, "actor operation")
    return {name: src, wrong: src.replace(before, after)}


def validate_subject(key, files, data):
    sources = variants(key, files)
    name, wrong = sources
    size, index, n = (417, 374, 1) if key == "counter" else (892, 449, 3)
    raw = data[name + ".wasm"]
    require(
        len(raw) == size
        and raw[index] == 1
        and raw[:index] + b"\x02" + raw[index + 1 :] == data[wrong + ".wasm"],
        "actor images",
    )
    witness = (
        files[f"Actor{name.title()}/Witness.lean"]
        .split(b"def image : Bytes := ", 1)[1]
        .split(b"\n\ndef installed", 1)[0]
    )
    require(json.loads(witness) == list(raw), "Wasm witness")
    fingerprints = []
    for k, src in sources.items():
        obj = json.loads(data[k + ".json"])
        cap = obj["capability"]
        owner = obj["ownership"]
        framed = b"\0" + k.encode() + b".sigil\0" + src
        require(
            obj["schema_version"] == obj["formal"]["model_version"] == 9
            and cap["solver_verified"] is True
            and cap["verified_functions"]
            == owner["verified_functions"]
            == obj["formal"]["checked_functions"]
            == n
            and (n == 1 or owner["move_sites"] == owner["linear_values_checked"] == 2)
            and obj["source_fingerprint"]
            == {"algorithm": "sha2-256", "bytes": len(framed), "hash": sha(framed)}
            and obj["wasm_outer_fingerprint"] is None
            and obj["primary_module"] == "sigil"
            and obj["source_name"] == k + ".sigil"
            and obj["effects_required"] == []
            and obj["wasm_inner_fingerprint"]
            == {"algorithm": "sha2-256", "bytes": size, "hash": sha(data[k + ".wasm"])},
            "security subject",
        )
        fingerprints.append(obj["formal"]["csir_fingerprint"])
    require(fingerprints[0] != fingerprints[1], "unchanged CSIR")


def gates(work, key, suite, files):
    sources = variants(key, files)
    name, _wrong = sources
    transfer = key != "counter"
    src = sources[name]
    if transfer:
        for label, arg in (("part", b"part"), ("fuel", b"fuel.split(5)")):
            invalid = src.replace(
                b"return second;",
                b"let other = spawn::<Worker>(" + arg + b"); return second;",
            )
            require(invalid != src, "missing ownership edit")
            path = label + ".sigil"
            (work / path).write_bytes(invalid)
            out = json.loads(command([CLI, "check", path, "--json"], work, 1))
            require(
                out["status"] == "error"
                and [d["code"] for d in out["diagnostics"]] == ["O001"],
                "ownership gate",
            )

    # Local rename, identical image, distinct source identity.
    sources["alias"] = src.replace(b"left", b"remaining")
    alias_pin = (
        "10dd7f907da322348239c4210c5430c044a88c4d9c77ce08e6ad2c0d55472ff6"
        if transfer
        else "fbabb9dd163cc79a93e4a7c63a2b8bb3d22ebd3f002fdcd69046cc6de2b620f1"
    )
    outputs = {}
    for k, raw in sources.items():
        if k != name:
            (work / (k + ".sigil")).write_bytes(raw)
        obj = json.loads(
            command(
                [
                    CLI,
                    "check",
                    k + ".sigil",
                    "--cert",
                    k + ".json",
                    "--emit-wasm",
                    k + ".wasm",
                    "--json",
                ],
                work,
            )
        )
        for ext in (".json", ".wasm"):
            path = k + ext
            outputs[path] = bounded(work / path, 16384)
            if k != "alias":
                require(
                    sha(outputs[path]) == suite["expected"][path],
                    "compiler drift " + path,
                )
        require(
            obj["command"] == "check"
            and obj["status"] == "ok"
            and obj["schema_version"] == 2
            and obj["data"]["solver_verified"] is True
            and encode(obj["data"]["certificate"])
            == encode(json.loads(outputs[k + ".json"])),
            "solver or certificate",
        )
    require(
        sha(outputs["alias.json"]) == alias_pin
        and outputs["alias.wasm"] == outputs[name + ".wasm"],
        "rename control",
    )
    validate_subject(key, files, outputs)
    # The plain v9 certificate identifies the actor. It must still fail
    # when a caller requests an authenticated release. No signing material
    # is needed for this negative control.
    unsigned = json.loads(
        command(
            [
                CLI,
                "run",
                name + ".sigil",
                "--cert",
                name + ".json",
                "--require-cert-provenance",
                "actor-test=" + "ab" * 32,
                "--json",
            ],
            work,
            1,
        )
    )
    require(
        unsigned["schema_version"] == 2
        and unsigned["command"] == "run"
        and unsigned["status"] == "error"
        and [d["code"] for d in unsigned["diagnostics"]] == ["R820"],
        "unsigned actor certificate",
    )
    runtime = {
        "actors_count": 2 if transfer else 1,
        "audit_events": 11 if transfer else 2,
        "capabilities": 2 if transfer else 1,
        "delivered_messages": 2 if transfer else 0,
        "entry_actor": "1",
        "module_name": "sigil",
        "pending_messages": 0,
        "queued_messages": int(transfer),
    }
    for a in sources:
        for b in sources:
            result = json.loads(
                command(
                    [CLI, "run", a + ".sigil", "--cert", b + ".json", "--json"],
                    work,
                    int(a != b),
                )
            )
            require(
                result["schema_version"] == 2 and result["command"] == "run",
                "run record",
            )
            if a == b:
                require(
                    result["status"] == "ok"
                    and result["data"]["source_name"] == a + ".sigil"
                    and encode(result["data"]["runtime"]) == encode(runtime),
                    "actor bootstrap",
                )
            else:
                code = "R813" if {a, b} == {"alias", name} else "R819"
                require(
                    result["status"] == "error"
                    and [d["code"] for d in result["diagnostics"]] == [code],
                    "stale certificate",
                )
    require(
        all(bounded(work / (k + ".sigil")) == v for k, v in sources.items())
        and all(bounded(work / k) == v for k, v in outputs.items()),
        "changed gate inputs",
    )
    return {k: v for k, v in outputs.items() if not k.startswith("alias.")}


def validate(key, suite, files, data):
    require(data.keys() == suite["expected"].keys(), "output set")
    for name, pin in suite["expected"].items():
        require(sha(data[name]) == pin, "unexpected " + name)
    require(
        data["Bad.lean"] == negative(key, files["Audit.lean"])
        and files["plans.tsv"] == plans(key),
        "controls changed",
    )
    validate_subject(key, files, data)
    compare(key, suite, data["machine.jsonl"], data["host.jsonl"])
    graph(key, suite, data)


def build(work, key, suite, files, rustc):
    for name, raw in files.items():
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(raw)
    data = gates(work, key, suite, files)
    require(
        not command([*rustc, work / "probe.rs", "-o", work / "probe"]), "probe build"
    )
    data["host.jsonl"] = command([work / "probe"], work)

    lean = ["lean", "-s65536", "-DwarningAsError=true"]
    for name in files:
        if name.endswith(".lean") and name.split("/")[-1] not in (
            "Run.lean",
            "Audit.lean",
        ):
            require(
                not command(
                    [*lean, "-o", Path(name).with_suffix(".olean"), name], work
                ),
                "module output " + name,
            )
    data["machine.jsonl"] = command([*lean, "--run", "Run.lean"], work)
    data["Bad.lean"] = negative(key, files["Audit.lean"])
    (work / "Bad.lean").write_bytes(data["Bad.lean"])
    data["bad.log"] = command([*lean, "Bad.lean"], work, 1)
    data["audit.log"] = command([*lean, "Audit.lean"], work)
    for name in suite["expected"]:
        if name.startswith(key + "-"):
            data[name] = bounded(work / name)
    checked = {
        **files,
        **data,
        **{k + ".sigil": v for k, v in variants(key, files).items()},
    }
    for name, raw in checked.items():
        if name in files or name.endswith((".lean", ".wasm", ".sigil", ".json")):
            require(bounded(work / name) == raw, "changed build input " + name)
    validate(key, suite, files, data)
    return data


def manifest(suite, bound, data):
    return supervise.certificate(
        {**suite["proof"], "binding": bound, "outputs": hashes(data)}
    )


def check_manifest(key, suite, files, bound, data, raw, pin):
    require(sha(raw) == pin, "incorrect manifest pin")
    require(raw == manifest(suite, bound, data), "manifest differs")
    validate(key, suite, files, data)


def refusals(key, suite, files, bound, data, raw):
    """Mutate one field at a time, including outputs with freshly recomputed outer pins."""
    count = 0

    def reject(reason, fn, *args):
        nonlocal count
        try:
            fn(*args)
        except ValueError as error:
            require(str(error) == reason, "wrong rejection")
            count += 1
            return
        raise ValueError("negative control accepted")

    for name in data:
        reject(
            "output set",
            validate,
            key,
            suite,
            files,
            {n: v for n, v in data.items() if n != name},
        )
        changed = {**data, name: data[name] + b"\n"}
        altered = manifest(suite, bound, changed)
        reject(
            "unexpected " + name,
            check_manifest,
            key,
            suite,
            files,
            bound,
            changed,
            altered,
            sha(altered),
        )
    reject("output set", validate, key, suite, files, {**data, "extra": b""})
    reject(
        "incorrect manifest pin",
        check_manifest,
        key,
        suite,
        files,
        bound,
        data,
        raw,
        "1" * 64,
    )
    for name, new in (
        ("status", "approved"),
        ("authorizes_execution", True),
        ("pending", []),
        ("policy_review", "approved"),
        ("assumptions", []),
        ("subject", {}),
        ("binding", {}),
        ("proof", {}),
        ("observations", {}),
        ("version", "tool"),
    ):
        edited = supervise.certificate({**json.loads(raw), name: new})
        reject(
            "manifest differs",
            check_manifest,
            key,
            suite,
            files,
            bound,
            data,
            edited,
            sha(edited),
        )
    for name in variants(key, files):
        reject(
            "actor images", validate_subject, key, files, {**data, name + ".wasm": b""}
        )
    for name in ("plans.tsv", "Audit.lean"):
        reject("controls changed", validate, key, suite, {**files, name: b""}, data)
    machine = data["machine.jsonl"]
    host = data["host.jsonl"]
    old, new = (
        (b"136", b"135") if key == "counter" else (b"[0, 0, 1, 10,", b"[0, 4, 1, 10,")
    )
    reject("row count", compare, key, suite, b"", host)
    reject("machine result", compare, key, suite, machine.replace(old, new, 1), host)
    reject("host result", compare, key, suite, machine, host.replace(old, new, 1))
    require(count == 43, "refusal count")


def read(folder, suite, complete):
    supervise.directory(folder)
    expected = suite["expected"]
    require(
        {p.name for p in folder.iterdir()}
        == expected.keys() | ({"manifest.json"} if complete else set()),
        "unexpected evidence paths",
    )
    return {name: bounded(folder / name) for name in expected}


def worker(folder, key, fd):
    os.set_inheritable(fd, False)
    service.constrain()
    meta, sources = reviewed()
    suite = meta["suites"][key]
    files = snapshot(meta, sources, key)
    rustc = compiler()
    bound = {**binding(meta), "inputs": hashes(files)}
    with tempfile.TemporaryDirectory(dir=folder) as work:
        data = build(Path(work), key, suite, files, rustc)
    require(
        reviewed() == (meta, sources)
        and bound == {**binding(meta), "inputs": hashes(files)},
        "changed build inputs",
    )
    for name, raw in data.items():
        with (folder / name).open("xb") as out:
            require(out.write(raw) == len(raw), "short evidence write")
    response = encode(sha(manifest(suite, bound, data)))
    require(os.write(fd, response) == len(response), "short worker response")


def replay(folder, key, meta, sources, base, expected):
    with supervisor.deadline(service.LIMITS["wall_seconds"]) as watch:
        suite = meta["suites"][key]
        files = snapshot(meta, sources, key)
        bound = {**base, "inputs": hashes(files)}
        complete = expected is not None
        if not complete:
            folder.mkdir(mode=0o700)
            command = [
                sys.executable,
                "-ISB",
                str(Path(__file__).resolve()),
                str(folder),
                "--worker",
                key,
            ]
            expected = supervisor.supervise(command, watch, folder)
        data = read(folder, suite, complete)
        raw = (
            bounded(folder / "manifest.json")
            if complete
            else manifest(suite, bound, data)
        )
        check_manifest(key, suite, files, bound, data, raw, expected)
        refusals(key, suite, files, bound, data, raw)
        require(
            reviewed() == (meta, sources) and binding(meta) == base, "changed sources"
        )
        require(read(folder, suite, complete) == data, "changed results")
        if complete:
            require(bounded(folder / "manifest.json") == raw, "manifest differs")
            watch()
        else:
            supervise.publish(folder, raw, watch)
    print(
        key,
        suite["proof"]["observations"]["rows"],
        "rows, 43 refusals",
        expected,
        flush=True,
    )
    print(data["audit.log"].decode(), end="", flush=True)
    return expected


def main(folder, pin):
    meta, sources = reviewed()
    expected = {}
    if pin is None:
        folder.mkdir(mode=0o700)
        compiler()
    else:
        supervise.directory(folder)
        raw = bounded(folder / "manifest.json", 4096)
        require(sha(raw) == pin.hex(), "incorrect actor aggregate pin")
        expected = json.loads(raw)["suites"]
        require(
            set(expected) == set(SUITES)
            and all(approval.field(value) for value in expected.values()),
            "suite inventory",
        )
    base = binding(meta)
    outputs = {
        k: replay(folder / k, k, meta, sources, base, expected.get(k)) for k in SUITES
    }
    result = supervise.certificate(
        {
            "version": "actor-replay-v1",
            "status": "research-only",
            "authorizes_execution": False,
            "suites": outputs,
        }
    )

    def check():
        require(
            reviewed() == (meta, sources) and binding(meta) == base,
            "changed actor inputs",
        )
        for key in SUITES:
            suite = meta["suites"][key]
            require(
                hashes(read(folder / key, suite, True)) == suite["expected"]
                and sha(bounded(folder / key / "manifest.json")) == outputs[key],
                "changed actor outputs",
            )

    if pin is None:
        supervise.publish(folder, result, check)
    else:
        check()
        require(result == raw, "aggregate manifest differs")
    require(
        bounded(folder / "manifest.json") == result
        and {p.name for p in folder.iterdir()} == set(SUITES) | {"manifest.json"},
        "unexpected actor evidence",
    )
    print("Inspected" if pin else "Rebuilt", sha(result))
    print("Research only. No execution or release authority.")


if __name__ == "__main__":
    require(Path.cwd() == ROOT, "run from project root")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inspect-sha256", type=approval.field)
    mode.add_argument("--worker", nargs=2, help=argparse.SUPPRESS)
    args = parser.parse_args()
    path = args.directory.absolute()
    if args.worker is None:
        main(path, args.inspect_sha256)
    else:
        worker(path, args.worker[0], int(args.worker[1]))
