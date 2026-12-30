"""Offline KvIdentity witness generation and cross-checks."""

import hashlib
import itertools
import json

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "a4f922cdf08d7c5da92c89ff2e127ba00003b8c3310723a66e226bb36b6f52d0",
    "Evidence.lean": "a8fa022a41f2203c121c599c2f7dd98d56894ea384dca1adf4b616eae150bb67",
    "digests.bin": "81ee095def9a6bc3fcaab865c0212ed463f610220431c0e3ae18fb855f89cddd",
    "kv-id-closures.jsonl": "c920fc3aa91702bdaf116e63e3bf2b75324c8c34548c543a6e0df4b6330b305e",
    "kv-id-dependencies.jsonl": "e9313d237ce87df20720242b7ccaf656fd82e78b71712299678238005036bff8",
    "kv-id-statements.jsonl": "39e07f26674f926bb7b7ae5a7de7917a85c7f22046142118b06f8e013d0a9376",
    "live.jsonl": "e21208d6cb59f43eb57ae08dcfdbab0d0a9feb49e96e1690440a7d97d03329df",
    "paths.jsonl": "aed68be9fc5b066652cf3e71e08c0f570fcf343af09a7c99ce9be5d97efb7cde",
    "uses.bin": "cb45a5060785b0f5b16f7c362892ffb6865523a5750d7a80400b4ff2d6654d40",
}

LOGS = {
    "audit.log": b"Audited 1178 theorems and 15902 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_kv [planted, propext, Quot.sound]\n",
    "controls.log": b"768 comparisons, 768 profile refusals, 60 schedules, 542 prefixes, 1738 mutations, 60 extensions, 33 grant and directory checks, 69 package changes and 96 policy checks matched\n",
}


def literal(data):
    raw = data["digests.bin"]
    digests = [list(raw[i : i + 32]) for i in range(0, len(raw), 32)]
    require(
        len(digests) == 4
        and all(len(d) == 32 for d in digests)
        and digests[0] == digests[3],
        "fixture mismatch",
    )
    return (
        """import KvIdentity.Controls

namespace KvIdentity.Witness

def subject : Package := ⟨WriteShim.Witness.subject,"""
        + encode(list(data["uses.bin"])).decode()
        + """⟩

def fixture : Nat → Digest
"""
        + "".join(
            "  | " + str(n) + " => ⟨" + encode(ds).decode() + ",rfl⟩\n"
            for n, ds in enumerate(digests)
        )
        + """  | _ => ⟨List.replicate 32 0,by simp⟩

theorem same : subject = canonical := rfl
theorem accepted : bound subject = true := exact_package.mpr same
theorem guests : KeyValue.Meets (trio subject) := KeyValue.sound (checked accepted)

end KvIdentity.Witness
"""
    ).encode()


def native(work):
    # Select disambiguated Cargo artifacts even when multiple features are cached.
    data = {}
    live = bytearray()
    # The subscriber is also used to check silence in uninstrumented runs.
    # Pair each runtime with the trace library from its matching solver build.
    subscribers = {}
    for features in (["solver", "trace"], ["solver"], ["trace"], []):
        name = "-".join(features) or "ordinary"
        args = [
            "cargo",
            "build",
            "--offline",
            "--locked",
            "--release",
            "--quiet",
            "--lib",
            "-p",
            "sigil-runtime",
            "--message-format=json",
        ]
        if features:
            args += ["--features", ",".join(features)]
        table = list(map(json.loads, command(args).splitlines()))
        runtime = library(table, "sigil_runtime", set([*features, "default"]))
        abi = library(table, "sigil_abi")
        sha2 = library(table, "sha2")
        solver = "solver" in features
        if "trace" in features:
            subscribers[solver] = library(table, "tracing")
        tracing = subscribers[solver]
        folder = work / name
        folder.mkdir(mode=0o700)
        binary = work / ("probe-" + name)
        build = [
            "rustc",
            "--edition=2024",
            "-O",
            "-Dwarnings",
            "-L",
            f"dependency={CLI.parent / 'deps'}",
            "--extern",
            f"sigil_runtime={runtime}",
            "--extern",
            f"sigil_abi={abi}",
            "--extern",
            f"sha2={sha2}",
            "--extern",
            f"tracing={tracing}",
        ]
        if solver:
            build += ["--cfg", "compatible"]
        require(
            not command([*build, work / "probe.rs", "-o", binary]),
            "unexpected probe build output",
        )
        observed = command([binary], folder)
        require(len(observed.splitlines()) == 384, "wrong case count")
        live.extend(observed)
        raw = bounded(folder / "digests.bin")
        require(
            data.setdefault("digests.bin", raw) == raw, "inconsistent fixture inputs"
        )
        if "solver" in features:
            raw = bounded(folder / "uses.bin")
            require(
                data.setdefault("uses.bin", raw) == raw, "inconsistent declarations"
            )
    data["live.jsonl"] = bytes(live)
    return data


def exercise(work):
    data = native(work)
    data["Evidence.lean"] = literal(data)
    return data


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_kv : KvIdentity.bound KvIdentity.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `KvIdentity.Witness.accepted then `false_kv else n
  let statements""",
        )
        .replace(b'"kv-id-', b'"negative-')
    )


RUN = b"import Evidence\n#eval KvIdentity.Controls.controls KvIdentity.Witness.subject KvIdentity.Witness.fixture\n"


def roots(g, reading):
    a = ("db", 0)
    b = ("db", 1)
    return [
        [],
        [a] if reading else [],
        [] if reading else [a],
        [a, b],
        [b if reading else a],
        [a if reading else b],
        [b, a],
        [("xy", 0), a, ("é", 1)],
    ][g]


def before(state):
    return [
        [10 + j, [j, 255, 17]] if bool(state & (1 << (j % 2))) == (j < 2) else None
        for j in range(4)
    ]


NAMES = ["kv_put", "kv_get", "kv_delete"]


def fixtures(*, fresh_temporary):
    for mode, n, g, mask, m in itertools.product(
        range(4), range(4), range(8), range(4), range(3)
    ):
        label = ["db", "db", "é", "xy"][n]
        data = [[], [255, 0, 13], [0], [4, 5]][n]
        fs = before(mask)
        assigned = next((j for name, j in roots(g, m == 1) if name == label), None)
        value = []
        code = -403
        if mode >= 2:
            # Front-door profile refusal, not a guest result.
            code = 1
        elif assigned is not None:
            idx = assigned * 2
            if m == 0:
                code = 0
                if fresh_temporary:
                    # Current kv_publish allocates a fresh identity. No existing
                    # .kv.tmp file may be reused, truncated or removed.
                    fs[idx] = [20, data]
                else:
                    # The historical controls use a fixed temporary name.
                    tmp = fs[idx + 1]
                    fs[idx], fs[idx + 1] = [tmp[0] if tmp else 20, data], None
            elif fs[idx] is None:
                code = -404
            elif m == 2:
                code = 0
                fs[idx] = None
            else:
                value = fs[idx][1]
                code = (1028 << 32) + len(value)
        events = []
        if mode == 0:
            events.append("entry")
            if code != -404:
                count = len(data) if m == 0 and code == 0 else len(value)
                events.append(
                    [
                        "sigil_runtime::ffi",
                        "TRACE",
                        "ffi_shim_exit",
                        NAMES[m],
                        code,
                        count,
                    ]
                )
        yield [n, g, mask, m, code, value, fs, events]


def history(mask, case):
    fs = before(mask)
    next_id = 20
    method = 0 if case < 8 else 1 if case < 13 else 2
    bump = mem = 1031 if method == 0 else 1028
    out = []

    def record(sites=0, reply=None):
        nonlocal mutations
        out.append(
            [
                reply,
                [None if x is None else [x[0], x[1].copy()] for x in fs],
                next_id,
                bump,
                mem,
            ]
        )
        mutations += 4 * sites

    mutations = 0
    record()
    record()
    record()
    if method == 0:
        code = -500
        record(1)
        if case != 1:
            if fs[1] is None:
                fs[1] = [next_id, []]
                next_id += 1
            fs[1][1] = []
            record(1)
            for chunk in {2: [0, 1, 2], 3: [0], 4: [1, 0], 5: [2, 0]}.get(case, [3]):
                record(1)
                offset = len(fs[1][1])
                fs[1][1] += [255, 0, 13][offset : offset + chunk]
                record(1)
            record(1)
            record(1)
            if len(fs[1][1]) == 3:
                record(2)
                if case in (6, 7):
                    record(1)
                    if case == 6:
                        fs[1] = None
                        record(1)
                else:
                    fs[0], fs[1] = fs[1], None
                    code = 0
                    record(2)
    elif method == 1:
        code = -404
        record(1)
        record(1)
        if fs[0] is not None and case != 9:
            code = -500
            if case != 12:
                mem += 65536
                record()
                if case != 11:
                    bump += 3
                    record()
                    if case == 8:
                        code = (1028 << 32) + 3
                        record()
    else:
        record(1)
        code = -500 if case == 14 else -404
        if case == 13 and fs[0] is not None:
            fs[0] = None
            record(1)
            code = 0
    record(reply=code)
    return [mask, NAMES[method], out, mutations + len(out) - 1]


def histories():
    # Independent state transitions. Each event updates the relevant
    # endpoint before sampling the prefix. The reply ends the call.
    for mask, case in itertools.product(range(4), range(15)):
        yield history(mask, case)
    flags = []
    for method in range(3):
        flags += [
            True,
            True,
            False,
            False,
            False,
            method != 0,
            False,
            False,
            method != 1,
            method == 1,
            True,
        ]
    yield [flags, 66, 96]


def checked_calls(live):
    historical = list(fixtures(fresh_temporary=False))
    current = list(fixtures(fresh_temporary=True))
    require(
        sha(b"".join(encode(r) + b"\n" for r in historical))
        == "babacce8203eb2eb8d51f74bb3193184d249f11f63aff8c3edb47f87216d40d1",
        "historical KV fixture drift",
    )
    require(
        len(live.splitlines()) == len(current) == len(historical) == 1536
        and sum(a != b for a, b in zip(current, historical, strict=True)) == 56
        and live == b"".join(encode(r) + b"\n" for r in current),
        "fresh KV publication mismatch",
    )
    return historical


def compare(paths, live, raw):
    require(
        raw
        == b"".join(
            hashlib.sha256(k).digest()
            for k in (bytes(2), bytes([47, 255]), bytes([17, 200]), bytes(2))
        ),
        "wrong fixture bytes",
    )
    calls = checked_calls(live)
    require(len(paths.splitlines()) == 829, "probe count")
    require(
        paths == b"".join(encode(r) + b"\n" for r in calls[:768] + list(histories())),
        "model mismatch",
    )


def validate(inputs, data):
    require(data.keys() == PINS.keys() | LOGS.keys(), "outputs")
    for k, pin in PINS.items():
        require(sha(data[k]) == pin, "unexpected " + k)
    for k, log in LOGS.items():
        require(data[k] == log, "unexpected " + k)
    require(
        negative(inputs["Audit.lean"]) == data["Bad.lean"]
        and literal(data) == data["Evidence.lean"],
        "witness drift",
    )
    compare(data["paths.jsonl"], data["live.jsonl"], data["digests.bin"])


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "KvIdentity." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.guests",
        "KvIdentity.Witness.accepted KvIdentity.checked KvIdentity.exact_package WriteShim.exact_package WriteShim.Witness.subject KvIdentity.Witness.same KeyValue.sound",
    )
    connected(
        "point",
        "KvIdentity.authorized KvIdentity.at_ordinal KvIdentity.fixed KvIdentity.permission ReadProvider.protected_prefix WriteIdentity.named KvIdentity.serves",
    )
    connected(
        "safety",
        "KvIdentity.lifetimes KvIdentity.isolation KvIdentity.physical KvIdentity.declared KvIdentity.confined KvIdentity.failed KeyValue.exact_result KeyValue.every_cut",
    )
    connected(
        "published",
        "KvIdentity.selected_run KvIdentity.on_success KvIdentity.transferred KvIdentity.commits KeyValue.delivered_all",
    )
    connected(
        "partial_write",
        "KvIdentity.uncommitted KeyValue.failed_transfer KeyValue.quiet_error",
    )
    connected("cleanup", "KvIdentity.rename_failure KeyValue.failed_rename")
    connected(
        "read_back", "KeyValue.complete_read KvIdentity.get_frame KeyValue.placement"
    )
    connected("removal", "KvIdentity.erased KvIdentity.selected_run")
    connected("denied", "KeyValue.denied KvIdentity.acceptance KvIdentity.from_effects")
    connected(
        "chain",
        "KvIdentity.safety KvIdentity.series_checks KvIdentity.complete KvIdentity.isolation",
    )
    connected(
        "required",
        "KvIdentity.paired KeyValue.holds KeyValue.roundtrip KvIdentity.threaded",
    )
    connected("settled", "KvIdentity.acceptance KvIdentity.recover")
    connected(
        "put_hidden", "WriteShim.same_status WriteShim.reassemble KeyValue.trace_exit"
    )
    connected("get_hidden", "KvIdentity.output_code KeyValue.trace_exit")
    connected("delete_hidden", "KeyValue.trace_exit")
    connected("compared", "KvIdentity.settled KvIdentity.complete")
