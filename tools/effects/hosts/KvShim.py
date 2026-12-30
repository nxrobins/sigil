"""Offline KvShim witness generation and cross-checks."""

import itertools
import json

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts import KvIdentity
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "ff09b7b3c22a9ccbba363e6279aacadb4eff7ccc8033a82850b22e39c58bdb4d",
    "Evidence.lean": "351958eb658134d58a3369c3fbe17bec4d8d682cda467bf10e9cafacabc8d013",
    "budgets.jsonl": "12ae4988a8c3d7113c30e382e8f04f2d7cb8e137c4f281c3aa31fae9ec4f3266",
    "digests.bin": "81ee095def9a6bc3fcaab865c0212ed463f610220431c0e3ae18fb855f89cddd",
    "kv-shim-closures.jsonl": "98ea67711e181b0b265dfa2bb242cf80a7118769e8ea33ba9b8a28bc87b79330",
    "kv-shim-dependencies.jsonl": "c4c7c40faae1e1f8cbe19c517b189bd034591e0f6e67ac4c5dce8cfa2d1289d4",
    "kv-shim-statements.jsonl": "7f947f1c99138348e84aefa5501c59bc8eb4158da49c8f8219ec3a4023f4144c",
    "live.jsonl": "e21208d6cb59f43eb57ae08dcfdbab0d0a9feb49e96e1690440a7d97d03329df",
    "paths.jsonl": "62fd98f94477660593b187207cbc442749fecbccb48addd30a5973d9c717faf5",
    "program.json": "e548245ca209369d55ffe0f58fad4f146b688326812dc1690d68e72c5b1f2291",
    "uses.bin": "cb45a5060785b0f5b16f7c362892ffb6865523a5750d7a80400b4ff2d6654d40",
}

LOGS = {
    "audit.log": b"Audited 1229 theorems and 16452 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_kv_shim [planted, propext, Quot.sound]\n",
    "controls.log": b"768 guest observations, 768 profile refusals, 280 budget cases, 23 paths, 857 block visits, 76 scenarios, 3739 prefixes, 326 graph changes, one parent and four resource changes matched\n",
}


def render(graph):
    def row(op, edge, *args):
        if edge in ("branch", "onError"):
            args = ["." + args[0], *args[1:]]
        return f"(.{op},." + " ".join([edge, *map(str, args)]) + ")"

    return (
        "[\n  "
        + ",\n  ".join(
            "["
            + ",\n   ".join(
                ",".join(row(*x) for x in fn[j : j + 4]) for j in range(0, len(fn), 4)
            )
            + "]"
            for fn in graph
        )
        + "]"
    )


def literal(data):
    graph = json.loads(data["program.json"])["graph"]
    return (
        """import KvShim.Controls

namespace KvShim.Witness

def subject : Package := ⟨KvIdentity.Witness.subject,
  """
        + render(graph)
        + """⟩

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same

theorem guest (i : KvIdentity.Session) (valid : prepared i = true) (h) :
    execute subject.program i h bound = some (expected i h) ∧
    i.guestRun subject.parent = some i.result ∧
    inspect subject i (path i) i.tickets = some (KvIdentity.snapshot i i.result.journal) :=
  progress accepted valid h

end KvShim.Witness
"""
    ).encode()


RUN = b"import Evidence\n#eval KvShim.Controls.controls KvShim.Witness.subject\n"


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_kv_shim : KvShim.linked KvShim.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `KvShim.Witness.accepted then `false_kv_shim else n
  let statements""",
        )
        .replace(b'"kv-shim-', b'"negative-')
    )


def native(work):
    cases = work / "guests"
    cases.mkdir(mode=0o700)
    for target, source in [("kv.bin", "kv.bin"), ("probe.rs", "KvIdentity/probe.rs")]:
        (cases / target).write_bytes(bounded(work / source))
    data = KvIdentity.native(cases)
    rows = []
    for features in (["solver", "trace"], ["solver"], ["trace"], []):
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
        sha2 = library(table, "sha2")
        name = "-".join(features) or "ordinary"
        folder = work / name
        folder.mkdir(mode=0o700)
        binary = work / ("budget-" + name)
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
            f"sha2={sha2}",
            work / "probe.rs",
            "-o",
            binary,
        ]
        require(not command(build), "unexpected compilation output")
        observed = command([binary], folder)
        require(len(observed.splitlines()) == 70, "budget count")
        rows.append(observed)
    data["budgets.jsonl"] = b"".join(rows)
    return data


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "kv shim projection")
    data = {"program.json": program, **native(work)}
    data["Evidence.lean"] = literal(data)
    return data


def route_history(g, r):
    # Decode the feasible branches independently. Method order follows
    # the rustc discriminants, not KeyValue.Kind's constructor order.
    if r < 9:
        method = r % 3
    elif r in (9, 13, 14, 15):
        method = 1
    elif 10 <= r <= 12:
        method = r - 10
    elif 16 <= r <= 19:
        method = 0
    else:
        method = 2
    flags = {
        "exports": r < 3,
        "badNs": 3 <= r < 6,
        "badKey": 6 <= r < 9,
        "isPut": method == 1,
        "badValue": r == 9,
        "denied": 10 <= r <= 12,
        "someValue": method == 1,
        "writeErr": r == 13,
        "renameErr": r == 14,
        "isDelete": method == 2,
        "del": method == 2,
        "readErr": r == 16,
        "tooLong": r == 17,
        "outputErr": r == 18,
        "deleteErr": r in (20, 21),
        "missing": r == 21,
        "named": True,
        "pathLive": method == 1,
        "valueLive": r == 11,
    }
    f, pc = method, 0
    stack = []
    visited = []
    while True:
        require(len(visited) < 59 and [f, pc] not in visited, "invalid normal walk")
        visited.append([f, pc])
        _, edge, *args = g[f][pc]
        if edge == "ret":
            if not stack:
                return visited
            f, pc = stack.pop()
        elif edge == "dispatch":
            pc = args[method]
        elif edge == "branch":
            pc = args[2 if flags[args[0]] else 1]
        elif edge == "call" or (edge == "onError" and flags[args[0]]):
            stack.append((f, args[-1]))
            f, pc = args[-2], 0
        else:
            require(edge in ("next", "onError"), "invalid terminator")
            pc = args[-1]


def budgets():
    for size, limit in itertools.product(
        [0, 1, 64508, 64509, 65536, 130044, 130045, 196608, 5242880, 5242881],
        [65536, 65537, 131071, 131072, 196608, 5243908, 5308416],
    ):
        pages = (1028 + size + 65535) // 65536
        code = -413 if size > 5242880 else -500 if pages * 65536 > limit else 0
        yield [size, limit, code]


def schedules():
    for state in range(4):
        for case in range(15):
            present = state & 1
            if case < 8:
                r = [15, 13, 15, 13, 13, 13, 14, 14][case]
                code = 0 if r == 15 else -500
            elif case < 13:
                r = 16 if not present or case == 9 else 19 if case == 8 else 18
                code = {16: -404, 18: -500, 19: (1028 << 32) + 3}[r]
            else:
                r = 20 if case == 14 else 22 if present else 21
                code = {20: -500, 21: -404, 22: 0}[r]
            yield r, code, case
    for method in range(3):
        yield method, -500, -1
        yield 3 + method, -400, -1
        yield (7 if method == 1 else 3 + method), -400, -1
        yield 6 + method, -400, -1
        yield 10 + method, -403, -1
    yield 9, -400, -1


def cuts(path, r, case):
    # Before entry there is no journal. Result construction and a
    # signal can precede the actual return through the linker closure.
    normal = {
        (3, 5): 1,
        (5, 20): 1,
        (5, 22): 1,
        (5, 60): 2,
        (5, 53): 2 if r == 22 else 1,
        (5, 36): 2 if r == 15 else 1,
        (5, 41): 2 if case == 6 else 1,
        (10, 0): {8: 3, 10: 2, 11: 1}.get(case, 0),
    }
    if 0 <= case < 8:
        normal[5, 32] = [6, 1, 10, 6, 8, 8, 6, 6][case]
    entries = signals = 0
    result = [[0, 0]]
    for f, pc in path:
        entries += normal.get((f, pc), 0) + int(f < 3 and pc == 1)
        signals += int((f, pc) in [(3, 5), (6, 1), (5, 46), (5, 57), (10, 8)])
        result.append([entries, signals])
    return result


def expected(program):
    g = json.loads(program)["graph"]
    paths = [route_history(g, r) for r in range(23)]
    require(
        max(map(len, paths)) == 59
        and sum(map(len, paths)) == 857
        and {tuple(pc) for path in paths for pc in path}
        == {
            (i, n)
            for i, fn in enumerate(g)
            for n, x in enumerate(fn)
            if x[1] != "impossible"
        },
        "route coverage",
    )
    for r, p in enumerate(paths):
        yield [r, p]
    for r, code, case in schedules():
        yield [r, code, cuts(paths[r], r, case)]
    yield [326, 1, 4]


def lines(rows):
    return b"".join(encode(x) + b"\n" for x in rows)


def compare(paths, live, cost, program):
    calls = KvIdentity.checked_calls(live)
    samples = list(budgets())
    rejected = [[s, limit, 1] for s, limit, _ in samples]
    require(len(paths.splitlines()) == 938, "probe count")
    require(cost == lines(samples * 2 + rejected * 2), "budget mismatch")
    require(
        paths == lines(calls[:768] + samples + list(expected(program))),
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
    compare(
        data["paths.jsonl"],
        data["live.jsonl"],
        data["budgets.jsonl"],
        data["program.json"],
    )


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "KvShim." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.guest",
        "KvShim.Witness.accepted KvShim.Witness.subject KvShim.progress KvIdentity.complete KvIdentity.Witness.subject",
    )
    connected(
        "refines",
        "KvShim.performed KvShim.parsed KvShim.read_eq KvShim.stage_eq KvShim.remove_eq KvIdentity.selected WriteShim.bytes_eq WriteShim.reassemble KvShim.room",
    )
    connected(
        "relation",
        "KvShim.refines KvShim.executes KvShim.walk KvShim.drive KvShim.step KvShim.budget KvShim.reveals KvShim.evaluate KvShim.sequence",
    )
    connected(
        "safety",
        "KvShim.completed KvShim.relation KvIdentity.safety KvShim.growing KvShim.permitted KvShim.prior KvShim.final_only KvShim.settled",
    )
    connected(
        "grant_first",
        "KvIdentity.point KvIdentity.authorized KvShim.inherits KvIdentity.fixed KvIdentity.permission",
    )
    connected("refusal", "KvIdentity.denied KvShim.acceptance KeyValue.denied")
    connected("inside", "KvShim.strict_cut KvShim.before_reply KvShim.final_reply")
    connected(
        "required",
        "KvIdentity.required KvIdentity.chain KvShim.series_checked KvShim.progress KeyValue.holds",
    )
    connected(
        "compared",
        "KvShim.settled KvShim.acceptance KvIdentity.permits KvShim.signalsAt",
    )
    connected("delivery", "KeyValue.receive_after KeyValue.output_ok KvShim.room")
    connected("same_signal", "KvShim.trace_eq KvShim.output_signal")
    connected("named_method", "KvShim.executes KvShim.meaning")
