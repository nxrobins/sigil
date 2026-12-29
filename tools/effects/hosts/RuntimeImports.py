"""Offline RuntimeImports witness generation and cross-checks."""

import itertools
import json
import re

import supervisor
from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "fed461484ea22eb6aff93af0409b5d9388c7a95f9db759373bff2f6510f0f9d3",
    "Evidence.lean": "08a89dd1ae231d00d8e89276135ccc5b7fc614e0a403a3c4dde083184eb43886",
    "fixed.jsonl": "a0da7b5785a6092d9667e4bf87481bddba95c5a9876a9de7cc6fbd07a84814e8",
    "internal-closures.jsonl": "746d259dc1c9771ccbca85415037f432977ebf15f5d77f7224ab47da2b33ae25",
    "internal-first-dependencies.jsonl": "36c73bd42af5c2cfdc0e7ce29d24ace551396180b7102cd6cba578a57b0107b4",
    "internal-last-dependencies.jsonl": "2b53ae4bbb4f943cc6d791943da0651afa5a8057ef62c5584ce8efe1cceac48e",
    "internal-statements.jsonl": "94c71542425f770c3ff880cfde640833ed6a65064c9ae59c8f7471ab107273dc",
    "live.jsonl": "17e550ff058b83155d474bf3cbbfb87cc59fec40c9f00bc43e50e882a3e7c7ed",
    "paths.jsonl": "a0255deb7851d9e907021169b26db5d44c5d5e2860860b9b215fd7032180bcc0",
    "program.json": "6442a2b4646ea05bde4025133ec56c3dce221a9029d47fb9aef6a50f519eba55",
}

LOGS = {
    "audit.log": b"Audited 1877 theorems and 22280 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_internal [planted, propext, Quot.sound]\n",
    "controls.log": b"1430 direct calls and 612 tool executions per profile, 1118 prefix checks, 14300 record edits, 378 path edits, 263 package edits and 45 domain refusals matched\n",
}


def extract(raw):
    text = raw.decode()
    names = [
        "ensure_guest_capacity",
        "alloc_from_bump",
        "get_guest_memory_and_bump",
        "link_sigil_imports",
    ]

    def grab(pattern):
        (section,) = re.findall(pattern, text, re.M | re.S)
        return section

    return (
        "\n".join(
            [
                grab(r"^const WASM_PAGE_SIZE: usize = [^;]+;"),
                *(grab("^fn " + name + r"\(.*?^\}") for name in names),
            ]
        )
        + "\n"
    ).encode()


def literal(data):
    item = json.loads(data["program.json"])

    def widths(xs):
        return "[" + ",".join(".i" + str(w) for w in xs) + "]"

    sigs = ",\n  ".join(
        '⟨"sigil",' + json.dumps(n) + "," + widths(args) + "," + widths(ret) + "⟩"
        for n, args, ret in item["signatures"]
    )
    graphs = ",\n  ".join(json.dumps(g, separators=(",", ":")) for g in item["graphs"])
    limits = json.dumps(item["limits"], separators=(",", ":"))
    return (
        """import RuntimeImports.Controls

namespace RuntimeImports.Witness

def subject : Package := ⟨SolverHost.Witness.subject,
  ["""
        + sigs
        + """],
  ["""
        + graphs
        + """],
  """
        + limits
        + """⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same

theorem refinement {c r} (ok : verify subject c r = true) :
    select c.solver r.abi = some (.internal c.request.op) ∧
    Listing.follows subject.graphs r.path = true ∧
    r.final.state = after c.limit c.start c.request ∧
    r.final.state.fuel + r.effect.cost = c.start.fuel :=
  ⟨(bound ok).2.1,(bound ok).2.2.1,(bound ok).2.2.2.1,(bound ok).2.2.2.2.2.1⟩

theorem safety {c r cut} (ok : verify subject c r = true) (pre : cut <+: r.path)
    (ne : cut ≠ r.path) :
    Listing.Change.finish ∉ cut.flatMap (Listing.changes (Listing.shape r.effect)) ∧
    (Listing.applyTrace c.start r.effect cut).state.valid c.limit :=
  ⟨(interrupted ok pre ne).1,(interrupted ok pre ne).2.1⟩

theorem arrest {c r op} (ok : verify subject c r = true) (bad : c.request = .blocked op) :
    r.result = .trap ∧ r.final.state = c.start := by
  have endState := (refinement ok).2.2.1
  rw [bad] at endState
  refine ⟨?_,endState⟩
  rw [(checked.mp ok).2.2]
  simp only [expected,bad]
  exact (never ..).2.1

end RuntimeImports.Witness
"""
    ).encode()


RUN = b"import Evidence\n#eval RuntimeImports.Controls.controls RuntimeImports.Witness.subject\n"


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_internal : RuntimeImports.linked RuntimeImports.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `RuntimeImports.Witness.accepted then `false_internal else n
  let statements""",
        )
        .replace(b'"internal-', b'"negative-')
    )


def native(work):
    runs = []
    for feats in ([], ["trace"], ["solver"], ["solver", "trace"]):
        table = list(
            map(
                json.loads,
                command(
                    [
                        "cargo",
                        "build",
                        "--locked",
                        "--offline",
                        "--quiet",
                        "--release",
                        "--lib",
                        "-p",
                        "sigil-runtime",
                        "--features",
                        ",".join(feats),
                        "--message-format=json",
                    ]
                ).splitlines(),
            )
        )
        runtime = library(table, "sigil_runtime", set([*feats, "default"]))
        binary = work / ("probe-" + "-".join(feats))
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
            f"wasmtime={library(table, 'wasmtime')}",
            work / "probe.rs",
            "-o",
            binary,
        ]
        require(not command(build), "probe compile")
        runs.append(command([binary], work))
    require(len(runs) == 4 and len(set(runs)) == 1, "probe drift")
    live, fixed = runs[0].split(b"---\n")
    return live, fixed


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "internal projection")
    live, fixed = native(work)
    data = {"program.json": program, "live.jsonl": live, "fixed.jsonl": fixed}
    data["Evidence.lean"] = literal(data)
    return data


def direct_rows():
    for j, ptr, i, n, fuel, limit in itertools.product(
        range(5),
        [0, 1024, 65535, 65536, 65537, 4294967295],
        range(9),
        [-2147483648, -1, 0, 1, 2, 65535, 65536, 131072, 2147483647],
        [0, 1, 42, 2147483647, 2**64 - 1],
        [65536, 65537, 131071, 131072, 262144],
    ):
        if i == 2:
            if fuel != 42:
                continue
        elif not (ptr == 1024 and j == 4 and limit == 65536 and (i == 0 or n == 0)):
            continue
        end, size, left, flag = ptr, 65536, fuel, 0
        value = -1
        if i == 0 and n >= 0:
            if n <= fuel:
                value, left = 0, fuel - n
            else:
                flag = 1
        if i == 1:
            value = 0
        if i == 2 and n >= 0 and j >= 2:
            stop = ptr + n
            wanted = max(65536, ((stop + 65535) // 65536) * 65536)
            if wanted <= min(limit, 65536 if j == 3 else 262144) and stop < 2**32:
                size = wanted
                if j != 2:
                    end, value = stop, ptr
        yield [j, ptr, i, n, fuel, limit, value, end, size, left, flag]


def fixed_rows():
    for i, n, boot, limit, fuel in itertools.product(
        range(9),
        [-1, 0, 1, 2, 65536],
        range(2),
        [65536, 65537, 131072],
        [0, 1, 2, 3, 4, 65539],
    ):
        if i not in (0, 2) and n:
            continue
        need = 2 + (n if i == 0 else 0)
        if not boot and fuel == 0:
            tag, k = 1, fuel
        elif (
            i >= 3
            or n < 0
            or (i == 2 and n > 64512 and limit < 131072)
            or (i == 0 and boot and n > fuel)
        ):
            tag, k = 2, 0
        elif fuel < need:
            tag, k = 1, fuel
        else:
            tag, k = 0, need
        yield [i, n, boot, limit, fuel, tag, k]


def installed(raw):
    require(len(raw.splitlines()) == 612, "guest count")
    require(raw == b"".join(encode(x) + b"\n" for x in fixed_rows()), "guest mismatch")


def paths(other):
    yield [(0, k) for k in [0, 1, 2, 3, 4, 6, 10, 11, 12, 13]]
    yield [(0, k) for k in [0, 1, 2, 3, 4, 7, 12, 13]]
    yield [(0, k) for k in [0, 1, 2, 3, 4, 6, 8, 9, 12, 13]]
    yield [(1, 0), (1, 1)]
    for k in range(3, 9):
        yield [(k, 0)] + [(13, i) for i in range(7)] + [(k, 1), (k, 2)]
    for outcome in range(10):
        result = []

        def visit(n, *steps, result=result):
            result.extend((n, i) for i in steps)

        visit(2, 0)
        visit(9, 0, 1, 2, 3, 4)
        visit(2, 1, 2, 3)
        if outcome == 0:
            visit(2, 6)
        else:
            visit(2, 5)
            visit(10, 0, 1)
            if outcome != 1 or other:
                visit(10, 3)
            if outcome == 1:
                visit(10, 2, 5)
            else:
                visit(10, 4, 6, 7)
                if outcome != 2 or other:
                    visit(10, 9)
                if outcome == 2:
                    visit(10, 8, 11)
                else:
                    visit(10, 10, 12)
            visit(10, 13, 18)
            visit(2, 7, 8, 9)
            if outcome < 3:
                visit(2, 11)
            else:
                visit(2, 10)
                visit(11, *range(7))
                if outcome == 3:
                    visit(11, 9)
                else:
                    visit(11, 8, 10)
                    visit(12, 0, 1)
                    if outcome in (6, 8):
                        visit(12, 2)
                    else:
                        visit(12, 3, 4, 5)
                        if outcome == 4:
                            visit(12, 6, 7)
                        else:
                            visit(12, 8, 9, 10, 11, 12, 13, 16 if outcome == 5 else 15)
                    visit(12, 17, 18)
                    visit(11, 11, 12)
                    if outcome < 6:
                        visit(11, 14)
                    else:
                        visit(11, 13, 15, 16, 17, 18 if outcome >= 8 else 19)
                visit(11, 20, 21)
                visit(2, 12, 13, 14, 15 if outcome >= 8 else 16)
        visit(2, 17, 18)
        yield result


def model_rows(program):
    yield from direct_rows()
    yield from fixed_rows()
    graphs = json.loads(program)["graphs"]
    lengths = []
    for other in [False, True]:
        for j, seq in enumerate(paths(other)):
            if not other:
                lengths.append(len(seq))
            for index, graph in enumerate(graphs):
                frame = [pc for f, pc in seq if f == index]
                if frame:
                    require(
                        frame[0] == 0
                        and frame[-1] == len(graph)
                        and all(b in graph[a] for a, b in itertools.pairwise(frame)),
                        "frame",
                    )
            stores = {(0, 11): 1, (0, 8): 2, seq[-1]: 5}
            if j in (17, 19):
                stores[(12, 10)] = 3
            if j in (18, 19):
                stores[(11, 13)] = 4
            for k in range(len(seq) + 1):
                yield (
                    [k]
                    + [100 * f + i for f, i in seq[:k]]
                    + [-1]
                    + [stores[x] for x in seq[:k] if x in stores]
                )
    yield [
        14300,
        3 * sum(lengths[i] for i in [0, 3, 18, 4, 5, 6, 7, 8, 9]),
        2 * sum(map(len, graphs)) + 41,
        45,
    ]


def compare(paths_output, live, program):
    require(len(paths_output.splitlines()) == 3161, "probe count")
    require(len(live.splitlines()) == 1430, "runtime count")
    require(
        live == b"".join(encode(x) + b"\n" for x in direct_rows()), "runtime mismatch"
    )
    require(
        paths_output == b"".join(encode(x) + b"\n" for x in model_rows(program)),
        "model mismatch",
    )


def validate(inputs, data):
    require(data.keys() == PINS.keys() | LOGS.keys(), "outputs")
    require(
        all(len(blob) <= supervisor.MAX_EVIDENCE for blob in data.values()),
        "evidence file limit",
    )
    for k, pin in PINS.items():
        require(sha(data[k]) == pin, "unexpected " + k)
    for k, log in LOGS.items():
        require(data[k] == log, "unexpected " + k)
    require(
        negative(inputs["Audit.lean"]) == data["Bad.lean"]
        and literal(data) == data["Evidence.lean"],
        "witness drift",
    )
    installed(data["fixed.jsonl"])
    compare(data["paths.jsonl"], data["live.jsonl"], data["program.json"])


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "RuntimeImports." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.refinement",
        "RuntimeImports.bound RuntimeImports.checked RuntimeImports.exact_package SolverHost.exact_package RuntimeImports.Listing.compiled RuntimeImports.Listing.complete RuntimeImports.progress RuntimeImports.preserved RuntimeImports.fits",
    )
    connected(
        "Witness.safety",
        "RuntimeImports.interrupted RuntimeImports.Listing.between RuntimeImports.Listing.pending RuntimeImports.Listing.projection",
    )
    connected("Witness.arrest", "RuntimeImports.never RuntimeImports.checked")
    connected("classified", "RuntimeImports.select SolverHost.select")
    connected(
        "registered",
        "RuntimeImports.eligible RuntimeImports.dispatch HostEffects.recognized",
    )
    connected(
        "authority",
        "RuntimeImports.isolation RuntimeImports.prefixes RuntimeImports.prepend RuntimeImports.progress RuntimeImports.preserved",
    )
    connected(
        "no_overlap",
        "RuntimeImports.allocated RuntimeImports.minimum ReadRuntime.roundup RuntimeImports.prefixes RuntimeImports.preserved",
    )
    connected("diagnostic", "RuntimeImports.checked RuntimeImports.disclosed")
    connected(
        "together",
        "RuntimeImports.Combined.exposed RuntimeImports.Combined.decision RuntimeImports.WitnessCheck.fresh_iff RuntimeImports.WitnessCheck.refutation RuntimeImports.WitnessCheck.conflict RuntimeImports.WitnessCheck.merged RuntimeImports.WitnessCheck.pair RuntimeImports.WireCheck.checked RuntimeImports.WireCheck.encoded SolverHost.required RuntimeImports.Independent.tableSat RuntimeImports.Independent.packed RuntimeImports.paid RuntimeImports.exact_debit",
    )
    connected("unpaid", "SolverHost.no_work RuntimeImports.valid")
    connected("counted", "RuntimeImports.overrun")
    connected("failure", "RuntimeImports.reserve RuntimeImports.plan")
    connected("contents", "RuntimeImports.no_shrink")
