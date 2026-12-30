"""Offline StreamCursor witness generation and cross-checks."""

import functools
import itertools
import json
import operator

import supervisor
from baseline import require
from supervisor import bounded

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts import StreamController
from hosts.common import CLI, command, library

OBSERVED = "9b01daf141c555d43e624d3e8fe9222d1f71c9174d258d52bd8ddb2fb2a97aa6"

PINS = {
    "Bad.lean": "3854f170f2c3e7cc4b9a9dfcdf5733e46f2fb199842b9352ef4ce35655aae3d3",
    "Evidence.lean": "19ebe92241ed818006b2b9ff2fb2f4ab1f3b42aa277c5dfd509efe7dda3ac50a",
    "cursor-closures.jsonl": "218ccca8e72e58c367071c8db82effe8aa475e3bd2e0e925c3fce8724fe1988c",
    "cursor-first-dependencies.jsonl": "de62fd939a6f98a981a741f19844c6444abaa9c4af0a178f84c0edaac6b5871a",
    "cursor-last-dependencies.jsonl": "416ec825308672b9f26f8f42321fabcee364b32830ec5f136121607b399aa0a9",
    "cursor-statements.jsonl": "ea13b44123cd8db37e31781d02df8db01a822a5c677e0b8ab4b00dce6aabb960",
    "live.jsonl": "328ff364aae8e83eabcebabdf6a124490356fa65e8537f1eec9beddb61647d2d",
    "paths.jsonl": "580093781b29adbf1ab4799939a89155176b845b5de94119b04367965e64321e",
    "refused.jsonl": "6ff6e1df1a522c0c7052cd34fa90f223969c96510e95545a7bf67aad97f89e60",
}

LOGS = {
    "audit.log": b"Audited 2164 theorems and 23598 declarations\n",
    "bad.log": b"Bad.lean:17:0: error: unexpected assumption false_cursor [planted]\n",
    "controls.log": b"1736 plans, 35062 snapshots, 2672 calls per matching profile and layout, 6944 profile refusals, 623 complete transcripts, 254 successful transcripts, 6853 edits and 13888 malformed rows refused\n",
}

RUN = b"import Evidence\n#eval StreamCursor.Controls.cases\n"


def literal():
    return """import StreamController.Witness
import StreamCursor.Controls

namespace StreamCursor.Witness
open StreamLine StreamBudget StreamController

theorem line {b : Nat} (word : b < 2^64) (e : Engine) (source : Bytes) (credit : Nat) :
    (∀ p q, Representable p → gate p →
      serve Evidence.line e p b source q credit = some (through source)) ↔
      Sharp.slots source .start ≤ credit ∧ Sharp.charge source ≤ b :=
  StreamCursor.complete Evidence.line_checked word e source credit

theorem advance {b : Nat} (word : b < 2^64) (e : Engine) (source : Bytes) (credit : Nat) :
    (∀ p q, Representable p → gate p →
      serve Evidence.advance e p b source q credit = some (through source)) ↔
      Sharp.slots source .start ≤ credit ∧ Sharp.charge source ≤ b :=
  StreamCursor.complete Evidence.advance_checked word e source credit

theorem confirmed {ws z ys}
    (ok : output Evidence.line .wasm ws z = some ys) :
    ∃ p b xs cs, Words.parse ws = some (p,b,xs,cs) ∧
      gate p ∧ z.trace.unused = [] ∧ ys = through xs ∧
      ys = (view z.trace.events).written ∧
      (10 ∉ ys → z.trace.handles.rd = xs.length) ∧
      b = z.trace.pc.2 + z.trace.handles.wr + Tight.overhead z.trace.events :=
  (correct ok).2.2

theorem progress {p b source cs n} (word : b < 2^64) (raw : Representable p)
    (room : n ≤ (session Evidence.advance .wasm p b source cs).events.length) :
    let z := session Evidence.advance .wasm p b source cs
    let pre := z.events.take n
    SoundPrefix p pre ∧ (view pre).written <+: through source ∧
      ∃ r, z.marks[n]? =
        some ⟨(view pre).received.length,(view pre).written.length,r⟩ := by
  obtain ⟨_,_,_,point,ok,part,_⟩ :=
    every_cut Evidence.advance_checked word raw .wasm source cs n room
  exact ⟨ok,part,_,point⟩

theorem rejected (l e ws) : capture (Evidence.mutant l) e ws = none := by
  simp [capture,Evidence.refused,guard,failure]

end StreamCursor.Witness
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_cursor : False := planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `StreamCursor.Witness.line then `false_cursor else n
  let statements""",
        )
        .replace(b'"cursor-', b'"negative-')
    )


def instrument(original, observer):
    start = b"    for &[op, k, amount] in steps {\n"
    stop = b"    let (status, tag, local) = match phase {"
    last = b"    bytes(&mut result, output.get_ref());\n"
    sample = (
        b"    observe(&mut points, &input, &output, &j, (phase, cancelled, ticket));\n"
    )
    for marker in (start, stop, last):
        require(original.count(marker) == 1, "unexpected probe structure")
    return (
        original.replace(
            start, b"    let mut points = Vec::new();\n" + start + b"    " + sample
        )
        .replace(stop, sample + stop)
        .replace(
            last,
            last
            + b"    result.push(points.len() as u64);\n    result.extend(points.into_iter().flatten());\n",
        )
        + b"\n"
        + observer
    )


def corpus():
    yield from StreamController.corpus()
    # A short write or read can settle before or after cancellation.
    # Sweep every positive prefix of the two operations under each order.
    cycle = StreamController.cycle
    start = cycle(0, 1)
    for n in range(1, 9):
        policy = [19, 17, 19, 17, n]
        xs = [*list(range(65, 65 + n)), 10, 255]
        for k in range(1, n + 1):
            for ticket, pre in ((1, start), (2, start + cycle(1, n))):
                for before in (False, True):
                    for ok in (3, 4):
                        delay = [(1, ticket, 0)]
                        cancel = [(5, 0, 0)]
                        middle = [(2, ticket, k)]
                        order = (
                            cancel + delay + middle
                            if before
                            else middle + delay + cancel
                        )
                        yield (
                            policy,
                            n + 1,
                            xs,
                            [*pre, (0, ticket, 0), *order, *delay, (ok, ticket, 0)],
                        )
    # Separate the two close handles. Fail either close before or after commit.
    for close in (3, 4):
        for after in (False, True):
            for xs in ([10], [10, 255], [13, 10, 0], [255, 10]):
                steps = functools.reduce(
                    operator.iadd, (cycle(i, 4) for i in range(close)), []
                )
                steps += (
                    [(0, close, 0)]
                    + ([(2, close, 1)] if after else [])
                    + [(4, close, 0)]
                )
                yield [1, 2, 1, 2, 4], 2, xs, steps


def plans():
    return "".join(
        "\t".join(
            map(str, [*p, b, len(xs), *xs, *itertools.chain.from_iterable(actions)])
        )
        + "\n"
        for p, b, xs, actions in corpus()
    ).encode()


def model_rows():
    # Independently rerun the original oracle at each prefix. Only accepted
    # commands advance the journal. Do not count an invalid tail twice.
    for index, (policy, b, source, cs) in enumerate(corpus()):
        points = []
        for k in range(len(cs) + 1):
            r = StreamController.simulate(policy, b, source, cs[:k], index)
            rd = r[4]
            wr = r[5 + rd]
            status, local, left = r[-(len(source) - rd + wr + 5) :][:3]
            if left:
                break
            points.extend((rd, wr, r[2], status, local))
        final = StreamController.simulate(policy, b, source, cs, index)
        yield [*final, len(points) // 5, *points]


def native(work):
    runs = {}
    observed = instrument(
        bounded(work / "StreamController/probe.rs"), bounded(work / "probe.rs")
    )
    require(sha(observed) == OBSERVED, "unexpected instrumented probe")
    with (work / "observe.rs").open("xb") as f:
        f.write(observed)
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
        solver = "solver" in feats
        build = [
            "rustc",
            "--edition=2024",
            "-O",
            "-Dwarnings",
            "-L",
            f"dependency={CLI.parent / 'deps'}",
            "--extern",
            f"sigil_runtime={runtime}",
            *(["--cfg", "host_solver"] if solver else []),
            work / "observe.rs",
            "-o",
            binary,
        ]
        require(not command(build), "probe compile")
        raw = command([binary], work)
        rows = raw.splitlines(keepends=True)
        require(len(rows) == 3472 and rows[:1736] == rows[1736:], "guest layout drift")
        half = b"".join(rows[:1736])
        require(runs.setdefault(solver, half) == half, "trace drift")
    return runs[True], runs[False]


def compare(paths, live, refused):
    records = list(model_rows())
    planned = list(corpus())
    require(len(planned) == len(records) == 1736, "plans")

    def rows(items):
        return b"".join((json.dumps(x) + "\n").encode() for x in items)

    expected = rows(records)
    rejected = rows([j, b, 1] for j, (_, b, _, _) in enumerate(planned))
    require(len(paths.splitlines()) == 1737, "probe count")
    require(
        paths == expected + b"[1736, 35062, 2672, 623, 254, 6853, 13888]\n",
        "model mismatch",
    )
    require(len(live.splitlines()) == 1736, "runtime count")
    require(live == expected, "runtime mismatch")
    require(len(refused.splitlines()) == 1736, "profile count")
    require(refused == rejected, "profile mismatch")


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
        and literal() == data["Evidence.lean"],
        "witness drift",
    )
    compare(data["paths.jsonl"], data["live.jsonl"], data["refused.jsonl"])


def produce(work, inputs):
    live, refused = native(work)
    data = {"live.jsonl": live, "refused.jsonl": refused, "Evidence.lean": literal()}
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "StreamCursor." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.line",
        "StreamLine.Evidence.line_checked StreamCursor.complete StreamCursor.automatic StreamController.Sharp.per_input StreamController.predicted StreamController.submitted StreamBudget.exact_guest Functional.Wasm.validated_execution",
    )
    connected(
        "Witness.advance",
        "StreamLine.Evidence.advance_checked StreamCursor.complete StreamController.Sharp.minimum StreamBudget.Tight.unit_cost",
    )
    connected(
        "Witness.confirmed",
        "StreamCursor.correct StreamCursor.success StreamCursor.offsets StreamCursor.positions StreamController.exactly StreamCursor.gate_ok StreamCursor.Words.write_back StreamCursor.Words.parse",
    )
    connected(
        "Witness.progress",
        "StreamCursor.every_cut StreamCursor.snapshot StreamController.prefix_safe StreamController.Binding.resources StreamCursor.history StreamCursor.agrees StreamCursor.paired_run",
    )
    connected("Witness.rejected", "StreamLine.Evidence.refused")
    connected(
        "lockstep",
        "StreamCursor.execute StreamCursor.dispatch_ok StreamCursor.move StreamCursor.move_read StreamCursor.write_next StreamCursor.Ports.put StreamCursor.append_only StreamCursor.moved StreamCursor.paid_next StreamCursor.resume_ok StreamController.produced",
    )
    connected(
        "same_decision",
        "StreamCursor.history StreamCursor.output StreamCursor.capture StreamCursor.verifyClaim StreamController.answer StreamController.certify",
    )
    connected(
        "decision",
        "StreamCursor.same_decision StreamController.sound StreamController.exactly",
    )
    connected(
        "same_row",
        "StreamCursor.erase_tag StreamCursor.history StreamController.Controls.row StreamBudget.Controls.row",
    )
    connected(
        "reject_extra",
        "StreamCursor.unique StreamBudget.Stability.exact StreamCursor.correct",
    )
    connected(
        "Words.exact_fields",
        "StreamController.Controls.fields StreamCursor.Words.triples_write StreamCursor.Words.triples_read",
    )
    connected("stall", "StreamCursor.execute StreamCursor.dispatch")
    connected("no_effect", "StreamCursor.gate_ok StreamCursor.idle")
    connected("after_cancel", "StreamCursor.execute StreamCursor.settleAt")
    connected("late", "StreamCursor.send StreamCursor.holder")
