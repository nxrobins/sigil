"""Offline StreamBudget witness generation and cross-checks."""

import itertools
import json

import supervisor
from baseline import require

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "6ff45b1cfb59c5164571633b9c6bbfab568abec84dc41270895674614178c5f2",
    "Evidence.lean": "7c112e09054459ec9e939546b9d6251261c7e94b5b877b4a4e94299e98099ccb",
    "budget-closures.jsonl": "02673e82d29885a7154f883713602e36c9a773ea6e28cec6ab317ef8ab4848bb",
    "budget-first-dependencies.jsonl": "dcf2d33b0f7350b911ab9cf1577cc80f9b7b1a93cfa71f14f06f323d36d3a71c",
    "budget-last-dependencies.jsonl": "b366a6a3178503e3e540cf9b6bb4fda7dc160926cfb65f6a8a8e61a7c32513bc",
    "budget-statements.jsonl": "e8359504d12d8801bb3b1b3d60980bf49ba482305c873cf660c1d4251a488c8b",
    "live.jsonl": "a886941a70abdc68c707ba5289ea88cdfc55c84a61142312ddfbaa47f0a792f8",
    "paths.jsonl": "0cba1b2f5327938f491340afe6e676ebf66258c20de0cd5cddd88a33c2602673",
    "refused.jsonl": "6419a85142b5442207315c51d43428cf7fdef8a096463a3f114a6dd4e26cc49a",
}

LOGS = {
    "audit.log": b"Audited 2003 theorems and 22864 declarations\n",
    "bad.log": b"Bad.lean:17:0: error: unexpected assumption false_budget [planted]\n",
    "controls.log": b"1371 histories and 2451 guest calls per solver layout and profile, 5484 profile refusals, 35754 altered records or outputs, 2083 prefix checks and 20 invalid controls matched\n",
}

RUN = b"import Evidence\n#eval StreamBudget.Controls.histories\n"


def literal():
    return """import StreamBudget.Controls
namespace StreamBudget.Witness
open StreamLine
variable {p : Policy} {b : Nat} {source : Bytes}

theorem line (grant : Granted p) (word : b < 2^64)
    (enough : 2*source.length+1 ≤ b) (engine schedule) :
    ∃ record, accepts Evidence.line engine p b (session p schedule (2*source.length+4) source)
      record (through source) = true :=
  delivers Evidence.line_checked grant word enough engine schedule

theorem advance (grant : Granted p) (word : b < 2^64)
    (enough : 2*source.length+1 ≤ b) (engine schedule) :
    ∃ record, accepts Evidence.advance engine p b (session p schedule (2*source.length+4) source)
      record (through source) = true :=
  delivers Evidence.advance_checked grant word enough engine schedule

theorem joint (word : b < 2^64) (n credit : Nat) :
    (∀ p schedule source, Granted p → source.length = n →
      ∃ r, inspect Evidence.line .wasm p b (session p schedule credit source) = some r ∧
        r.result = .normal (.stop .ok))
    ↔ 2*n+4 ≤ credit ∧ 2*n+1 ≤ b :=
  Simultaneous.joint Evidence.line_checked word .wasm n credit

theorem refused (layout engine p b es) :
    inspect (Evidence.mutant layout) engine p b es = none := by
  simp [inspect,guard,Evidence.refused]

theorem unchanged (a w p b es) :
    inspect Evidence.line a p b es = inspect Evidence.advance w p b es :=
  agreement Evidence.line_checked Evidence.advance_checked a w p b es

end StreamBudget.Witness
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_budget : False := planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `StreamBudget.Witness.line then `false_budget else n
  let statements""",
        )
        .replace(b'"budget-', b'"negative-')
    )


def corpus():
    full = 2**64 - 1
    small = [
        list(x) for n in range(4) for x in itertools.product([0, 10, 13, 255], repeat=n)
    ]
    small += [[97, 98, 99, 100, 101, 10, 0], [0, 128, 255, 0, 10, 255], [255] * 9]
    large = [[65] * 4096, [10] + [65] * 4095, [65] * 4095 + [10]]
    for src in small + large:
        for style in [0, 1, 2] if len(src) < 4096 else [2]:
            fee = simulate(style, 0, full, src)[2]
            need = full - fee
            for b in [0, need - 1, need, 2 * len(src) + 1, full]:
                yield style, 0, b, src
    for mode in range(1, 10):
        for b in [0, 1, 2, full]:
            yield 0, mode, b, [13, 10, 255]


def simulate(style, mode, b, src, index=0):
    received, written, calls, events = [], [], [], []

    def blob(xs):
        return [len(xs), *xs]

    def answer(tag):
        return [
            index,
            tag,
            b,
            n,
            *blob(received),
            *blob(written),
            len(calls),
            *itertools.chain.from_iterable(calls),
            len(events),
            *itertools.chain.from_iterable(events),
        ]

    def ask(op):
        nonlocal n
        t = n
        n += 1
        events.append([0, t, *op])
        if style == 1:
            events.extend([[1, t]] * (t % 2))
        return t

    def commit(t, op, xs):
        events.append([2, t, *op, *blob(xs)])

    def reply(t, ok=1):
        if style == 1:
            events.extend([[1, t]] * (t % 3))
        events.append([3, t, ok])

    def turn(op):
        t = ask(op)
        commit(t, op, [])
        reply(t)

    def quota(t):
        return [1, 1 + t % 4, 4096][style]

    n = 0
    if mode == 9:
        return answer(5)
    turn([0, 7, 11])
    read = [1, 7, [4, 4, 4096][style]]
    while True:
        t = ask(read)
        if mode == 6:
            return answer(4)
        if mode == 7:
            reply(t, 0)
            return answer(3)
        x = src[: 4 if mode else quota(t)]
        src = src[len(x) :]
        if mode == 1:
            events.extend([[4], [1, t]])
        commit(t, read, x)
        received += x
        if mode == 1:
            reply(t)
            return answer(2)
        price = 1 + (x.index(10) if 10 in x else len(x))
        paid = min(price, b)
        exhausted = int(b < price)
        out = [] if exhausted else x[:price]
        calls.append([t, b, exhausted, paid, *blob(x), *blob(out)])
        b -= paid
        if exhausted:
            return answer(1)
        if mode == 2:
            events.append([4])
        reply(t, int(mode != 3))
        if mode in (2, 3):
            return answer(mode)
        while out:
            op = [2, 11, *blob(out)]
            m = ask(op)
            if mode == 8:
                return answer(4)
            if mode == 5:
                events.append([4])
            part = out[: quota(m)]
            written += part
            commit(m, op, part)
            if mode == 4:
                events.append([1, m])
            reply(m, int(mode != 4))
            if mode in (4, 5):
                return answer(7 - mode)
            out = out[len(part) :]
        if not x or 10 in x:
            break
    turn([3, 7])
    turn([3, 11])
    return answer(0)


def plans():
    return "".join(
        "\t".join(map(str, [s, m, b, *xs])) + "\n" for s, m, b, xs in corpus()
    ).encode()


def model_rows():
    for index, args in enumerate(corpus()):
        yield simulate(*args, index=index)


def native(work):
    runs = {}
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
            work / "probe.rs",
            "-o",
            binary,
        ]
        require(not command(build), "probe compile")
        raw = command([binary], work)
        rows = raw.splitlines(keepends=True)
        require(len(rows) == 2742 and rows[:1371] == rows[1371:], "guest layout drift")
        half = b"".join(rows[:1371])
        require(runs.setdefault(solver, half) == half, "trace drift")
    return runs[True], runs[False]


def compare(paths, live, refused):
    records = list(model_rows())
    planned = list(corpus())
    require(len(planned) == len(records) == 1371, "plans")

    def rows(items):
        return b"".join((json.dumps(x) + "\n").encode() for x in items)

    expected = rows(records)
    rejected = rows([j, b, 1] for j, (_, _, b, _) in enumerate(planned))
    require(len(paths.splitlines()) == 1372, "probe count")
    require(paths == expected + b"[1371, 2451, 35754, 2083, 20]\n", "model mismatch")
    require(len(live.splitlines()) == 1371, "runtime count")
    require(live == expected, "runtime mismatch")
    require(len(refused.splitlines()) == 1371, "profile count")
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
        reached = audit.closure(graph, "StreamBudget." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.line",
        "StreamLine.Evidence.line_checked StreamBudget.delivers StreamBudget.required StreamLine.required",
    )
    connected(
        "Witness.advance",
        "StreamLine.Evidence.advance_checked StreamBudget.delivers StreamBudget.required StreamLine.required",
    )
    connected(
        "Witness.joint",
        "StreamBudget.Simultaneous.joint StreamBudget.Simultaneous.count StreamBudget.Tight.witness StreamBudget.required",
    )
    connected("Witness.refused", "StreamLine.Evidence.refused")
    connected("Witness.unchanged", "StreamBudget.agreement")
    connected(
        "correspondence",
        "StreamBudget.exact_guest StreamBudget.Payments.connected StreamBudget.Chain.exact Functional.Wasm.validated_execution RuntimeImports.Witness.same",
    )
    connected(
        "reported",
        "StreamBudget.any_cut StreamBudget.success StreamBudget.bound StreamLine.no_grants",
    )
    connected(
        "Stability.identity",
        "StreamBudget.Stability.exact StreamBudget.accepted Functional.decoder_sound Functional.Wasm.checked",
    )
    connected(
        "Stability.schedule",
        "StreamBudget.Stability.lower StreamBudget.any_cut StreamBudget.account",
    )
    connected(
        "rejects_suffix",
        "StreamBudget.no_suffix StreamBudget.equivalent StreamBudget.terminal",
    )
    connected("changed", "StreamBudget.equivalent StreamBudget.unique")
    connected("refuses_output", "StreamBudget.reported")
