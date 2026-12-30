"""Offline StreamController witness generation and cross-checks."""

import functools
import itertools
import json
import operator

import supervisor
from baseline import require

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "faca3967a9e7e9281c95074013f4953d7be0a7c794d7e4cae23c735dcf59787c",
    "Evidence.lean": "6e15134006428aaa21cacca3607023219ecad56b1ad7bf4078a61c9eedc378bc",
    "controller-closures.jsonl": "168c7942f9b2078cb2bfaad940b9b6a3b38ba2e145ba6674c1d84a5a9a48f967",
    "controller-first-dependencies.jsonl": "de62fd939a6f98a981a741f19844c6444abaa9c4af0a178f84c0edaac6b5871a",
    "controller-last-dependencies.jsonl": "a58d669f8562c0ac1525b0003429f751e3352782208a4a200e84d540b4d5ae6c",
    "controller-statements.jsonl": "12d9023c76b72fe905cdc9813a6c6d426f2cc1bd3c38e2957d93871c2177b613",
    "live.jsonl": "5d66f4620b6b30e014decf4b441001b072ab6cb12f80e7adc3d638d82d350aa3",
    "paths.jsonl": "e0db6824231a9be12d858abfe2c1d361ddd8a556f43a0f5e3b01de4808a49213",
    "refused.jsonl": "f1d02e3e047382e03430854b519723200ff3a1148e232c54c1378ed49336d8f0",
}

LOGS = {
    "audit.log": b"Audited 2094 theorems and 23256 declarations\n",
    "bad.log": b"Bad.lean:17:0: error: unexpected assumption false_controller [planted]\n",
    "controls.log": b"1432 plans, 2440 calls per matching profile and layout, 5728 profile refusals, 254 successful transcripts, 1113 unused suffixes, 11370 edits, 1020 thresholds and 10 additional refusals matched\n",
}

RUN = b"import Evidence\n#eval StreamController.Controls.cases\n#eval StreamController.Boundary.bounds\n"


def literal():
    return """import StreamController.Boundary

namespace StreamController.Witness
open StreamLine StreamBudget

theorem line {b : Nat} (word : b < 2^64) (engine : Engine) (source : Bytes) (credit : Nat) :
    (∀ policy schedule, Granted policy →
      service Evidence.line engine policy b source schedule credit = some (through source))
      ↔ Sharp.slots source .start ≤ credit ∧ Sharp.charge source ≤ b :=
  Sharp.per_input Evidence.line_checked word engine source credit

theorem advance {b : Nat} (word : b < 2^64) (engine : Engine) (source : Bytes) (credit : Nat) :
    (∀ policy schedule, Granted policy →
      service Evidence.advance engine policy b source schedule credit = some (through source))
      ↔ Sharp.slots source .start ≤ credit ∧ Sharp.charge source ≤ b :=
  Sharp.per_input Evidence.advance_checked word engine source credit

theorem confirmed {p b source cs t ys}
    (ok : readAnswer Evidence.line .wasm p b source cs t = some ys) :
    Granted p ∧ ys = through source ∧ ys = t.observed.memory.sink ∧
      (10 ∉ ys → t.observed.memory.rest = []) ∧
      (∀ a, a <+: t.observed.record.report.log.events → SoundPrefix p a) := by
  obtain ⟨verified,grant,y,written,last,_,cuts⟩ := publish ok
  have obs := (StreamController.verified.mp verified).2.1
  exact ⟨grant,y,written.trans (effects obs).2.1.2.2,last,fun a part => (cuts a part).1⟩

theorem rejected (l e p b source cs) :
    drive (Evidence.mutant l) e p b source cs = none := by
  simp [drive,Evidence.refused]

end StreamController.Witness
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_controller : False := planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `StreamController.Witness.line then `false_controller else n
  let statements""",
        )
        .replace(b'"controller-', b'"negative-')
    )


def simulate(policy, fuel, src, pulses, index=0):
    rd, wr, read, write, cap = policy
    allowed = rd != wr and 0 < cap <= 4096 and rd == read != 0 and wr == write != 0
    events, calls, rx, tx = [], [], [], []
    # Maintain a request to be issued and a reply continuation separately.
    offer = [0, rd, wr] if allowed else None
    ticket = 0
    active = None
    committed = cancel = False
    requests = 0
    terminal = None if allowed else 4

    def blob(xs):
        return [len(xs), *xs]

    def advance(t):
        if t[0] == 0:
            return [1, rd, cap]
        if t[0] == 3:
            return [3, wr] if t[1] == rd else None
        if t[0] == 2:
            rest = rx[len(tx) :]
            if 10 in rest:
                rest = rest[: rest.index(10) + 1]
            if 10 in tx:
                return [3, rd]
            if rest:
                return [2, wr, *blob(rest)]
            return [1, rd, cap]
        raise ValueError("unexpected operation")

    for code, n, size in pulses:
        if terminal is not None:
            break
        if code == 5 and not cancel:
            events.append([4])
            cancel = True
            if active is None:
                terminal = 2
            continue
        if n != ticket:
            break
        if code == 0 and active is None:
            active = offer
            events.append([0, n, *active])
            requests += 1
            continue
        if active is None:
            break
        if code == 1:
            events.append([1, n])
            continue
        if code == 2 and not committed and size > 0:
            if active[0] == 1:
                part = src[len(rx) :][: min(cap, size)]
                rx.extend(part)
            elif active[0] == 2:
                part = active[3:][:size]
                tx.extend(part)
            else:
                part = []
            events.append([2, n, *active, *blob(part)])
            committed = True
            if cancel:
                continue
            if active[0] != 1:
                offer = advance(active)
                continue
            cost = 1 + (part.index(10) if 10 in part else len(part))
            low = fuel < cost
            paid = min(fuel, cost)
            result = [] if low else part[:cost]
            calls.append([n, fuel, int(low), paid, *blob(part), *blob(result)])
            fuel -= paid
            if low:
                terminal = 1
            else:
                offer = [2, wr, *blob(result)] if result else [3, rd]
            continue
        if code == 4 or (code == 3 and committed):
            events.append([3, n, int(code == 3)])
            if cancel:
                terminal = 2
            elif code == 4:
                terminal = 3
            elif offer is None:
                terminal = 0
            else:
                active = None
                committed = False
                ticket += 1
            continue
        break
    status = (
        terminal
        if terminal is not None
        else (5 if active is None else 6 + 2 * int(committed) + int(cancel))
    )
    tag = [0, 1, 2, 3, 5, 4, 4, 4, 4, 4][status]
    num = 0 if status in (0, 1, 2, 4) else ticket
    return [
        index,
        tag,
        fuel,
        requests,
        *blob(rx),
        *blob(tx),
        len(calls),
        *itertools.chain.from_iterable(calls),
        len(events),
        *itertools.chain.from_iterable(events),
        status,
        num,
        len(pulses) - len(events),
        *blob(src[len(rx) :]),
        *blob(tx),
    ]


def cycle(n, limit, before=0, after=0):
    return (
        [(0, n, 0)]
        + [(1, n, 0)] * before
        + [(2, n, limit)]
        + [(1, n, 0)] * after
        + [(3, n, 0)]
    )


def corpus():
    full = 2**64 - 1
    auth = [7, 11, 7, 11, 4]
    for n in range(4):
        for word in itertools.product([0, 10, 13, 255], repeat=n):
            xs = list(word)
            for style in (0, 1):
                pulses = []
                for k in range(2 * n + 4):
                    pulses.extend(
                        cycle(k, 1) if style == 0 else cycle(k, 1 + k % 4, k % 2, k % 3)
                    )
                row = simulate(auth, full, xs, pulses)
                cost = full - row[2]
                for b in sorted({0, cost - 1, cost, 2 * n + 1, full}):
                    yield auth, b, xs, pulses
                # A strictly finished transcript has no unconsumed suffix.
                if row[3] < 2 * n + 4:
                    yield (
                        auth,
                        cost,
                        xs,
                        pulses[
                            : sum(
                                3 + (k % 2 + k % 3 if style else 0)
                                for k in range(row[3])
                            )
                        ],
                    )
    # Every prefix and local fault of a complete history with read-ahead,
    # partial writes and pre/post-commit delays.
    sample = [65, 66, 13, 67, 10, 255]
    base = functools.reduce(
        operator.iadd,
        (cycle(i, q, 1, 1) for i, q in enumerate([1, 4, 1, 2, 1, 4, 1, 2, 1])),
        [],
    )
    for k in range(len(base) + 1):
        pre = base[:k]
        yield auth, full, sample, pre
        if k == len(base):
            continue
        op, t, z = base[k]
        for suffix in [
            [(5, 0, 0)],
            [(5, 0, 0), (5, 0, 0)],
            [(op, t + 1, z)],
            [(4, t, 0)],
            [(3, t, 0)],
            [(2, t, 0)],
            [(2, t, full)],
            [(0, t, 0)],
            [(1, t, 0)],
        ]:
            yield auth, full, sample, pre + suffix + base[k:]
    for p in [
        [0, 11, 0, 11, 1],
        [7, 0, 7, 0, 1],
        [7, 7, 7, 7, 1],
        [7, 11, 0, 11, 4],
        [7, 11, 7, 0, 4],
        [7, 11, 11, 7, 4],
        [7, 11, 7, 11, 0],
        [7, 11, 7, 11, 4097],
        [7, 11, 7, 11, full],
        [full, 1, full, 1, 1],
        [11, 7, 11, 7, 4096],
    ]:
        for n in (0, 1, 7, len(base)):
            yield p, full, sample, base[:n]
    # Exactly one page of guest memory, boundary reads and a second chunk.
    wide = [full, full - 1, full, full - 1, 4096]
    for xs in (
        [10] + [13] * 4095,
        [13] * 4095 + [10],
        [255] * 4096,
        [0] * 4096 + [10, 128],
    ):
        pulses = functools.reduce(operator.iadd, (cycle(k, full) for k in range(8)), [])
        fee = full - simulate(wide, full, xs, pulses)[2]
        for b in [0, fee - 1, fee, full]:
            yield wide, b, xs, pulses
    for n in range(1, 12):
        pulses = functools.reduce(
            operator.iadd,
            (cycle(k, 1 + (k * 13 + n) % 5) for k in range(2 * n + 4)),
            [],
        )
        for b in [n, 2 * n, 2 * n + 1]:
            yield [n, n + 1, n, n + 1, n], b, [13] * n, pulses


def plans():
    return "".join(
        "\t".join(
            map(str, [*p, b, len(xs), *xs, *itertools.chain.from_iterable(actions)])
        )
        + "\n"
        for p, b, xs, actions in corpus()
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
        require(len(rows) == 2864 and rows[:1432] == rows[1432:], "guest layout drift")
        half = b"".join(rows[:1432])
        require(runs.setdefault(solver, half) == half, "trace drift")
    return runs[True], runs[False]


def compare(paths, live, refused):
    records = list(model_rows())
    planned = list(corpus())
    require(len(planned) == len(records) == 1432, "plans")

    def rows(items):
        return b"".join((json.dumps(x) + "\n").encode() for x in items)

    expected = rows(records)
    rejected = rows([j, b, 1] for j, (_, b, _, _) in enumerate(planned))
    require(len(paths.splitlines()) == 1434, "probe count")
    require(
        paths == expected + b"[1432, 2440, 254, 1113, 11370]\n[1020, 7, 3]\n",
        "model mismatch",
    )
    require(len(live.splitlines()) == 1432, "runtime count")
    require(live == expected, "runtime mismatch")
    require(len(refused.splitlines()) == 1432, "profile count")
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
        reached = audit.closure(graph, "StreamController." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.line",
        "StreamLine.Evidence.line_checked StreamController.Sharp.per_input StreamController.predicted StreamController.equivalent StreamController.follow StreamController.submitted StreamBudget.exact_guest Functional.Wasm.validated_execution",
    )
    connected(
        "Witness.advance",
        "StreamLine.Evidence.advance_checked StreamController.Sharp.per_input StreamController.Sharp.decreases StreamController.Sharp.minimum StreamBudget.Tight.unit_cost",
    )
    connected(
        "Witness.confirmed",
        "StreamController.publish StreamController.sound StreamController.WaitBound.controller StreamController.prefix_safe StreamController.effects StreamController.exactly StreamController.transfer_log StreamController.produced StreamController.Online.agrees",
    )
    connected("Witness.rejected", "StreamLine.Evidence.refused")
    connected(
        "characterization",
        "StreamController.complete StreamController.canonical StreamController.realize StreamController.predict_prefix StreamController.selected",
    )
    connected(
        "context",
        "StreamController.Binding.identity StreamBudget.Stability.identity StreamController.verified",
    )
    connected("consumed", "StreamController.used StreamController.certified")
    connected("first_refusal", "StreamController.fixed")
    connected("Boundary.premature", "StreamController.characterization")
    connected("Binding.no_guest", "StreamController.denied")
    connected("threshold", "StreamController.predicted StreamBudget.complete_iff")
    connected("joint", "StreamController.required StreamBudget.Simultaneous.joint")
    connected("Incremental.hidden", "StreamBudget.stop StreamController.Online.agrees")
