"""Offline StreamDisclosure witness generation and cross-checks."""

import itertools
import json

import supervisor
from baseline import require
from supervisor import bounded

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts import StreamController, StreamCursor
from hosts.common import CLI, command, library

OBSERVED = "cae9e96eb85c065913e35e6c2dde5aa4ee70b0bcc813637063b78196ca4c7064"

PINS = {
    "Bad.lean": "f7ce95694beabd9e5b412df69b50bcd0e11df84762926d0e42f7a80e8381844a",
    "Evidence.lean": "d7c0b4459494f3bae280451929a99aacf67b12ac097074982c3545acef3e0fa0",
    "delivery-closures.jsonl": "53e0aae9f07b4a2b5ded72a25245026d573f5da86483b30693ecff95f1f13738",
    "delivery-first-dependencies.jsonl": "de62fd939a6f98a981a741f19844c6444abaa9c4af0a178f84c0edaac6b5871a",
    "delivery-last-dependencies.jsonl": "45662e2fe0718fbc3fd1c7868396fcf6fafcd9023619b50fcd878e360a412721",
    "delivery-statements.jsonl": "76ee365b1bedca468c3fdc610fbc07abad9989391bd8d00e820c9c9f865922e8",
    "live.jsonl": "6773391b4b3434d4042c5ebe8232bcd2a8106d730093912a42ac31b885827c3a",
    "paths.jsonl": "5aa79ce5b26fab5b2ef53c6f8eaac52c321debd5de3822a2c706495362e0b3f0",
    "refused.jsonl": "3056bf92f5ba89b303ea4ffd826b96a102295b2fb693f377b8f961bec1cd604c",
}

LOGS = {
    "audit.log": b"Audited 2227 theorems and 23822 declarations\n",
    "bad.log": b"Bad.lean:17:0: error: unexpected assumption false_delivery [planted]\n",
    "controls.log": b"3472 rows, 70458 states, 16776 file commits, 5180 guest calls per compatible profile and layout, 13888 profile refusals, 409 answers, 850 successful prefixes withheld, 10416 malformed rows and 10326 edited file histories refused\n",
}

RUN = b"import Evidence\n#eval StreamDisclosure.Controls.cases\n"


def literal():
    return """import StreamCursor.Witness
import StreamDisclosure.Controls

namespace StreamDisclosure.Witness
open StreamLine StreamBudget StreamController StreamCursor

theorem line {xs ys} (same : through xs = through ys) (e p b cs) :
    erase (session Evidence.line e p b xs cs) = erase (session Evidence.line e p b ys cs) :=
  same_line Evidence.line_checked same e p b cs

theorem advance {xs ys} (same : through xs = through ys) (e p b cs n) :
    erase (session Evidence.advance e p b xs (List.take n cs)) =
      erase (session Evidence.advance e p b ys (List.take n cs)) :=
  any_prefix Evidence.advance_checked same e p b cs n

theorem lineAnswer {e a row z ys} (got : fresh a Evidence.line e row = some z)
    (ok : z.answer = some ys) :
    ∃ p b xs cs, Words.parse row = some (p,b,xs,cs) ∧ Granted p ∧
      (session Evidence.line e p b xs cs).unused = [] ∧ ys = through xs ∧
      ys = (view (session Evidence.line e p b xs cs).events).written ∧
      (10 ∉ ys → (session Evidence.line e p b xs cs).handles.rd = xs.length) :=
  (successful got ok).2.2

theorem heldBack (a l e row) : fresh a (Evidence.mutant l) e row = none :=
  bad_image (Evidence.refused l) a e row

theorem unchanged {p b} (rep : Representable p) (word : b < 2^64) (e xs ys cs) :
    session Evidence.advance e p b xs cs = session Evidence.advance e p b ys cs ↔
    xs.take (session Evidence.advance e p b xs cs).handles.rd =
      ys.take (session Evidence.advance e p b ys cs).handles.rd :=
  Unread.session_iff Evidence.advance_checked word rep e xs ys cs

end StreamDisclosure.Witness
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_delivery : False := planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `StreamDisclosure.Witness.line then `false_delivery else n
  let statements""",
        )
        .replace(b'"delivery-', b'"negative-')
    )


def instrument(original, adapter):
    text = original.decode()

    def between(start, end, replacement):
        nonlocal text
        require(text.count(start) == text.count(end) == 1, "probe markers")
        a = text.index(start)
        b = text.index(end, a + 1)
        text = text[:a] + replacement + text[b:]

    def once(a, b):
        nonlocal text
        require(text.count(a) == 1, "probe insertion")
        text = text.replace(a, b)

    once("Cursor, Read, Write", "Read, Write")
    between("    fn finish(self,", "}\n\nstruct Policy", "")
    once("fn session(wasm: &[u8], id:", "fn session(wasm: &[u8], _id:")
    once("steps: &[[u64; 3]]) -> Vec<u64>", "steps: &[[u64; 3]]) -> Vec<Vec<u64>>")
    between(
        "    let mut input = Cursor::",
        "    let mut phase =",
        "    let mut files=Pair::default();\n    let mut report=Projection::default();\n",
    )
    anchor = "    for &[op, k, amount] in steps {\n"
    sample = "report.sample(&j,(phase,cancelled,ticket));\n"
    once(anchor, anchor + "        " + sample)
    for task, call in (
        ("Start", "start(&p,k,src)"),
        ("CloseIn", "close(&p,k,true)"),
        ("CloseOut", "close(&p,k,false)"),
    ):
        marker = f"Task::{task} => {{\n"
        once(marker, marker + "                        files." + call + ";\n")
    once('input.read(&mut buf).expect("memory source")', "files.read(&p,k,&mut buf)")
    once(
        'output.write(&buf[..size]).expect("memory sink")',
        "files.write(&p,k,&buf[..size])",
    )
    between(
        "    let (status, tag, local) = match phase {",
        "\n}\n\nfn main()",
        "    " + sample + "    finish_fixture(files,report,j,steps.len(),src,&p)",
    )
    return text.encode() + b"\n" + adapter


def corpus():
    for policy, b, xs, commands in StreamCursor.corpus():
        yield policy, b, xs, commands
        if 10 in xs:
            line = xs[: xs.index(10) + 1]
            # Truncate all bytes after LF, or introduce read-ahead.
            other = line if line != xs else [*line, 255, 0, 13, 10]
        else:
            # Control at the EOF boundary, not line equivalent.
            other = [*xs, 10, 255]
        yield policy, b, other, commands


def plans():
    return "".join(
        "\t".join(map(str, [*p, b, len(xs), *xs, *itertools.chain.from_iterable(cs)]))
        + "\n"
        for p, b, xs, cs in corpus()
    ).encode()


def committed(row, policy):
    i = 5 + row[4]
    i += 1 + row[i]
    n = row[i]
    i += 1
    for _ in range(n):
        i += 4
        for _ in range(2):
            i += 1 + row[i]
    events = row[i]
    i += 1
    positions = [0, 0, 0, 0, 0]
    data = []
    for _ in range(events):
        tag = row[i]
        i += 1
        if tag == 4:
            continue
        ticket = row[i]
        i += 1
        if tag == 1:
            continue
        if tag == 3:
            i += 1
            continue
        op = row[i]
        identity = row[i + 1]
        i += 2
        limit = 0
        if op == 2:
            i += 1 + row[i]
        elif op == 3:
            op = 3 if identity == policy[0] else 4
        else:
            if op == 1:
                limit = row[i]
            i += 1
        if tag == 2:
            count = row[i]
            pos = positions[op - 2 if op >= 3 else op]
            data.extend([ticket, op, pos, limit, *row[i : i + count + 1]])
            positions[op] += count
            i += count + 1
    require(positions[1:3] == [row[4], row[5 + row[4]]], "commit offsets")
    return data


def oracle(policy, b, xs, cs):
    simulate = StreamController.simulate
    points = []
    for n in range(len(cs) + 1):
        row = simulate(policy, b, xs, cs[:n])
        rd = row[4]
        wr = row[5 + rd]
        status, ticket, left = row[-(len(xs) - rd + wr + 5) :][:3]
        if left:
            break
        points.extend([wr, row[2], status, ticket])
    final = simulate(policy, b, xs, cs)
    effects = committed(final, policy)
    if status == 4:
        require(not effects and len(points) == 4, "denial")
        return [[0], [0], [0], []]
    unused = len(cs) + 1 - len(points) // 4
    ok = status == 0 and not unused
    sink = final[rd + 6 : rd + 6 + wr] if ok else []
    value = [int(ok), len(sink), *sink]
    return [[0], [1, *value], [2, *value, unused, len(points) // 4, *points], effects]


def model_rows():
    pairs = iter(corpus())
    for a, b in zip(pairs, pairs, strict=True):
        x, y = oracle(*a), oracle(*b)
        require(a[:2] == b[:2] and a[3] == b[3] and a[2] != b[2], "pair context")
        if 10 in a[2]:
            require(x[:3] == y[:3], "suffix changed observation")
        yield x
        yield y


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
        require(not any(work.glob("*.fixture")), "remaining fixture files")
        rows = raw.splitlines(keepends=True)
        require(len(rows) == 6944 and rows[:3472] == rows[3472:], "guest layout drift")
        half = b"".join(rows[:3472])
        require(runs.setdefault(solver, half) == half, "trace drift")
    return runs[True], runs[False]


def compare(paths, live, refused):
    records = list(model_rows())
    planned = list(corpus())
    require(len(planned) == len(records) == 3472, "plans")

    def rows(items):
        return b"".join((json.dumps(x) + "\n").encode() for x in items)

    expected = rows(records)
    rejected = rows([j, b, 1] for j, (_, b, _, _) in enumerate(planned))
    require(len(paths.splitlines()) == 3473, "probe count")
    require(
        paths
        == expected + b"[3472, 70458, 16776, 5180, 3400, 409, 850, 10416, 10326]\n",
        "model mismatch",
    )
    require(len(live.splitlines()) == 3472, "runtime count")
    require(live == expected, "runtime mismatch")
    require(len(refused.splitlines()) == 3472, "profile count")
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
        reached = audit.closure(graph, "StreamDisclosure." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.line",
        "StreamLine.Evidence.line_checked StreamDisclosure.same_line StreamDisclosure.runs StreamDisclosure.same_step StreamDisclosure.send_safe StreamDisclosure.read_safe StreamDisclosure.equal_charge StreamDisclosure.same_sample StreamBudget.Tight.cost_exact StreamDisclosure.same_rest StreamDisclosure.through_skip StreamBudget.exact_guest Functional.Wasm.validated_execution",
    )
    connected(
        "Witness.advance",
        "StreamLine.Evidence.advance_checked StreamDisclosure.any_prefix StreamDisclosure.same_line",
    )
    connected(
        "Witness.lineAnswer",
        "StreamDisclosure.eligible StreamDisclosure.successful StreamCursor.success StreamCursor.offsets StreamController.exactly StreamCursor.gate_ok",
    )
    connected(
        "Witness.heldBack", "StreamLine.Evidence.refused StreamDisclosure.bad_image"
    )
    connected(
        "Witness.unchanged",
        "StreamDisclosure.Unread.session_iff StreamDisclosure.Unread.equal_read StreamDisclosure.Unread.stable StreamDisclosure.Unread.dispatch_read StreamCursor.offsets",
    )
    connected(
        "exact_answer",
        "StreamCursor.capture StreamCursor.output StreamCursor.verifyClaim StreamDisclosure.eligible",
    )
    connected(
        "private_tail",
        "StreamCursor.Words.parse StreamDisclosure.fresh StreamDisclosure.pack StreamDisclosure.quiet StreamDisclosure.same_line",
    )
    connected(
        "journal",
        "StreamCursor.snapshot StreamCursor.retained StreamDisclosure.stride StreamDisclosure.width",
    )
    connected(
        "Files.checked_at",
        "StreamDisclosure.Files.trusted StreamDisclosure.Files.at_use StreamDisclosure.Files.at_index StreamDisclosure.Files.current StreamDisclosure.Files.full StreamController.effects StreamController.prefix_safe StreamCursor.cursors StreamCursor.capture",
    )
    connected("Files.no_io", "StreamDisclosure.Files.trusted StreamCursor.no_effect")
    for name in ("read_at", "write_at", "close_at"):
        connected(
            "Files." + name,
            "StreamDisclosure.Files.at_use StreamLine.Permitted StreamLine.Ordered",
        )
    connected("default_closed", "StreamDisclosure.silent StreamDisclosure.permitted")
    connected("denied", "StreamCursor.gate_ok StreamCursor.decoded")
    connected(
        "must_publish",
        "StreamCursor.success StreamDisclosure.report StreamDisclosure.answerOf",
    )
    connected("incomplete", "StreamDisclosure.answerOf StreamDisclosure.inspect")
