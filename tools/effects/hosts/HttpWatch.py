"""Offline HttpWatch witness generation and cross-checks."""

import itertools
import json
import re

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import command

PINS = {
    "Bad.lean": "e01c0ae4514ea9555d52b0487fe5cc97c3c16604ee8f09f78fc8fbfb4de26e65",
    "Evidence.lean": "acceffadeed254aa8bfd74a5dbeb1162e05fbd9a43fb720887c8bd8bb9d8af89",
    "http-watch-closures.jsonl": "9a460851e3ce2a3973bacee78259ef549867cfb94511aa1b5bfbaa8956a7aba6",
    "http-watch-dependencies.jsonl": "e72d785dadf9568504b7dced02716bff8843d8a1ad8d75d8c56d478eba7cb998",
    "http-watch-statements.jsonl": "5a7a21ff5bb8a4779ea54a8147e8bde0564d7df38518083b61a0e5eb25a03640",
    "live.jsonl": "c818fd83550587f8434b9dd95baac209560386f025343c1f99c724d5859acbb6",
    "paths.jsonl": "f3d0ea0cdd0cc0c824f96dc9305f9d9262f8623a5f6bab41e27e3d66a4864d8f",
    "program.json": "3a2604753b1aa87c8e2fc225b59765d79dbf3032846c06cee18d56833d922176",
}

LOGS = {
    "audit.log": b"Audited 1377 theorems and 17781 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_http_watch [planted, propext, Quot.sound]\n",
    "controls.log": b"129 Rust cases, 20 paths, 920 block visits, 640 guest schedules, 198 graph changes, one parent, eight pool refusals and five disclosure checks matched\n",
}


def extract(raw):
    src = raw.decode()
    lines = []
    for name in (
        "HTTP_TOTAL_TIMEOUT",
        "MAX_HTTP_REDIRECTS",
        "HTTP_WATCHDOG_TIMEOUT",
        "MAX_OUTSTANDING_HTTP_WORKERS",
    ):
        (decl,) = re.findall(r"^const " + name + r": [^;]+;", src, re.M)
        lines.append(decl)
    (counter,) = re.findall(r"^static OUTSTANDING_HTTP_WORKERS: [^;]+;", src, re.M)
    return (
        "\n".join(
            [
                *lines,
                counter,
                *[
                    re.findall("^" + name + r"[^\n]*\n.*?^\}", src, re.S | re.M)[0]
                    for name in ("enum HttpProgress ", "fn http_fetch_body_bounded\\(")
                ],
            ]
        )
        + "\n"
    ).encode()


def render(graph):
    rows = []
    for fn in graph:
        entries = [
            "(." + tag + ",[" + (",".join(map(str, targets))) + "])"
            for tag, targets in fn
        ]
        rows.append(
            "["
            + ",\n   ".join(
                ",".join(entries[i : i + 4]) for i in range(0, len(entries), 4)
            )
            + "]"
        )
    return "[\n  " + ",\n  ".join(rows) + "]"


def literal(data):
    graph = json.loads(data["program.json"])["graph"]
    return f"""import HttpWatch.Controls

namespace HttpWatch.Witness

def subject : Package := ⟨SourceShim.Witness.subject,
  {render(graph)}⟩

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same
theorem guests : HttpHost.Meets (images subject) ∧ HttpHost.Required (images subject) ∧
    HttpHost.PrivateView (images subject) ∧ HttpHost.Origin (images subject) :=
  inherited accepted

theorem result {{p g k i ptr n v r a abort xs vs t view}}
    (ok : inspect subject p g (HttpHost.call k i ptr n) v r a abort xs vs = some (t,view)) :
    vs.getLast? = some 38 ∧
    (HttpHost.invoke ((images subject).image k) k i ptr n p g v (a.schedule t) r).map HttpHost.Receipt.visible =
      some view :=
  ⟨(sound ok).2.1,guest ok⟩

end HttpWatch.Witness
""".encode()


RUN = b"import Evidence\n#eval HttpWatch.Controls.controls HttpWatch.Witness.subject\n"


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_http_watch : HttpWatch.linked HttpWatch.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HttpWatch.Witness.accepted then `false_http_watch else n
  let statements""",
        )
        .replace(b'"http-watch-', b'"negative-')
    )


def native(work):
    binary = work / "probe"
    require(
        not command(
            [
                "rustc",
                "--edition=2024",
                "-O",
                "-Dwarnings",
                work / "probe.rs",
                "-o",
                binary,
            ],
            work,
        ),
        "probe compile",
    )
    return command([binary], work)


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "HTTP projection")
    data = {"program.json": program, "live.jsonl": native(work)}
    data["Evidence.lean"] = literal(data)
    return data


def routes():
    cleanup = [32, 33, 34, 35, 36, 37, 38]
    yield 0, [0, 1, 2, 3, 4, 5, 32, 33, 50, 34, 51, 35, 52, 36, 53, 37, 54, 38]
    start = [0, 1, 2, 3, *range(6, 13)]
    yield 0, [*start, 13, 14, 30, 31, 32, 33, 50, 34, 35, 36, 37, 38]
    intro = [*start, 15, 16, 17, 18]
    step = [19, 20, 22, 24, 25, 46, 45, 44]
    for error in (False, True):
        for h in range(7):
            yield (
                0,
                intro
                + step * h
                + [19, 20, 22, 24]
                + ([26, 49] if error else [25, 27, 49, 48])
                + [47, 30, 31]
                + cleanup,
            )
    yield 0, intro + step * 7 + [19, 20, 23, 28, 29, 38]
    yield 1, [0, 1, 2, 3, 4, 5, 6, 7, 16, 15, 14, 10]
    yield 2, [0, 1]
    yield 3, [0, 1, 2, 3]


def native_cases():
    for prior in (0, 63, 64, 65):
        for n in range(8):
            for mode in range(5) if n < 7 else [5]:
                if (n == 0 and mode in (1, 2)) or (n == 6 and mode in (3, 4)):
                    continue
                held = prior < 64
                value = -502
                if held and mode == 0:
                    value = -310 if n == 6 else -418
                if held and mode == 1:
                    value = 3
                yield [
                    prior,
                    n,
                    mode,
                    value,
                    1,
                    int(held),
                    int(held and mode in (1, 2)),
                    int(held and mode == 4),
                    0,
                ]
    yield [0, 0, 6, -502, 1, 1, 1, 0, 1]


def call(k, n, flags, event):
    head = [k, n, flags, event]
    fields = k >= 2
    if flags == 8 or (fields and flags == 12):
        return [*head, -1]
    bump = 22 if k == 0 else 24 if k == 1 else 28 if flags == 11 else 40
    if event in (2, 3):
        return [*head, 0, 18 if event == 2 else 23, 0, -502, bump, 0, 0]
    blocked = n > 0 and (flags == 5 or (fields and flags != 11))
    if blocked:
        beats, actions, code = 0, 4, -403
    elif n == 6:
        beats, actions, code = 6, 15, -310
    else:
        beats, actions = n + 1, 6 + 2 * n
        code = -502 if flags == 16 else -500 if flags in (29, 30) else bump * 2**32 + 3
        if event == 0 and (code > 0 or flags == 30):
            bump += 3
    posts = beats + 1
    if event == 0:
        return [*head, actions + beats + 3, 33 + beats * 8, posts, code, bump, posts, 0]
    return [
        *head,
        actions + 3,
        31,
        0,
        -502,
        bump,
        posts if event == 4 else 0,
        posts if event == 1 else 0,
    ]


def model_rows(program):
    yield from native_cases()
    graph = json.loads(program)["graph"]
    visited = set()
    count = 0
    for fn, vs in routes():
        for pc, target in itertools.pairwise(vs):
            require(target in graph[fn][pc][1], "path edge")
        require(graph[fn][vs[-1]][1] == [], "return edge")
        visited.update((fn, i) for i in vs)
        count += len(vs)
        yield [fn, *vs]
    normal = {
        (fn, i)
        for fn, row in enumerate(graph)
        for i, (op, _) in enumerate(row)
        if op != "invalid"
    }
    require(visited == normal and len(visited) == 67 and count == 920, "block coverage")
    for args in itertools.product(
        range(4), (0, 1, 5, 6), (0, 5, 8, 11, 12, 16, 29, 30), range(5)
    ):
        yield call(*args)
    yield [128, 64, 64, 0, 0, 0, 1, 1, 63, 63, 8]
    yield [198, 1]


def compare(paths, live, program):
    require(len(paths.splitlines()) == 791, "probe count")
    require(len(live.splitlines()) == 129, "runtime count")
    require(
        live == b"".join(encode(x) + b"\n" for x in native_cases()), "runtime mismatch"
    )
    require(
        paths == b"".join(encode(x) + b"\n" for x in model_rows(program)),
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
    compare(data["paths.jsonl"], data["live.jsonl"], data["program.json"])


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "HttpWatch." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.guests",
        "HttpWatch.Witness.accepted HttpWatch.inherited SourceShim.inherited HttpHost.sound HttpHost.sufficient HttpHost.origin HttpHost.confidential",
    )
    connected(
        "Witness.result",
        "HttpWatch.sound HttpWatch.guest HttpWatch.accepts HttpWatch.visible HttpHost.exact_result HttpWatch.final_block HttpWatch.Listing.exact",
    )
    connected(
        "visible",
        "HttpWatch.fail_closed HttpWatch.run_result HttpWatch.completed HttpWatch.agrees HttpHost.admitted",
    )
    connected(
        "completed",
        "HttpWatch.final_message HttpWatch.mail_order HttpWatch.Listing.terminal HttpWatch.Listing.exact HttpWatch.transcript HttpWatch.sender",
    )
    connected(
        "run_result",
        "HttpWatch.invariant HttpWatch.next_state HttpWatch.active HttpWatch.rotated HttpWatch.fifo",
    )
    connected(
        "guarded",
        "HttpWatch.cut HttpWatch.attempts HttpHost.granted HttpHost.prefix_safe HttpHost.empty_tail HttpWatch.windows",
    )
    connected(
        "history",
        "HttpWatch.reachable HttpWatch.distinct HttpWatch.balance HttpWatch.lifecycle HttpWatch.no_change",
    )
    connected("refused", "HttpWatch.retired HttpWatch.rotated")
    connected(
        "all_prefixes",
        "HttpWatch.initial_segment HttpWatch.reachable HttpWatch.all_steps HttpWatch.balance HttpWatch.change",
    )
    connected("immutable", "HttpWatch.stable")
    connected("decided", "HttpWatch.no_more")
    connected(
        "required",
        "HttpWatch.queued HttpWatch.progress HttpWatch.drain HttpWatch.produce HttpHost.required HttpHost.success",
    )
    connected("success", "HttpHost.success HttpWatch.sound")
    connected("timeout_view", "HttpHost.detached HttpWatch.sound")
    connected("paired", "HttpWatch.inherited HttpWatch.guest HttpHost.confidential")
    connected("denied", "HttpHost.refused")
    connected("compared", "HttpWatch.compare HttpWatch.sound")
    connected("Listing.tight", "HttpWatch.Listing.walk HttpWatch.Listing.graph")
