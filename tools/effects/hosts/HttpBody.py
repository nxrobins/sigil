"""Offline HttpBody witness generation and cross-checks."""

import itertools
import json
import re

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "f323feccd35ddd9e2f2ef9745529d14ec1af037d0c0a0cbf89e9a540b6f3aa6a",
    "Evidence.lean": "8c099d4ba6dd526276c0c958d17267f3be44b25c2970401400363d22fd8cb62b",
    "http-body-closures.jsonl": "1f37b6eae93db343d79c68a926021aa8cf4996867270381c184a82651f8c870c",
    "http-body-dependencies.jsonl": "323310971eaa18d61d846ad03d504b1db3892586e10eda2d5b2171f8a05c3b5f",
    "http-body-statements.jsonl": "f32fc7b3e1c65fd3a92f2a765da405148b7841c5e8068bc7d74e4120893cfc87",
    "live.jsonl": "3d9d07dc3c30470334f90be3eda2ca96b21efcecf27d802759b1c170ce794dcb",
    "paths.jsonl": "6ee3f89b97b1efe61d3574222377b0e361c3836c3c33ef341262d1f0dd2f0baa",
    "program.json": "2328f70c3572b8b0f9e6bd60ce0eea59b2aa77beed5db1a9cf6c9ac523f73bcc",
}

LOGS = {
    "audit.log": b"Audited 1521 theorems and 18909 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_http_body [planted, propext, Quot.sound]\n",
    "controls.log": b"368 Rust calls, 2240 bounded examples, 240 guest schedules, 29 refusals, 48 graph changes and 3 binding edits matched\n",
}


def extract(raw):
    src = raw.decode()
    (bound,) = re.findall(r"^const MAX_HTTP_BODY_BYTES: [^;]+;", src, re.M)
    (fn,) = re.findall(r"^fn read_http_body\(.*?^\}", src, re.S | re.M)
    return (bound + "\n" + fn + "\n").encode()


def render(graph):
    rows = ["[" + ",".join(map(str, row)) + "]" for row in graph]
    return (
        "[\n  "
        + ",\n  ".join(",".join(rows[i : i + 10]) for i in range(0, len(rows), 10))
        + "]"
    )


def literal(data):
    program = json.loads(data["program.json"])
    return f"""import HttpBody.Controls

namespace HttpBody.Witness

def subject : Package := ⟨HttpExchange.Witness.subject,
  {render(program["graph"])},{program["cap"]}⟩

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same

theorem guests : HttpHost.Meets (HttpWatch.images subject.parent.parent) ∧
    HttpHost.Required (HttpWatch.images subject.parent.parent) ∧
    HttpHost.PrivateView (HttpWatch.images subject.parent.parent) ∧
    HttpHost.Origin (HttpWatch.images subject.parent.parent) :=
  HttpExchange.Witness.guests

theorem result {{p g k i ptr n v r a abort fmt xs vs ws rs t view}}
    (ok : verify subject p g (HttpHost.call k i ptr n) v r a abort fmt xs vs ws rs = some (t,view)) :
    vs.getLast? = some 38 ∧
    (HttpHost.invoke ((HttpWatch.images subject.parent.parent).image k) k i ptr n p g v
      (a.schedule t) r).map HttpHost.Receipt.visible = some view :=
  HttpExchange.Witness.result (verified.mp ok).2.2

end HttpBody.Witness
""".encode()


RUN = b"import Evidence\n#eval HttpBody.Controls.controls HttpBody.Witness.subject\n"


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_http_body : HttpBody.linked HttpBody.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HttpBody.Witness.accepted then `false_http_body else n
  let statements""",
        )
        .replace(b'"http-body-', b'"negative-')
    )


def native(work):
    runs = []
    for feats in (["solver"], ["solver", "trace"]):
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
        library(table, "sigil_runtime", set([*feats, "default"]))
        ureq = library(table, "ureq")
        binary = work / ("probe-" + "-".join(feats))
        build = [
            "rustc",
            "--edition=2024",
            "-O",
            "-Dwarnings",
            "-L",
            f"dependency={CLI.parent / 'deps'}",
            "--extern",
            f"ureq={ureq}",
            work / "probe.rs",
            "-o",
            binary,
        ]
        require(not command(build), "probe compile")
        runs.append(command([binary], work))
    require(runs[0] == runs[1], "probe drift")
    return runs[0]


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "HTTP projection")
    data = {"program.json": program, "live.jsonl": native(work)}
    data["Evidence.lean"] = literal(data)
    return data


CAP = 5 * 1024 * 1024


def native_cases():
    for n in [
        0,
        1,
        2,
        3,
        17,
        32,
        33,
        255,
        8192,
        CAP - 1,
        CAP,
        CAP + 1,
        CAP + 2,
        CAP + 8193,
    ]:
        for stride, fail, mode in itertools.product(
            (1, 7, 8191, 2 * (CAP + 1)), range(2), range(4)
        ):
            if n > 8192 and stride < 8191:
                continue
            retry = int(mode > 0 and [0, 0, n // 2, n][mode] < CAP + 1)
            if n > CAP:
                result = [CAP + 1, retry, 0, 0, -413]
            elif fail:
                result = [n, retry, 0, 1, -502]
            else:
                result = [n, retry, 1, 0, n]
            yield [n, stride, fail, mode, *result]


def small_cases(graph):
    first = list(range(6))
    tails = {
        -1: [],
        -502: [6, 7, 8, 11, 23, 15, 16, 17, 24],
        -413: [6, 7, 8, 10, 12, 13, 15, 16, 17, 24],
        0: [6, 7, 8, 10, 12, 14, 17, 24],
    }
    edges = set()
    for cap, n, stop, mode in itertools.product(
        range(10), range(14), range(4), range(4)
    ):
        count = min(n, cap + 1)
        code = -413 if n > cap else [n, -502, -502, -1][stop]
        retries = 2 if mode and [0, 0, n // 2, n][mode] <= cap else 0
        calls = count + retries + int(code != -1)
        blocks = first + tails[min(0, code)]
        for pc, target in itertools.pairwise(blocks):
            require(target in graph[pc], "reader graph")
            edges.add((pc, target))
        yield [cap, n, stop, mode, count, calls, code, *blocks]
    normal = {pc for pc, row in enumerate(graph) if row}
    require(
        len(graph) == 24
        and len(normal) == 18
        and len(edges) == 20
        and edges
        == {(i, j) for i in normal for j in graph[i] if j in normal or j == 24},
        "reader coverage",
    )


def guests():
    for k in range(4):
        bump = [22, 24, 40, 40][k]
        for redirects, kind, mode in itertools.product(
            (0, 1, 5) if k < 2 else (0,), range(5), range(6)
        ):
            desc = [k, redirects, kind, mode]
            if mode == 5:
                yield [*desc, 0, 0, -502, bump, 0, 0]
                continue
            hops = redirects + 1
            body = [] if kind == 1 else [255, 0, 1]
            read = body[:1] if mode == 3 else body
            arrived = mode in (0, 4) and kind != 4
            delivered = arrived and kind <= 1
            result = (
                (-500 if mode == 4 else bump * 2**32 + len(body)) if delivered else -502
            )
            after = bump + len(body) if delivered else bump
            length = 6 if mode == 3 or kind == 4 else 15 if kind > 1 else 14
            yield [
                *desc,
                hops,
                hops + int(arrived),
                result,
                after,
                length,
                len(read),
                *read,
            ]


def model_rows(program):
    projection = json.loads(program)
    require(projection["cap"] == CAP, "wrong limit")
    yield from native_cases()
    yield from small_cases(projection["graph"])
    yield from guests()
    yield [29, 48, 3]


def compare(paths, live, program):
    require(len(paths.splitlines()) == 2849, "probe count")
    require(len(live.splitlines()) == 368, "runtime count")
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
        reached = audit.closure(graph, "HttpBody." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.guests",
        "HttpExchange.Witness.guests HttpHost.confidential HttpHost.origin HttpHost.sufficient",
    )
    connected("Witness.accepted", "HttpBody.exact_package HttpExchange.exact_bundle")
    connected(
        "Witness.result",
        "HttpBody.verified HttpExchange.Witness.result HttpWatch.guest HttpHost.exact_result",
    )
    connected(
        "sound",
        "HttpBody.verified HttpBody.Listing.compiled HttpBody.exact_bytes HttpBody.response HttpBody.worker_end HttpBody.authorized HttpBody.Origin.origin HttpBody.Origin.split_tasks HttpExchange.sound HttpExchange.destination HttpHost.observed",
    )
    connected(
        "prefix_safe",
        "HttpBody.every_prefix HttpBody.ledger HttpBody.Listing.growth HttpBody.Origin.origin HttpExchange.every_cut",
    )
    connected(
        "delivered",
        "HttpBody.delivery_trace HttpBody.nonnegative HttpBody.Post.chronological HttpBody.Post.enqueued HttpBody.Post.live_posts HttpBody.must_close HttpBody.successful_post HttpBody.provenance HttpBody.closed HttpBody.terminal HttpHost.success HttpHost.delivery HttpBody.authorized",
    )
    connected(
        "errors",
        "HttpBody.sound HttpBody.closed HttpBody.terminal HttpBody.Origin.origin",
    )
    connected(
        "required",
        "HttpBody.constructive HttpBody.observed_work HttpBody.erased_pulls HttpBody.schedule HttpBody.Recover.independent HttpBody.Recover.result HttpBody.Recover.bounded HttpExchange.required HttpWatch.progress",
    )
    connected("timely_success", "HttpBody.delivered HttpBody.sound HttpHost.success")
    connected(
        "continuation",
        "HttpBody.Listing.growth HttpBody.ledger HttpExchange.Prefix.afterReply HttpWatch.immutable",
    )
    connected("refused", "HttpExchange.blocked HttpWatch.fail_closed")
    connected("paired", "HttpExchange.paired HttpHost.confidential")
    connected("compared", "HttpBody.sound HttpWatch.compare")
