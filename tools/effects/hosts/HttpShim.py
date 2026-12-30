"""Offline HttpShim witness generation and cross-checks."""

import itertools
import json

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "4d43daa73694920b301e5dd530d539646a762cf3b34cc319be0fee86927298f9",
    "Evidence.lean": "58de248d33e39d79934e2fccad3ea3810894f4ab92112d99f0b6362bd5dd8384",
    "http-shim-closures.jsonl": "f2dc45558fc2d1f0c6fe38ecbe11f48d442f0704566de2c2c537eca8d9f86aed",
    "http-shim-dependencies.jsonl": "09f255893288f7780b0b0956f54166831f9d1f11758df1b6460d9e90d0e2bf8f",
    "http-shim-statements.jsonl": "88d4868a165957b7053ed970f98855fcc5b42542f282e521093bac82bf1ce241",
    "live.jsonl": "72550d68f1ea09d59e3bed76b1fbae0381f83cdfc8e1ec582925616f29506df1",
    "paths.jsonl": "8f6be12fe18b904bd346b188db2b227cc92d30f29533fd0ed81ed6aedfd4f224",
    "program.json": "99d3ed8033b3484d086210504beaf376c416ad83c981818e26db1f7bd8d8f20f",
}

LOGS = {
    "audit.log": b"Audited 1601 theorems and 19337 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_http_shim [planted, propext, Quot.sound]\n",
    "controls.log": b"432 Rust wrapper calls, 252 fixed guest comparisons, 113 control edges, 232 graph edits and 4 binding edits matched\n",
}


def render(graph):
    rows = ["[" + ",".join(map(str, row)) + "]" for row in graph]
    return (
        "[\n  "
        + ",\n  ".join(",".join(rows[i : i + 10]) for i in range(0, len(rows), 10))
        + "]"
    )


def literal(data):
    program = json.loads(data["program.json"])
    return f"""import HttpShim.Controls

namespace HttpShim.Witness

def subject : Package := ⟨HttpBody.Witness.subject,
  {render(program["runner"])},{render(program["graph"])},{program["limits"]}⟩

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same

theorem guests : HttpHost.Meets (images subject) ∧
    HttpHost.Required (images subject) ∧
    HttpHost.PrivateView (images subject) ∧
    HttpHost.Origin (images subject) :=
  HttpBody.Witness.guests

theorem result {{p g k i ptr n v r fmt h outer inner t view}}
    (ok : verify subject p g (HttpHost.call k i ptr n) v r fmt h outer inner = some (t,view)) :
    (HttpHost.invoke ((images subject).image k) k i ptr n p g v
      (h.schedule t) r).map HttpHost.Receipt.visible = some view :=
  guest ok

end HttpShim.Witness
""".encode()


RUN = b"import Evidence\n#eval HttpShim.Controls.controls HttpShim.Witness.subject\n"


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_http_shim : HttpShim.linked HttpShim.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HttpShim.Witness.accepted then `false_http_shim else n
  let statements""",
        )
        .replace(b'"http-shim-', b'"negative-')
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
        runtime = library(table, "sigil_runtime", set([*feats, "default"]))
        url = library(table, "url")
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
            f"url={url}",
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


def fields(f):
    # Independent oracle over the closed fixture set. Values are all invented.
    if f in (26, 32, 33):
        return []
    if f == 28:
        return [("key", "a:b"), ("key", "two"), ("", "")]
    if f == 34:
        return [("{{secret:tag}}", "v")]
    return [
        (
            "x",
            {22: "{{secret:tag", 23: "{{secret:none}}", 29: "{{secret:tag}}" * 2}.get(
                f, "{{secret:tag}}"
            ),
        )
    ]


def sample(k, f, mode):
    n = {6: 1, 7: 15, 8: 8}.get(f, 22)
    blob = {
        20: 1,
        21: 3,
        22: 14,
        23: 17,
        26: 5,
        27: 15,
        28: len(" \u3000key :  \u00a0a:b\r\nkey:two\n :\n".encode()),
        29: 30,
        32: 8192,
        33: 0,
        34: 16,
    }.get(f, 16)
    bump = n + 2 + blob
    outer = [0, 1, 2, 5, 6, 13, 8, 14]
    path = [0, 1, 2 if k else 3, 4, 5, 6]

    def stop(code, tail):
        return [k, f, mode, -code, bump, 0], outer, path + tail

    if f == 1:
        return [k, f, mode, -500, bump, 0], [0, 1, 3, 4, 7, 8, 14], []
    if 2 <= f <= 6:
        return stop(413 if f == 4 else 400, [9, 75, 102])
    path.extend([8, 10, 11, 12, 13])
    if f in (7, 8, 9) or (f == 10 and k != 0) or (f == 11 and k == 0):
        return stop(400 if f < 9 else 403, [15, 95, 74, 75, 102])
    path.extend([14, 16, 17, 18])
    if k and 12 <= f <= 15:
        return stop(413 if f == 14 else 400, [20, 96, 73, 85, 74, 75, 102])
    path.extend([19, 21])
    drop = [83, 82, 72, 84, 73, 85, 74, 75, 102]
    pairs = []
    if k >= 2:
        path.extend([23 if k == 2 else 22, 24])
        if f in (17, 18):
            return stop(431, [25, *drop])
        path.extend([26, 27, 28])
        if f in (16, 19, 20):
            return stop(400, [30, 97, *drop])
        pairs = fields(f)
        if k == 3:
            path.extend([29, 32, 33, 34, 35, 36, 37, 38])
            if 22 <= f <= 25:
                return stop([400, 403, 403, 500][f - 22], [40, 98, 71, *drop])
            path.extend([39, 41])
            if f == 31:
                pairs = [("x", "data"), ("more", "z")]
            else:
                value = {30: "{{secret:no}}"}.get(f, "test")
                pairs = [
                    (
                        a.replace("{{secret:tag}}", value),
                        b.replace("{{secret:tag}}", value),
                    )
                    for a, b in pairs
                ]
        else:
            if f == 34:
                pairs = [("{{secret", "tag}}:v")]
            path.extend([29, 31, 33])
        path.extend([43, 44, 45, 46, 47, 48, 49])
        bad = f in (21, 27) or (k == 3 and f == 35)
        size = {21: 0, 27: 2, 35: 1}[f] if bad else len(pairs)
        path.extend([50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 100, 49] * size)
        if bad:
            return stop(400, [50, 51, 53, 54, 55, 57, 99, 71, *drop])
        path.extend([50, 52])
    path.extend([62, 63, 64, 65])
    if mode == 1:
        path.extend([67, 101, 83, 72, 73, 74, 75, 102])
    else:
        path.extend([66, 68, 69, 70, 75, 102])
    row = [
        k,
        f,
        mode,
        [bump * 2**32 + 3, -502, -500][mode],
        bump + 3 * (mode != 1),
        int(mode != 1),
        int(k != 0),
        len(pairs),
    ]
    for pair in pairs:
        for value in pair:
            row.extend([len(value.encode()), *value.encode()])
    return row, outer, path


def samples():
    for k, f, m in itertools.product(range(4), range(36), range(3)):
        yield sample(k, f, m)


def model_rows(program):
    proj = json.loads(program)
    visited = [set(), set()]
    for row, o, i in samples():
        for j, (xs, key) in enumerate([(o, "runner"), (i, "graph")]):
            for a, b in itertools.pairwise(xs):
                require(b in proj[key][a], "edge")
                visited[j].add((a, b))
        yield row
        yield o
        yield i
    for edges, key, impossible in zip(
        visited, ["runner", "graph"], [12, 7], strict=True
    ):
        want = {(a, b) for a, xs in enumerate(proj[key]) for b in xs if b != impossible}
        require(edges == want, "coverage")
    yield [28, 204, 4]


def compare(paths, live, program):
    require(len(paths.splitlines()) == 1297, "probe count")
    require(len(live.splitlines()) == 432, "runtime count")
    require(
        live == b"".join(json.dumps(row).encode() + b"\n" for row, _, _ in samples()),
        "runtime mismatch",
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
        reached = audit.closure(graph, "HttpShim." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.guests",
        "HttpBody.Witness.guests HttpHost.confidential HttpHost.origin HttpHost.sufficient",
    )
    connected("Witness.accepted", "HttpShim.exact_package HttpBody.exact_package")
    connected(
        "Witness.result",
        "HttpShim.guest HttpShim.verified HttpShim.visible HttpBody.sound HttpHost.exact_result",
    )
    connected(
        "sound",
        "HttpShim.verified HttpShim.visible HttpShim.fetch_iff HttpShim.Listing.touches HttpShim.Listing.compiled HttpShim.Listing.caller HttpShim.Listing.cycle HttpShim.agrees HttpShim.rows_match",
    )
    connected(
        "guarded",
        "HttpShim.expansion HttpShim.authorized HttpShim.denied HttpShim.Listing.early HttpShim.Listing.selection HttpHost.validated",
    )
    connected(
        "local_result",
        "HttpShim.error_code HttpShim.scan_code HttpShim.bounds HttpShim.local_only",
    )
    connected("no_effect", "HttpShim.sound HttpHost.refused HttpBody.sound")
    connected("refusal", "HttpShim.complete HttpShim.local_only HttpShim.sound")
    connected(
        "delivered",
        "HttpBody.delivered HttpBody.Post.chronological HttpBody.Origin.origin HttpShim.sound HttpHost.success HttpHost.granted",
    )
    connected(
        "required",
        "HttpBody.required HttpBody.constructive HttpExchange.required HttpWatch.progress",
    )
    connected(
        "continuation",
        "HttpBody.continuation HttpExchange.Prefix.afterReply HttpWatch.immutable",
    )
    connected("copy_fault", "HttpHost.failed_copy HttpShim.sound")
    connected("paired", "HttpShim.sound HttpHost.coupled")
    connected(
        "Packet.used_names",
        "HttpShim.Secret.stable_names HttpShim.Packet.invariant HttpShim.Packet.loop_count",
    )
    connected(
        "Packet.later_grants",
        "HttpShim.Secret.stable_request HttpShim.Secret.append_first",
    )
    connected(
        "Secret.abort_status",
        "HttpShim.Secret.scan_status HttpHost.serve HttpHost.reject",
    )
    connected("published_once", "HttpShim.pending HttpShim.verified")
    connected("compared", "HttpShim.sound HttpWatch.compare")
