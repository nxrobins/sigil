"""Offline HttpExchange witness generation and cross-checks."""

import itertools
import json
import re

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "18e1397589a33f941b7f7a234073fc51008f0f86eeee1bfe5533629eeacc316e",
    "Evidence.lean": "7cb531af9ec82bb7745c9ccdc051e6b69336a6bc3ee3b21438459875aec99d83",
    "http-exchange-closures.jsonl": "9cfca652fc8316a3899d0c94656d4e5bea77cdc0de654c770c7928fe28952ac8",
    "http-exchange-dependencies.jsonl": "02f62616fc30efd59b01f5d553d3b52aa770720bb57a0bd3fa6e7a85e79bc5e3",
    "http-exchange-statements.jsonl": "91d04b021b3e18448f84e3e65a12744ef6ecd36c3e868936b132e5e00d0e53d0",
    "live.jsonl": "95c93a2106be84f384b0a8e5fda3b0f3056b5ffc3fb83a2ceb8e7e59c1541731",
    "paths.jsonl": "14888d91f53d83c2dadd10da2dfb8d84360f3e48d023de7e14e6d9ebc687e137",
    "program.json": "c91b7c661db2217ba905e3228b0b4e5e17b9307d6cc100fcbcdcf4f1c62f3bc5",
}

LOGS = {
    "audit.log": b"Audited 1450 theorems and 18070 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_http_exchange [planted, propext, Quot.sound]\n",
    "controls.log": b"2882 Rust calls, 208841 blocks, 1960 guest schedules, 32 transfer refusals, 210 graph changes, one parent and five disclosure checks matched\n",
}


def extract(raw):
    src = raw.decode()
    (bound,) = re.findall(r"^const MAX_HTTP_REDIRECTS: [^;]+;", src, re.M)
    parts = [bound]
    for fn in (
        "parse_http_url",
        "validate_redirect_target",
        "redirect_method",
        "http_fetch",
    ):
        (body,) = re.findall(r"^fn " + fn + r"\(.*?^\}", src, re.S | re.M)
        parts.append(body)
    return ("\n".join(parts) + "\n").encode()


def render(graph):
    rows = ["[" + ",".join(map(str, row)) + "]" for row in graph]
    return (
        "[\n  "
        + ",\n  ".join(",".join(rows[i : i + 10]) for i in range(0, len(rows), 10))
        + "]"
    )


def literal(data):
    graph = json.loads(data["program.json"])["graph"]
    return f"""import HttpExchange.Controls

namespace HttpExchange.Witness

def subject : Bundle := ⟨HttpWatch.Witness.subject,
  {render(graph)}⟩

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_bundle.mpr same
theorem guests : HttpHost.Meets (HttpWatch.images subject.parent) ∧
    HttpHost.Required (HttpWatch.images subject.parent) ∧
    HttpHost.PrivateView (HttpWatch.images subject.parent) ∧
    HttpHost.Origin (HttpWatch.images subject.parent) :=
  HttpWatch.inherited (Bool.and_eq_true_iff.mp accepted).1

theorem result {{p g k i ptr n v r a abort fmt xs vs ws t view}}
    (ok : certify subject p g (HttpHost.call k i ptr n) v r a abort fmt xs vs ws = some (t,view)) :
    vs.getLast? = some 38 ∧
    (HttpHost.invoke ((HttpWatch.images subject.parent).image k) k i ptr n p g v (a.schedule t) r).map
      HttpHost.Receipt.visible = some view := by
  obtain ⟨_,_,_,_,inspected,_⟩ := accepts.mp ok
  exact ⟨(sound ok).2.1,(guest inspected).2.2⟩

end HttpExchange.Witness
""".encode()


RUN = b"import Evidence\n#eval HttpExchange.Controls.controls HttpExchange.Witness.subject\n"


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_http_exchange : HttpExchange.linked HttpExchange.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HttpExchange.Witness.accepted then `false_http_exchange else n
  let statements""",
        )
        .replace(b'"http-exchange-', b'"negative-')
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
        http = library(table, "http")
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
            f"http={http}",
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


def sample(kind, status, limit, flag):
    prefix = [kind, status, limit, flag]
    if flag == 11:
        return [*prefix, -403, 0], []
    path = list(range(7))
    dest = 1
    post = kind in (1, 2)
    fields = kind >= 2
    calls = []
    drop = [83, 84, 85, 86, 105]
    redirect = 0
    for i in range(6):
        calls.append(100 * dest + 10 * post + fields)
        path.extend([7, 9])
        if post:
            path.extend(
                [11, 21, 22, 23] + [24, 25, 27, 23] * (2 * fields) + [24, 26, 28, 29]
            )
        else:
            path.extend(
                [12, 13, 14, 15] + [16, 17, 19, 15] * (2 * fields) + [16, 18, 20]
            )
        path.extend([30, 31, 32])
        if i >= limit and flag == 10:
            path.extend([34, 102, *drop])
            code = -502
            break
        path.extend([33, 35, 36, 37])
        if i >= limit:
            code = -418 if flag == 14 else 200
            path.extend(([73, 74, 76, 82, 93] if code == -418 else [73, 75, 82]) + drop)
            break
        path.extend(range(38, 44))
        if flag in (4, 12):
            code = -502
            path.extend([45, 103, 82, 93, *drop])
            break
        path.extend([44, 46, 47])
        if fields:
            code = -403
            path.extend([49, 81, 82, 93, *drop])
            break
        path.extend([48, 50, 51, 52, 53, 54])
        effective = post and status not in (301, 302, 303)
        if (
            flag in (3, 5, 6, 9)
            or (flag == 1 and effective)
            or (flag == 2 and not effective)
        ):
            code = -502 if flag == 5 else -403
            path.extend([56, 104, 81, 82, 93, *drop])
            break
        path.extend([55, 57])
        if not post:
            path.extend([59, 61])
        elif effective:
            path.extend([60, 61, 62, 63, 65])
        else:
            path.extend([60, 61, 62, 64, 65, 66, 67, 68])
        post = effective
        dest = (
            3
            if flag == 7
            else 4
            if flag == 16
            else 1
            if flag == 15 or (flag == 17 and i % 2)
            else 2
        )
        path.extend([70, 71, 72, 77, 78, 6])
        redirect += 1
    else:
        path.extend([7, 10, 79, 80, 86, 105])
        code = -310
    return [*prefix, code, redirect, *calls], path


def samples():
    for m in range(3):
        for s, f in itertools.product(range(300, 400), range(4)):
            yield sample(m, s, 1, f)
        for s, n, f in itertools.product(
            (300, 301, 302, 303, 307, 308, 399), (0, 1, 2, 5, 6), range(4, 20)
        ):
            yield sample(m, s, n, f)
    yield sample(3, 307, 0, 0)
    yield sample(3, 307, 1, 0)


def native_cases():
    for row, _ in samples():
        yield row


def guest(k, status, n, flag, mode):
    prefix = [k, status, n, flag, mode]
    if flag == 11:
        return [*prefix, -1]
    packed = [22, 24, 40, 40][k]
    if mode == 3:
        return [*prefix, 0, 0, 0, 0, 0, -502, packed]
    if mode == 2:
        return [*prefix, 1, 0, 3, 1, 0, -502, packed]
    if mode == 4:
        return [*prefix, 1, 0, 0, 0, 0, -502, packed]
    if mode == 5:
        return [*prefix, 1, 1, 2, 1, 0, -502, packed]
    if mode == 6:
        return [*prefix, 1, 1, 0, 0, 1, -502, packed]
    row, _ = sample(min(k, 2), status, n, flag)
    code, hops, *calls = row[4:]
    count = len(calls)
    total = sum(5 if (x // 10) % 10 else 3 for x in calls)
    reads = hops + 1 + (code == 200)
    if mode == 1:
        reads, code = 0, -502
    if code == 200:
        code = packed * 2**32 + 3
        packed += 3
    return [*prefix, count, count, total, total, reads, code, packed]


def model_rows(program):
    graph = json.loads(program)["graph"]
    visited = set()
    transitions = set()
    total = 0
    for row, vs in samples():
        if vs:
            require(vs[0] == 0 and vs[-1] == 105, "path boundary")
            for i, j in itertools.pairwise(vs):
                require(j in graph[i], "path edge")
                visited.add(i)
                if j != 105:
                    transitions.add((i, j))
            total += len(vs) - 1
        yield row
        yield vs
    normal = {i for i, targets in enumerate(graph) if targets}
    edges = {(i, j) for i in normal for j in graph[i] if j in normal}
    require(
        len(graph) == 105
        and len(normal) == 88
        and visited == normal
        and transitions == edges
        and len(edges) == 102
        and total == 208841,
        "coverage",
    )
    for args in itertools.product(
        range(4), (301, 307), (0, 1, 2, 5, 6), (0, 1, 2, 3, 4, 11, 14), range(7)
    ):
        yield guest(*args)
    yield [32, 210, 1]


def compare(paths, live, program):
    require(len(paths.splitlines()) == 7725, "probe count")
    require(len(live.splitlines()) == 2882, "runtime count")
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
        reached = audit.closure(graph, "HttpExchange." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.guests",
        "HttpExchange.Witness.accepted HttpWatch.inherited HttpHost.sound HttpHost.sufficient HttpHost.origin HttpHost.confidential",
    )
    connected(
        "Witness.result",
        "HttpExchange.sound HttpExchange.guest HttpExchange.accepts HttpWatch.sound HttpWatch.guest HttpHost.exact_result",
    )
    connected(
        "sound",
        "HttpExchange.safe_trace HttpExchange.destination HttpExchange.Listing.audit HttpExchange.bounded HttpExchange.exact_bundle HttpWatch.final_block",
    )
    connected(
        "safe_trace",
        "HttpExchange.issued HttpExchange.consistent HttpExchange.blocked HttpWatch.fail_closed",
    )
    connected(
        "consistent",
        "HttpExchange.preserved HttpExchange.keep HttpExchange.extend HttpExchange.ledger HttpExchange.account HttpExchange.worker_log HttpWatch.invariant HttpWatch.active HttpWatch.transcript",
    )
    connected(
        "destination",
        "HttpExchange.at_use HttpExchange.position HttpHost.granted HttpHost.safe HttpHost.same_grant HttpHost.inherited_post HttpExchange.get_body HttpExchange.prepared_body HttpHost.single",
    )
    connected(
        "Listing.audit",
        "HttpExchange.Listing.walk_all HttpExchange.Listing.together HttpExchange.Listing.frame HttpExchange.Listing.begins HttpExchange.Listing.headers HttpExchange.Listing.ends HttpExchange.Listing.follow HttpExchange.previous HttpExchange.adjacent HttpExchange.link_iff HttpHost.retry HttpHost.redirected",
    )
    connected(
        "required",
        "HttpExchange.progress HttpExchange.route_possible HttpExchange.lifted HttpExchange.start HttpExchange.erased HttpWatch.required HttpWatch.progress HttpHost.required",
    )
    connected(
        "holds",
        "HttpExchange.every_cut HttpWatch.cut HttpExchange.split_scan HttpExchange.ledger HttpExchange.destination",
    )
    connected(
        "continuation",
        "HttpExchange.detached HttpExchange.after_return HttpExchange.after HttpWatch.immutable HttpWatch.attempts",
    )
    connected(
        "Prefix.afterReply",
        "HttpExchange.Prefix.pathGrowth HttpExchange.Prefix.locked HttpExchange.irreversible HttpExchange.detached",
    )
    connected("transmission", "HttpExchange.position HttpExchange.Flight.Valid")
    connected("deny", "HttpHost.refused")
    connected("successful", "HttpWatch.success HttpHost.success")
    connected("timeout", "HttpWatch.timeout_view HttpHost.detached")
    connected("paired", "HttpWatch.paired HttpHost.confidential")
    connected("compared", "HttpExchange.sound HttpWatch.compare")
