# ruff: noqa: RUF001 -- literal Lean disjunctions in the generated witness.
"""Offline SolverHost witness generation and cross-checks."""

import itertools
import json
from pathlib import Path

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "e2044a6a345496bf83902cab1fcdcf923a55f7b01ffa6fbd0e8e7ab93f849ba4",
    "Evidence.lean": "d70d39ec49e45df3359a91f385b097ce9313ce9492fd71a95dc935e2598443d5",
    "fixed.jsonl": "477b146e373b638201b798379f635388aabc7fd6d74297d978e17b100d537d6d",
    "image.bin": "3dab6afb0eaf2c47ddafa03a8fb4fb40461ef4c392601e364fec028ebfa11d89",
    "live.jsonl": "6090cb2cc7f4c36ce3c6e0666f1ec27b3cb3ebdac91abd68c9e10dc9213cfbdc",
    "paths.jsonl": "d007f7cdf7aaed6f5819cf21add3ca18aa386a209a01d1045e7be96ac7cee104",
    "program.json": "91057d12818f9dbf66011529fe134a342e4465924aaa8bfee1266131e6f707ba",
    "solver-closures.jsonl": "ffafea6c500e78bda3712dfb9a6e33e186c19b679d02f68d7103a390a2c3dbfa",
    "solver-dependencies.jsonl": "fb3ed49274f31535ddc879e6f4407583dfcf5c30dad38c7417a6d9b559d530a9",
    "solver-statements.jsonl": "e33697be3ad5f99e65249e1baa36d00c566dc913b9fa595ccc2e333cf652d1f9",
}

LOGS = {
    "audit.log": b"Audited 1797 theorems and 21389 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_solver [planted, propext, Quot.sound]\n",
    "controls.log": b"192 model and Rust comparisons, 132 fixed guest calls, 1920 certificate decisions, 768 trace filters, 6486 history edits, 174 graph edits, 9 binding and 6 startup controls matched\n",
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
    raw = data["image.bin"]
    require(len(raw) == 791, "guest size")

    def digits(blob):
        return "[" + ",".join(map(str, blob)) + "]"

    return f"""import SolverHost.Controls

namespace SolverHost.Witness

def subject : Package := ⟨DigestHost.Witness.subject,
  ⟨{digits(raw[:297])},{digits(raw[297:577])},{digits(raw[577:])},"tool__tool_main"⟩,
  ⟨{render(program["fuel"])},{render(program["auth"])},{render(program["entry"])},
   {render(program["text"])},{render(program["bridge"])},{render(program["core"])}⟩,
  {program["limits"]}⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same

theorem result {{c n o f e z}} (ok : verify subject c n o f e = some z) :
    invoke subject.image c n o = some (⟨c.input,z⟩,e.remaining) :=
  guest ok

theorem sound {{c n o f e z q cert}} (ok : certify subject c n o f e q cert = some z) :
    (z = 1 ∧ o = .sat ∧ CNF.Satisfiable q ∨ z = 0 ∧ o = .unsat ∧ ¬ CNF.Satisfiable q) ∧
    CNF.wire q = (c.input.memory.drop c.arg.ptr.toInt.toNat).take c.arg.len.toInt.toNat ∧
    c.grants ≠ 0 ∧ (CNF.wire q).length ≤ cap ∧
    invoke subject.image c n o = some (⟨c.input,z⟩,e.remaining) :=
  truth ok

theorem success {{c n o q cert}} (ready : Ready c n) (valid : Valid c (CNF.wire q))
    (ne : q ≠ []) (pass : CNF.accepts q o.code cert = true) (filter : Filter) :
    certify subject c n o filter (expected c n filter (.solve (CNF.wire q) o)) q cert =
      some o.code := by
  rw [same]
  exact required ready valid ne pass filter

end SolverHost.Witness
""".encode()


RUN = (
    b"import Evidence\n#eval SolverHost.Controls.controls SolverHost.Witness.subject\n"
)


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_solver : SolverHost.linked SolverHost.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `SolverHost.Witness.accepted then `false_solver else n
  let statements""",
        )
        .replace(b'"solver-', b'"negative-')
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
            work / "probe.rs",
            "-o",
            binary,
        ]
        require(not command(build), "probe compile")
        runs.append(command([binary], work))
    require(runs[0] == runs[1], "probe drift")
    return runs[0]


def capture(work):
    # Use Cargo's selected solver artifacts, never a glob over old builds.
    log = command(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--quiet",
            "--release",
            "-p",
            "sigil",
            "--bin",
            "sigil",
            "--features",
            "solver",
            "--message-format=json",
        ]
    )
    wanted = {"sigil_runtime", "sigil_compiler", "sigil_abi"}
    libs = {}
    built = []
    for entry in map(json.loads, log.splitlines()):
        if entry["reason"] != "compiler-artifact":
            continue
        name = entry["target"]["name"]
        if name == "sigil":
            built.append(Path(entry["executable"]))
        if name in wanted:
            if name != "sigil_abi":
                require("solver" in entry["features"], "solver disabled")
            paths = [Path(f) for f in entry["filenames"] if f.endswith(".rlib")]
            require(
                name not in libs
                and len(paths) == 1
                and paths[0].parent == CLI.parent / "deps",
                "unexpected Rust artifact",
            )
            libs[name] = paths[0]
    require(built == [CLI] and libs.keys() == wanted, "incomplete build")
    probe = work / "capture"
    args = [
        "rustc",
        "--edition=2024",
        "-Dwarnings",
        "-L",
        f"dependency={CLI.parent / 'deps'}",
    ]
    for key, path in sorted(libs.items()):
        args += ["--extern", f"{key}={path}"]
    require(
        not command([*args, work / "capture.rs", "-o", probe]),
        "unexpected build output",
    )
    image = command([probe], work)
    return image


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "solver projection")
    fixed = capture(work)
    data = {
        "program.json": program,
        "live.jsonl": native(work),
        "image.bin": fixed[:791],
        "fixed.jsonl": fixed[791:],
    }
    data["Evidence.lean"] = literal(data)
    return data


def fixed_rows():
    for j, g, n in itertools.product(range(11), [0, 1, 256, 257], [0, 1, 136]):
        z = (
            -1
            if g > 256
            else -2
            if n == 0
            else -403
            if not g
            else -400
            if j <= 3
            else -413
            if j == 10
            else 0
            if j in [5, 6]
            else 1
        )
        yield [j, g, n, z] + ([0] if z == 1 else [])


def installed(raw):
    require(len(raw.splitlines()) == 132, "guest count")
    require(
        raw == b"".join(json.dumps(row).encode() + b"\n" for row in fixed_rows()),
        "guest mismatch",
    )


def samples():
    parsed = {
        7: b"",
        8: b"(declare-const v0 Bool)\n(assert (or false v0 ))",
        9: b"(declare-const v0 Bool)\n(assert (or false v0 ))(assert (or false (not v0)))",
        10: b"\n(assert (or false))",
        11: b"(declare-const v0 Bool)(declare-const v1 Bool)\n(assert (or false v0  (not v1)))",
        12: bytes([206, 169]),
        15: b"\n",
    }
    for j, g, m in itertools.product(range(16), [0, 1, 256], range(4)):
        paid = [0, 1, 2, 3, 4, 6, 10, 11, 12, 13]
        auth = [0, 1, 2]
        entry = [0, 1, 2]
        text = []
        bridge = []
        core = []
        events = [1]
        count = 4
        z = -400
        query = b""
        if not g:
            z = -403
            entry.extend([4, 5, 6])
            events.append(2)
        elif j == 1:
            entry.extend([3, 7])
        elif j == 2:
            z = -413
            entry.extend([3, 8, 9])
        elif j == 0:
            z = -500
            entry.extend([3, 8, 10, 11, 13, 27])
            events.append(3)
            count = 5
        else:
            entry.extend([3, 8, 10, 11, 14, 15, 16, 17])
            events.append(3)
            if j != 3:
                events.append(4)
            count = 6
            if j in (3, 4, 5, 13, 14):
                entry.append(18)
                if j == 5:
                    text = [0, 1, 2, 3]
                    count = 8
            else:
                entry.extend([19, 20, 21])
                text = [0, 1, 2, 3]
                count = 9
                if j == 6:
                    entry.extend([22, 26])
                else:
                    query = parsed[j]
                    entry.extend([23, 24, 25])
                    bridge = [0, 1, 2]
                    z = [-400, -408, 0, 1][m]
                    core = list(range(10))
                    events.extend(range(5, 13))
                    if m == 0:
                        core.extend([10, 11, 23, 24, 25, 26])
                    else:
                        core.extend([12, 13, 14])
                        core.extend({1: [16, 34], 2: [17], 3: [18]}[m])
                        core.extend([19, 20, 21, 22])
                        events.append(13)
                    core.extend([27, 35])
                    events.extend([15, 16, 17, 18])
                    count += 12 + int(m != 0)
        entry.extend([28, 32])
        row = [j, g, m, z, len(events), *events, *query]
        certs = [-1] * 10
        if z == 1 and j in (8, 11):
            for ix in [1, 3] if j == 8 else [0, 1, 3]:
                certs[ix] = 1
        if z == 0 and j in (9, 10):
            certs[5 if j == 9 else 4] = 0
        yield row, [paid, auth, entry, text, bridge, core], certs, count


def model_rows(program):
    proj = json.loads(program)
    keys = ["fuel", "auth", "entry", "text", "bridge", "core"]
    visited = [set() for _ in keys]
    edits = 0
    for row, frames, certs, count in samples():
        for xs, key, edges in zip(frames, keys, visited, strict=True):
            for a, b in itertools.pairwise(xs):
                require(b in proj[key][a], "edge")
                edges.add((a, b))
        edits += 3 * count + 4
        yield row
        yield from frames
        yield certs
    unpaid = [0, 1, 2, 3, 4, 6, 8, 9, 12, 13]
    for a, b in itertools.pairwise(unpaid):
        require(b in proj["fuel"][a], "debit failure")
        visited[0].add((a, b))
    require(
        list(map(len, visited)) == [12, 2, 34, 3, 2, 31] and edits == 6486, "coverage"
    )
    yield [*(2 * len(proj[key]) for key in keys), 9, 6, edits]
    yield unpaid


def compare(paths, live, program):
    require(len(paths.splitlines()) == 1538, "probe count")
    require(len(live.splitlines()) == 192, "runtime count")
    require(
        live
        == b"".join(json.dumps(row).encode() + b"\n" for row, _, _, _ in samples()),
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
    installed(data["fixed.jsonl"])
    compare(data["paths.jsonl"], data["live.jsonl"], data["program.json"])


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "SolverHost." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.result",
        "SolverHost.guest SolverHost.entry SolverHost.verified DirectoryHost.stack FileWrite.returned",
    )
    connected("Witness.accepted", "SolverHost.exact_package DigestHost.exact_package")
    connected(
        "Witness.success",
        "SolverHost.required SolverHost.certified SolverHost.complete SolverHost.solves SolverHost.parse_iff SolverHost.mediation",
    )
    connected(
        "Witness.sound",
        "SolverHost.truth SolverHost.certified SolverHost.backend_result SolverHost.snapshot FileWrite.exact_copy SolverHost.CNF.sound SolverHost.CNF.refuted SolverHost.CNF.preserves SolverHost.CNF.consequence SolverHost.CNF.witness SolverHost.CNF.tested",
    )
    connected(
        "agree",
        "SolverHost.truth SolverHost.CNF.same_reply SolverHost.CNF.injective SolverHost.CNF.same_clauses SolverHost.CNF.same_literal SolverHost.CNF.bits_delimited SolverHost.CNF.consistent",
    )
    connected(
        "checked",
        "SolverHost.Listing.compiled SolverHost.Listing.pending SolverHost.Listing.no_reply SolverHost.Listing.projection",
    )
    connected("denial", "SolverHost.permission SolverHost.checked SolverHost.denied")
    connected("observed", "SolverHost.permission SolverHost.diagnostics")
    connected(
        "guaranteed",
        "SolverHost.complete SolverHost.guest SolverHost.diagnostics SolverHost.solves",
    )
    connected(
        "successful",
        "SolverHost.verdict SolverHost.negative SolverHost.fresh_byte SolverHost.bytes_one SolverHost.bytes_zero",
    )
    connected("ready_query", "SolverHost.installed FileWrite.input_copy")
    connected("refused", "SolverHost.truth SolverHost.verified")
