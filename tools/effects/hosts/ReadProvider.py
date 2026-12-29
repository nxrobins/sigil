"""Offline ReadProvider witness generation and cross-checks."""

import itertools
import json
import re
from pathlib import Path

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

PINS = {
    "Bad.lean": "b048c6d54eb08722d9c49347dad2b7e2ae7ac9d01e600413b576c4af3dfd9968",
    "Evidence.lean": "74af6cd8527644fcc88a7b7004fa040ac17ce7c20c3cdf4ef98440cc7702a528",
    "live.jsonl": "15734aaf7013029b86ffef3628cbe4f85462b7c0c2a34303c7112acd53b1f5ab",
    "paths.jsonl": "b30e654d058dddc7d830898574db6ee448ff7462a1e93b9d3a0f0633989263ce",
    "program.json": "813c5dfdf598d353480743cf7bd935c1589a8230240650d790cf14b52f1cabe7",
    "provider-closures.jsonl": "f99593d3a9799296e0948b1d892ad6eb71fe54daefb65c16c904f96a439c6f29",
    "provider-dependencies.jsonl": "2c880883047dc8b886ef082d0ff92141b3c532108ea2c01c7f807f71344deb94",
    "provider-statements.jsonl": "fa8d34896f5c782a708f8841363e897de7202021d1e2740477638eb0b06e3fb1",
}

LOGS = {
    "audit.log": b"Audited 361 theorems and 7445 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_provider [planted, propext]\n",
    "controls.log": b"75635 model rows checked, 32969 Rust observations matched including 448 guest calls\n",
    "fixture.log": b"14 provider sites and 4 helper listings matched the startup subject\n",
}


def native(work):
    log = command(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--release",
            "--quiet",
            "-p",
            "sigil",
            "--bin",
            "sigil",
            "--features",
            "solver",
            "--message-format=json",
        ]
    )
    libs = {}
    selected = []
    for obj in map(json.loads, log.splitlines()):
        if obj["reason"] != "compiler-artifact":
            continue
        name = obj["target"]["name"]
        if name == "sigil":
            selected.append(Path(obj["executable"]))
        if name not in ("sigil_runtime",):
            continue
        matches = [Path(p) for p in obj["filenames"] if p.endswith(".rlib")]
        require(
            len(matches) == 1
            and matches[0].parent == CLI.parent / "deps"
            and name not in libs,
            "unexpected dependency selection",
        )
        if name == "sigil_runtime":
            require(
                set(obj["features"]) == {"default", "solver"}
                and obj["profile"]["opt_level"] == "3",
                "runtime settings",
            )
        libs[name] = matches[0]
    require(selected == [CLI] and len(libs) == 1, "missing Rust probe dependencies")
    args = [
        "rustc",
        "--edition=2024",
        "-O",
        "-Dwarnings",
        "-L",
        f"dependency={CLI.parent / 'deps'}",
    ]
    for k, v in sorted(libs.items()):
        args += ["--extern", f"{k}={v}"]
    require(
        not command([*args, work / "probe.rs", "-o", work / "probe"]),
        "unexpected Rust output",
    )
    return command([work / "probe"], work)


def words(letters, largest):
    for n in range(largest + 1):
        yield from itertools.product(letters, repeat=n)


def phase(trace):
    # Independent finite controls over a two byte snapshot.
    data = b"AB"
    cursor = 0
    state = 0
    for code in trace:
        if state == 0 and code in (1, 2):
            state = 1 if code == 1 else 4
        elif state == 0 and code == 10:
            state = 5
        elif state in (1, 4) and code in (4, 5, 6, 7, 8, 9):
            if code == 4:
                state = 0
            elif code == 9:
                state = 5
            elif code == 5:
                if cursor != 2:
                    return [3, -1]
                state = 6
            else:
                part = (b"A", b"AB", b"B")[code - 6]
                if len(part) > state or not data.startswith(part, cursor):
                    return [3, -1]
                cursor += len(part)
                state = 0
        elif state in (5, 6) and code == 11:
            state += 2
        else:
            return [3, -1]
    return [3, state, *data[:cursor]]


def rows():
    paths = list(words((b"a", b"aa", b"b", b"\xff", b".a"), 2))
    for p, x, y in itertools.product(paths, repeat=3):
        yield [0, 1 if p[: len(x)] == x else 2 if p[: len(y)] == y else 0]
    for chunks in words((b"A", b"\n\0", b"\r\xff,", b""), 5):
        for ok in (0, 1):
            yield [1, ok, len(chunks) + 1, *b"".join(chunks)]
    for granted in (True, False, True, True):
        for name in ("a/b", "a/./b", "a//b", "a/missing"):
            for data in (
                b"",
                b"\n",
                b"\r",
                b"a,b\nx\n",
                b"\0,\r\xff",
                b"\xff\0",
                b"\1\2\3",
            ):
                for budget in (0, len(data), len(data) + 1, 10):
                    if name == "a/missing":
                        yield [2, -404, 0]
                    elif not granted:
                        yield [2, -403, 0]
                    elif budget <= len(data):
                        yield [2, 801, budget]
                    else:
                        yield [
                            2,
                            0,
                            len(data) + 1,
                            *re.split(rb"[\r\n]", data, maxsplit=1)[0],
                        ]
    for trace in words(range(14), 4):
        yield phase(trace)
    for changes in words(range(6), 3):
        touched = any(i < 4 for i in changes)
        # A failed open has no object or handle. A held handle requires
        # an untouched trail, the right key and a closed read.
        for status in (0, -1 if touched else 1, -1, -1 if touched else 2, -1):
            yield [4, status]


def compare(program, model, live):
    require(sha(program) == PINS["program.json"], "wrong provider sites")
    cases = model.splitlines()
    measured = live.splitlines()
    require(len(cases) == 75635 and len(measured) == 32969, "probe count")
    for i, (expected, line) in enumerate(zip(rows(), cases, strict=True)):
        require(encode(expected) == line, "model mismatch")
        if i < len(measured):
            require(line == measured[i], "runtime mismatch")


SITES = [4, 9, 11, 12, 13, 14, 22, 51, 52, 53, 54, 55, 56, 57]


def literal(data):
    record = json.loads(data["program.json"])

    def listing(rows):
        return "[" + ",\n".join(f"({pc},{json.dumps(body)})" for pc, body in rows) + "]"

    return (
        """import ReadProvider.Controls
import ReadProvider.Failures
import ReadStartup.Witness

namespace ReadProvider.Witness
open CsvRead ReadRuntime
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def subject := ReadStartup.Evidence.captured
def calls : Listing := {}
def boundary : List Listing := {}

def linked (s : ReadStartup.Subject) : Prop :=
  calls = s.previous.reader.raw.filter (fun row => ({} : List Nat).contains row.1) ∧
  boundary = (s.previous.reader.boundary.drop 2).take 4

theorem extracted : linked subject := by
  unfold linked
  decide +kernel

theorem accepted : ReadStartup.accepts subject = true := ReadStartup.Evidence.accepted

theorem contract : linked subject ∧ Meets subject.previous.reader ∧
    ∀ f c r b e v, observe f c r b e = some v →
    ∀ a, Stable ((v.host a).world r) r ∧
    (rootsOK r = true → r.category = true → b < 18446744073709551616 →
      ReadStartup.Ready c r →
      assess subject f c r a b e =
        (invoke .csv r ((v.host (pageState c r a)).world r)
          (ReadStartup.prepared c.writes r).memory b).map ReadStartup.Result.guest) :=
  ⟨extracted,ReadStartup.Evidence.contract.1,fun _ _ _ _ _ _ seen a =>
    ⟨stable seen a,fun roots cat budget good => agreement accepted roots cat budget good seen a⟩⟩

theorem outcome (f c r a b e ys) :
    (∃ hist obs, assess subject f c r a b e = some (.guest (.ran hist obs (.ok ys)))) ↔
      rootsOK r = true ∧ ∃ v xs, observe f c r b e = some v ∧ CanDeliver f c r a b e v xs ∧
        xs.length < b ∧ ys = header xs := by
  rw [result,and_iff_right (ReadStartup.exact.mp accepted)]

theorem change {{s}} (diff : s ≠ subject) (f c r a b e) :
    assess s f c r a b e = none :=
  mismatch (fun eq => diff (eq.trans (ReadStartup.exact.mp accepted).symm)) f c r a b e

theorem possible :
    (∃ hist obs, assess subject Example.files {{}} Sample.request Cases.basic.arena 7
      (fixture "a/b" Sample.obj.path Example.handle Example.parts) =
        some (.guest (.ran hist obs (.ok [97,44,98])))) ∧
    (∃ hist obs, assess subject Example.files {{}} Sample.request Cases.basic.arena 6
      (fixture "a/b" Sample.obj.path Example.handle Example.parts) =
        some (.guest (.ran hist obs .fuel))) :=
  Example.possible accepted

theorem wrong (f c r a b e) :
    assess {{subject with previous := {{subject.previous with reader :=
      {{subject.previous.reader with guest := CsvRead.Evidence.altered}}}}}} f c r a b e = none := by
  unfold assess subject
  rw [show ReadStartup.accepts _ = false from ReadStartup.Evidence.wrong]
  rfl

end ReadProvider.Witness
""".format(
            listing(record["calls"]),
            "[" + ",\n".join(map(listing, record["boundary"])) + "]",
            SITES,
        )
    ).encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_provider : ReadStartup.accepts {ReadStartup.canonical with gates := []} = true :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `ReadProvider.Witness.contract then `false_provider else n
  let statements""",
        )
        .replace(b'"provider-', b'"negative-')
    )


RUN = b"import Evidence\n#eval ReadProvider.Controls.controls ReadProvider.Witness.subject\n"


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "wrong provider sites")
    return {
        "program.json": program,
        "live.jsonl": native(work),
        "fixture.log": LOGS["fixture.log"],
    }


def validate(inputs, data):
    require(data.keys() == PINS.keys() | LOGS.keys(), "outputs")
    for k, pin in PINS.items():
        require(sha(data[k]) == pin, "unexpected " + k)
    for k, log in LOGS.items():
        require(data[k] == log, "unexpected " + k)
    require(
        literal(data) == data["Evidence.lean"]
        and negative(inputs["Audit.lean"]) == data["Bad.lean"],
        "witness drift",
    )
    compare(data["program.json"], data["paths.jsonl"], data["live.jsonl"])


def produce(work, inputs):
    data = exercise(work)
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "ReadProvider." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.contract",
        """
      ReadProvider.Witness.extracted ReadProvider.Witness.accepted
      ReadProvider.agreement ReadProvider.stable ReadProvider.identified
      ReadProvider.protected_prefix ReadProvider.congruent ReadProvider.untouched
      ReadProvider.matches_iff ReadProvider.grants ReadProvider.IO.transition
      ReadProvider.IO.result ReadStartup.Evidence.contract ReadStartup.agreement
      ReadHelpers.Evidence.contract ReadRuntime.Evidence.contract CsvRead.Evidence.original
    """,
    )
    connected(
        "Witness.outcome",
        "ReadProvider.result ReadProvider.delivery ReadProvider.authentic ReadStartup.result",
    )
    connected(
        "Witness.possible",
        "ReadProvider.progressing ReadProvider.service ReadProvider.render ReadProvider.IO.complete ReadProvider.IO.transfers",
    )
    connected("Witness.wrong", "ReadStartup.Evidence.wrong")
    connected("Witness.change", "ReadProvider.mismatch")
    connected(
        "bound_handle",
        "ReadProvider.ancestor ReadProvider.chosen ReadProvider.authorized ReadProvider.before_reply ReadProvider.IO.cut ReadProvider.IO.healthy",
    )
    connected("Failures.partial_read", "ReadProvider.interrupted CsvRead.interrupted")
