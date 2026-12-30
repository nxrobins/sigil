"""Offline ReadStartup witness generation and cross-checks."""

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
    "Bad.lean": "a88bc4887ad053ce7cd0efc492515249d8992dddbf9413c74580e28b77fb19f6",
    "Evidence.lean": "fcd8fc59b28c677f92b0573ea38474c13404e335a167286d8d6d118f307cc0d6",
    "live.jsonl": "1515ff0107d93d3ee61daaecbe6b9593ce35d96a029e162c74b8560046808448",
    "paths.jsonl": "83a762ad3c70f2af15a747ce4a7bd1b7f38b4cfdabcc1615f19215008d8379c5",
    "program.json": "727ce3318d7f81f34fe9acb7032a02081c925ab5ef812c64414057c05810097b",
    "startup-closures.jsonl": "3e1fbafbe3108b93081571efbbfd3f46f9590086e683141f8f33e7f0feaa355b",
    "startup-dependencies.jsonl": "6219ad1cbf91fff2b1059cc800aa75b44b419c8a9ab2b19edc7037ef7ab8ea2a",
    "startup-statements.jsonl": "8c51984bcdcc6f04a2e62d5f2cb79e403bc5556812f404a6fdaba47ef3c070d0",
}

LOGS = {
    "audit.log": b"Audited 288 theorems and 6901 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_startup [planted, propext]\n",
    "controls.log": b"24902 model rows, 326 Wasmtime observations matched, 76 omissions refused\n",
    "fixture.log": b"94 startup PCs, canonical entry, both parameters and 36 callback slots matched\n",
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
        if name not in ("wasmtime", "wat", "sigil_runtime"):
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
    require(selected == [CLI] and len(libs) == 3, "missing Rust probe dependencies")
    args = [
        "rustc",
        "--edition=2024",
        "-O",
        "-Dwarnings",
        "-Adead_code",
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


def rows(record):
    for memory, bump, p, n in itertools.product(
        range(3),
        range(3),
        (-2147483648, -1, 0, 1024, 2147483647),
        (-2147483648, -1, 0, 1, 3),
    ):
        active = memory == bump == 2
        reply = -400 if min(p, n) < 0 else -403 if p != 1024 else (p << 32) | n
        yield [1, reply if active else -500, int(active)]
    for count in (1, 256, 257):
        for data in (b"", b"\n", b"\r", b",\n", b"A\x00\xff\rB", b"a,b\nx\n"):
            for b in (0, 1, len(data), len(data) + 1, 10):
                if count > 256:
                    yield [2, 3, 0]
                elif b <= len(data):
                    yield [2, 801, b]
                else:
                    yield [
                        2,
                        0,
                        len(data) + 1,
                        *re.split(rb"[\r\n]", data, maxsplit=1)[0],
                    ]
    cap = 1 << 24
    for n in (
        1,
        64511,
        64512,
        64513,
        65535,
        65536,
        65537,
        16776192,
        16776193,
        16777216,
        16777217,
    ):
        yield [3, 8 if n > cap else 10 if n + 1024 > cap else 13]

    def trace(checks):
        pcs = []
        for j, (_, body, fail) in enumerate(record["gates"]):
            pcs.extend(body)
            if not checks[j]:
                return [4, j, *pcs, *fail]
        return [4, 13, *pcs, *record["call"]]

    for mask in range(8192):
        yield trace([mask & (1 << i) for i in range(13)])
    for n in (0, 64512, 64513, 16776192, 16776193, 16777216, 16777217, 4294967296):
        for mask in range(2048):
            bits = [mask & (1 << i) for i in range(11)]
            can_set = n + 1024 <= cap and (n + 1024 <= 65536 or bits[8])
            yield trace(
                [
                    *bits[:3],
                    True,
                    *bits[3:7],
                    n <= cap,
                    n < 1 << 32,
                    can_set and bits[9],
                    bits[10],
                    bits[7],
                ]
            )


def compare(program, model, live):
    cases = model.splitlines()
    measured = live.splitlines()
    require(len(cases) == 24902 and len(measured) == 326, "probe count")
    for i, (expected, line) in enumerate(
        zip(rows(json.loads(program)), cases, strict=True)
    ):
        require(encode(expected) == line, "model mismatch")
        if i < len(measured):
            require(line == measured[i], "runtime mismatch")


def literal(data):
    record = json.loads(data["program.json"])

    def term(op):
        label, *args = op
        last = ""
        if label == "branch" and len(args) == 3:
            last = f" (some {args.pop()})"
        return "." + label + "".join(f" {v}" for v in args) + last

    def program(group):
        return (
            "["
            + ",\n".join(
                "[" + ",".join(f"({term(op)},{term(edge)})" for op, edge in proc) + "]"
                for proc in group
            )
            + "]"
        )

    gates = (
        "["
        + ",\n".join(
            f"⟨.{label},{body},{failure}⟩" for label, body, failure in record["gates"]
        )
        + "]"
    )
    return (
        """import ReadStartup.Controls
import ReadStartup.Security
import ReadHelpers.Witness

namespace ReadStartup.Evidence
open CsvRead ReadRuntime
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def captured : Subject :=
  ⟨ReadHelpers.Evidence.captured,
   {},
   {},{},{},
   {}⟩

theorem graphs : captured.gates = program ∧ captured.call = entryBlocks ∧
    captured.lookup = canonicalPath ∧ captured.parameters = [parameterPath 0,parameterPath 1] ∧
    captured.shim = Callback.graph := by decide +kernel

theorem grant_limit (c count n) :
    test c count n .grants = decide (count ≤ {}) := by rfl

theorem accepted : accepts captured = true := by
  have pass : ReadHelpers.accepts captured.previous = true := ReadHelpers.Evidence.accepted
  simp [accepts,pass,graphs]

theorem contract : Meets captured.previous.reader ∧
    captured.previous.reader.guest.second = layout .csv ∧
    (∀ c count n, test c count n .grants = decide (count ≤ 256)) ∧
    (∀ c r, 78 ∈ (startup c r).blocks ↔ Ready c r) ∧
    ∀ c r h b, r.category = true → b < 18446744073709551616 → Ready c r →
      launch captured c r h b = (verify captured.previous.reader r (connected h c.writes r)
        (prepared c.writes r).memory b).map Result.guest := by
  have image : captured.previous.reader.guest = CsvRead.image .csv := by rw [exact.mp accepted]; rfl
  exact ⟨ReadHelpers.Evidence.contract.1,by rw [image]; exact (declared .csv).1,grant_limit,call_iff,
    fun _ _ _ _ cat budget good => link accepted cat budget good _⟩

theorem change {{s}} (different : s ≠ captured) (c r h b) :
    launch s c r h b = none :=
  mismatch (fun eq => different (eq.trans (exact.mp accepted).symm)) c r h b

theorem outcome {{c : Config}} {{r h b}}
    (stable : Stable ((connected h c.writes r).world r) r) (ys) :
    (∃ hist obs, launch captured c r h b = some (.guest (.ran hist obs (.ok ys)))) ↔
      Ready c r ∧ b < 18446744073709551616 ∧
        ∃ xs, Delivered r ((connected h c.writes r).world r) xs ∧
          xs.length < b ∧ ys = header xs := by
  rw [result stable,and_iff_right (exact.mp accepted)]

theorem possible :
    (∃ hist obs, launch captured {{}} Sample.request Cases.basic 7 =
      some (.guest (.ran hist obs (.ok [97,44,98])))) ∧
    (∃ hist obs, launch captured {{}} Sample.request Cases.basic 6 =
      some (.guest (.ran hist obs .fuel))) :=
  ReadStartup.possible accepted

theorem wrong : accepts {{captured with previous := {{captured.previous with
    reader := {{captured.previous.reader with guest := CsvRead.Evidence.altered}}}}}} = false := by
  have reject : ReadHelpers.accepts {{captured.previous with reader :=
    {{captured.previous.reader with guest := CsvRead.Evidence.altered}}}} = false := ReadHelpers.Evidence.wrong
  simp [accepts,reject]

end ReadStartup.Evidence
""".format(
            gates,
            record["call"],
            record["lookup"],
            record["parameters"],
            program(record["shim"]),
            record["grants"],
        )
    ).encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_startup : ReadStartup.accepts {ReadStartup.canonical with gates := []} = true :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `ReadStartup.Evidence.contract then `false_startup else n
  let statements""",
        )
        .replace(b'"startup-', b'"negative-')
    )


RUN = b"import Evidence\n#eval ReadStartup.Controls.controls ReadStartup.Evidence.captured\n"


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "wrong startup graph")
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
        reached = audit.closure(graph, "ReadStartup.Evidence." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "contract",
        """
        ReadStartup.Evidence.graphs ReadStartup.Evidence.grant_limit ReadStartup.Evidence.accepted ReadStartup.link ReadStartup.call_iff
        ReadStartup.iff_ready ReadStartup.placed ReadStartup.applied ReadStartup.declared
        ReadStartup.sent ReadStartup.typed ReadStartup.Callback.complete ReadStartup.no_call
        ReadHelpers.Evidence.contract ReadHelpers.same_host ReadHelpers.Output.refines
        ReadRuntime.Evidence.contract ReadRuntime.stability_iff ReadRuntime.destination CsvRead.Evidence.original
    """,
    )
    connected(
        "outcome",
        "ReadStartup.result ReadStartup.prerequisites ReadStartup.stopped ReadRuntime.answer_iff",
    )
    connected(
        "possible",
        "ReadStartup.service ReadRuntime.required ReadRuntime.Cases.delivery",
    )
    connected("wrong", "ReadHelpers.Evidence.wrong")
    connected("change", "ReadStartup.exact ReadStartup.mismatch")
