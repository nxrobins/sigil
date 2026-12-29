"""Offline ReadHelpers witness generation and cross-checks."""

import itertools
import json
from pathlib import Path

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

PINS = {
    "Bad.lean": "d0a91a0f444ca27904e4cb92ce3571d79d48f54d53fb687d7035756ef08aa027",
    "Evidence.lean": "ef666c3a51cececd49cfcb1c0b84efaf85d15b0c5958ed388973b6654262758b",
    "helpers-closures.jsonl": "b45a39d0d3389a90db6c7b65d627533a5e1745ec614bb54e80441b7af626e625",
    "helpers-dependencies.jsonl": "a76c9134b515c8ca227663c207e6593c904ec453bf6fa4a1e545c2474c242ea1",
    "helpers-statements.jsonl": "8467dd29fdd7bdba8b284b560bc854acadc3f6369ee8aa1fdc32aea54ebfddd2",
    "live.jsonl": "63df8d334eceeee2f130241742f5dfa0cbdd7f2ab143240b52b642d24daf6d59",
    "paths.jsonl": "b6f17ccfea46fa7cbc75b09a93647052c19fbd10ccee51cdbe120f9cdc88d359",
    "program.json": "f0632e53e7f6dcb9d2ba8708c804871c99f75c466104952507e39adf202385f7",
}

LOGS = {
    "audit.log": b"Audited 241 theorems and 5951 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_helper [planted, propext]\n",
    "controls.log": b"66239 Wasmtime calls and 16 model-only cases matched across 14 routes, 89 omissions refused\n",
    "fixture.log": b"89 normal MIR blocks, seven functions, two error mappings and four limits matched\n",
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


PAGE = 65536

WORD = 1 << 32


def signed(w, p, n):
    if n < 0:
        return [0, -400, 10, 0]
    if p < 0:
        return [0, -400, 11, 1]
    if n > PAGE:
        return [0, -413, 12, 2]
    if p + n > 2 * PAGE:
        return [0, -400, 19, 3]
    part = w.to_bytes(4, "little")[p : p + n].ljust(n, b"\0")
    try:
        require(part.decode("utf8").encode("utf8") == part, "encoding")
    except UnicodeDecodeError:
        return [0, -400, 20, 4]
    return [0, n, 20, 4]


def storage(cap, p, n, grow, update, copy):
    k = p + n
    if k >= WORD:
        return [1, -500, 1, p, 21, 0]
    if k > cap:
        return [1, -500, 1, p, 33, 1]
    pages = max(1, (k + PAGE - 1) // PAGE)
    if pages > 1 and not grow:
        return [1, -500, 1, p, 38, 2]
    more = 9 * int(pages > 1)
    if not update:
        return [1, -500, pages, p, 33 + more, 3 + int(pages > 1)]
    if not copy:
        return [1, -500, pages, k, 37 + more, 5 + int(pages > 1)]
    return [1, (p << 32) + n, pages, k, 39 + more, 7 + int(pages > 1)]


def probes():
    for x in range(65536):
        yield signed(x, 0, 2)
    for p in (-2147483648, -1, 0, 1, 131071, 131072, 2147483647):
        for n in (-2147483648, -1, 0, 1, 2, 4, 65536, 65537, 2147483647):
            yield signed(0x80989FF0, p, n)
    for maximum, cap, mutable, p, n in itertools.product(
        (1, 3),
        (65536, 131071, 131072, 196608),
        (False, True),
        (0, 1027, 65535, 65536, WORD - 1),
        (0, 1, 2, 64509, 64510, 65536, 65537, 131072),
    ):
        pages = (p + n + PAGE - 1) // PAGE
        yield storage(
            cap, p, n, pages <= maximum and pages * PAGE <= cap, mutable, True
        )
    for n in (1, 65536):
        for flags in itertools.product((False, True), repeat=3):
            yield storage(1 << 24, 1027, n, *flags)


def compare(model, live):
    cases = model.splitlines()
    measured = live.splitlines()
    require(len(cases) == 66255 and len(measured) == 66239, "probe count")
    routes = set()
    for i, (want, raw) in enumerate(zip(probes(), cases, strict=True)):
        routes.add((want[0], want[-1]))
        require(encode(want) == raw, "model mismatch")
        if i < len(measured):
            require(encode(want[:-2]) == measured[i], "runtime mismatch")
    require(len(routes) == 14, "route coverage")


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

    return (
        """import ReadHelpers.Controls
import ReadRuntime.Witness

namespace ReadHelpers.Evidence
open CsvRead ReadRuntime
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def captured : Subject :=
  ⟨ReadRuntime.Evidence.captured,
   %s,
   %s⟩

theorem limits : (%s : List Nat) = [pathLimit,fileLimit,memoryLimit,page] := by decide +kernel

theorem graphs : captured.input = Input.graph ∧ captured.output = Output.graph := by decide +kernel

theorem accepted : accepts captured = true := by
  have pass : ReadRuntime.check captured.reader = true := ReadRuntime.Evidence.accepted
  simp [accepts,pass,graphs]

theorem contract : ReadRuntime.Meets captured.reader ∧
    ∀ r h m b, assess captured r h m b = verify captured.reader r h m b :=
  ⟨ReadRuntime.Evidence.contract,same accepted⟩

theorem change {s} (different : s ≠ captured) (r h m b) : assess s r h m b = none :=
  mismatch (fun eq => different (eq.trans (exact_subject.mp accepted).symm)) r h m b

theorem outcome {h r m b} (stable : Stable (h.world r) r) (ys) :
    (∃ hist obs, assess captured r h m b = some (.ran hist obs (.ok ys))) ↔
      Placed h.arena r m ∧ b < 18446744073709551616 ∧
        ∃ xs, Delivered r (h.world r) xs ∧ xs.length < b ∧ ys = header xs := by
  rw [result stable,and_iff_right (exact_subject.mp accepted)]

theorem possible :
    (∃ hist obs, assess captured Sample.request Cases.basic Sample.memory 7 =
      some (.ran hist obs (.ok [97,44,98]))) ∧
    (∃ hist obs, assess captured Sample.request Cases.basic Sample.memory 6 =
      some (.ran hist obs .fuel)) := by
  simp only [contract.2]
  exact ReadRuntime.Evidence.possible

theorem wrong : accepts {captured with reader := {captured.reader with
    guest := CsvRead.Evidence.altered}} = false := by
  have reject : ReadRuntime.check {captured.reader with guest := CsvRead.Evidence.altered} =
    false := ReadRuntime.Evidence.wrong
  simp [accepts,reject]

end ReadHelpers.Evidence
""".replace("%s", program(record["input"]), 1)
        .replace("%s", program(record["output"]), 1)
        .replace("%s", str(record["limits"]), 1)
        .encode()
    )


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_helper : ReadHelpers.accepts {ReadHelpers.canonical with input := []} = true :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `ReadHelpers.Evidence.contract then `false_helper else n
  let statements""",
        )
        .replace(b'"helpers-', b'"negative-')
    )


RUN = b"import Evidence\n#eval ReadHelpers.Controls.controls ReadHelpers.Evidence.captured\n"


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "wrong helper graph")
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
    compare(data["paths.jsonl"], data["live.jsonl"])


def produce(work, inputs):
    data = exercise(work)
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "ReadHelpers.Evidence." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "contract",
        """
      ReadHelpers.Evidence.graphs ReadHelpers.Evidence.accepted ReadHelpers.same
      ReadHelpers.Input.refines ReadHelpers.Input.complete ReadHelpers.Input.endCheck ReadHelpers.Input.mapped
      ReadHelpers.Output.refines ReadHelpers.Output.dispatch ReadHelpers.Output.complete
      ReadHelpers.Output.checked ReadHelpers.Output.ceiling ReadHelpers.Output.committed
      ReadHelpers.simulation ReadHelpers.preserved ReadHelpers.replaced
      ReadRuntime.Evidence.contract ReadRuntime.stability_iff ReadRuntime.destination CsvRead.Evidence.original
    """,
    )
    connected(
        "outcome", "ReadHelpers.result ReadHelpers.same_host ReadRuntime.answer_iff"
    )
    connected("possible", "ReadHelpers.Evidence.contract ReadRuntime.Evidence.possible")
    connected("wrong", "ReadRuntime.Evidence.wrong")
    connected("change", "ReadHelpers.exact_subject ReadHelpers.mismatch")
