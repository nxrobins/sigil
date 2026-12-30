"""Offline HostOperations witness generation and cross-checks."""

import itertools
import json
import sys
from pathlib import Path

from baseline import require

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts import ReadDisclosure
from hosts.common import CLI, DEMO, command

PINS = {
    "Bad.lean": "a88758287ee2e1b8cc24ffbcc76926e8f4751b3d0b582e45fb3e0daa7310bf55",
    "Evidence.lean": "fb6ad03f669e35b29d967d1b93b22a63a5f8aff4ad1f67835ad9effb24792346",
    "operations-closures.jsonl": "ed6e655f05364eb4cc73d34a1ccbb3a98cad94b510cbe9577103e1a274ed9a10",
    "operations-dependencies.jsonl": "71ac480cf163635fa402fc34d7b67fd8eaaa78538add43c033fa47322db770ad",
    "operations-statements.jsonl": "33ea29709ec09d91d05eb1ed38174218e462998164dd2ada7bafe55fa801758e",
    "paths.jsonl": "abec91c4a2cfb09844b69e01c3d1173d9e508c4b97e56cfff9344f31f9ed65f6",
    "uses.bin": "d2d3d2b29c35de2df4e56094ab2c75e9936d92b373e659ac809dc9f06e174c10",
}

LOGS = {
    "audit.log": b"Audited 985 theorems and 14351 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_operation [planted, propext, Quot.sound]\n",
    "controls.log": b"69 binding checks, 108 disclosure checks and 2288 stream decisions matched across 176 sessions\n",
    "fixture.log": b"tools/task036_csv_header.sigil  |  Alloc, FFI, FsIO, Unsafe\nNo grant                R816   FsIO\nUnrelated directory     R803   403\nInput directory         OK     id,name,qty\nExtra network grant     R816   NetIO\nParent directory        OK     id,name,qty\n",
}


def exercise(work):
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
    wanted = {"sigil_runtime", "sigil_abi"}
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
    probe = work / "probe"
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
        not command([*args, work / "probe.rs", "-o", probe]),
        "unexpected build output",
    )
    return {
        "uses.bin": command([probe], work),
        "fixture.log": command([sys.executable, "-ISB", DEMO]),
    }


def literal(data):
    return (
        """import HostOperations.Controls

namespace HostOperations.Witness
open ReadDisclosure

def subject : Package :=
  ⟨HostEffects.Evidence.held,ReadDisclosure.Witness.subject,[{}]⟩

theorem accepted : bound subject = true := by
  exact (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
    ⟨HostEffects.Evidence.accepted,ReadDisclosure.Witness.extracted⟩,by decide +kernel⟩

theorem exact_package (b) : Linked b ↔ b = subject :=
  ⟨fun ok => unique ok (linked.mp accepted),by rintro rfl; exact linked.mp accepted⟩

theorem mismatch {{b}} (ne : b ≠ subject) (q x i l engine p es ys) :
    compareRead b q x i = none ∧ verify b q x i l engine p es ys = false := by
  have no := refused (q:=q) (x:=x) (.inl (mt (exact_package b).mp ne)) i
  exact ⟨no,by simp [verify,delivered,no]⟩

theorem no_policy (x i l engine p es ys) :
    compareRead subject {{}} x i = none ∧ verify subject {{}} x i l engine p es ys = false := by
  have absent (b : Package) (z : Filter) (j : Input) : delivered b {{}} z j = none := by
    simp [delivered,default_closed]
  exact ⟨default_closed ..,by rw [verify,absent]⟩

theorem contract {{i v}} (ok : Valid subject.program i v) :
    i.run subject.program =
      (CsvRead.replay subject.joint.csv i.request (world i v) (memory i) i.budget).map
        ReadStartup.Result.guest ∧
    HostEffects.Failures subject.joint i.request (world i v) (memory i) i.budget ∧
    ∀ j, j <+: (i.exit v).journal →
      CsvRead.Safe i.request (world i v) (ReadRuntime.visible j) ∧
      (∀ u ∈ footprint j, u.permitted = true ∧ u ≠ .change) ∧
      (Blocked i → (∀ u ∈ footprint j, u ∈ metadata) ∧
        ReadStartup.empty.apply (ReadStartup.attempts i.config i.request ++ j) =
          ReadStartup.prepared i.config.writes i.request ∧ i.signal v = .failure .forbidden) := by
  obtain ⟨eq,failures⟩ := refinement (linked.mp accepted) ok
  exact ⟨eq,failures,fun j cut => ⟨(ok.guarantees .disabled j cut).1,
    all_steps j,fun no => denied ok no cut⟩⟩

theorem compare {{q x i l engine p es ys}}
    (pass : verify subject q x i l engine p es ys = true) :
    ∃ v bytes, Run subject q x i v ∧ Origin i v bytes ∧
      HostEffects.CheckedTrace subject.joint l engine p bytes es ys ∧
      HostEffects.Observed subject.joint i.request (world i v) (memory i) i.budget bytes ∧
      compareRead subject q x i = some ⟨.ok (CsvRead.header ys) (bytes.length+1),[]⟩ := by
  obtain ⟨v,bytes,run,ok,t⟩ := verified.mp pass
  obtain ⟨answer,read⟩ := header run ok
  refine ⟨v,bytes,run,ok,t,read,?_⟩
  rw [t.exactOutput,HostEffects.header_through]; exact answer

end HostOperations.Witness
""".format(",".join(map(str, data["uses.bin"])))
    ).encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_operation : HostOperations.bound HostOperations.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HostOperations.Witness.contract then `false_operation else n
  let statements""",
        )
        .replace(b'"operations-', b'"negative-')
    )


RUN = b"import Evidence\n#eval HostOperations.Controls.controls HostOperations.Witness.subject\n"


def expected():
    closed = [None, None, False]
    success = [[[0, [], 4], []], [13, 10, 255], True]
    yield success
    for _ in range(5 + 63):
        yield closed
    for choice, mode in itertools.product(range(6), range(3)):
        if choice != 1 and (choice != 5 or mode):
            yield from [closed] * 6
            continue
        yield success
        yield [
            [ReadDisclosure.error(403), ReadDisclosure.DENIAL if mode == 2 else []],
            None,
            False,
        ]
        yield [[ReadDisclosure.error(404), []], None, False]
        yield [[[1, 3, "tool exhausted fuel budget after 3 units"], []], None, False]
        yield closed
        yield closed
    words = [
        list(w)
        for n in range(4)
        for w in itertools.product((10, 13, 65, 255), repeat=n)
    ]
    words.extend([[65, 66, 67, 68, 10], [65, 66, 10, 67, 68], [0, 13, 10, 255]])
    for xs in words:
        header = xs[: next((j for j, x in enumerate(xs) if x in (10, 13)), len(xs))]
        line = xs[: xs.index(10) + 1] if 10 in xs else xs
        for q in (0, 3):
            n = q + 1
            read = xs[: ((len(line) + n - 1) // n) * n]
            yield [
                xs,
                q,
                [[0, header, len(xs) + 1], []],
                read,
                line,
                [
                    True,
                    True,
                    True,
                    True,
                    header == line,
                    False,
                    not line,
                    10 in line,
                    False,
                    False,
                    False,
                    False,
                    False,
                ],
            ]


def compare(paths):
    rows = list(expected())
    require(len(rows) == 353 and len(paths.splitlines()) == len(rows), "probe count")
    for line, row in zip(paths.splitlines(), rows, strict=True):
        require(
            line == json.dumps(row, separators=(",", ":")).encode(), "model mismatch"
        )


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
    compare(data["paths.jsonl"])


def produce(work, inputs):
    data = exercise(work)
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "HostOperations." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.accepted",
        "HostEffects.Evidence.accepted ReadDisclosure.Witness.extracted HostOperations.table",
    )
    connected(
        "Witness.contract",
        """HostOperations.refinement HostOperations.setup HostOperations.linked
    HostOperations.all_steps HostOperations.denied HostOperations.restricted
    HostEffects.sound HostEffects.failures CsvRead.exact ReadStartup.placed
    ReadDisclosure.Valid.agree ReadProvider.agreement ReadDisclosure.Valid.guarantees
    ReadDisclosure.protected_cut ReadDisclosure.denial_iff ReadStartup.deny""",
    )
    connected(
        "at_use",
        "ReadProvider.authorized HostOperations.restricted ReadProvider.only_mediation",
    )
    connected(
        "on_handle",
        "ReadProvider.bound_handle HostOperations.declared ReadProvider.before_reply",
    )
    connected(
        "Witness.compare",
        """HostOperations.verified HostOperations.header HostOperations.source HostOperations.read_iff
    ReadDisclosure.permissions ReadDisclosure.checked ReadDisclosure.reveal ReadDisclosure.data_iff
    ReadProvider.delivery HostEffects.observation HostEffects.trace_iff HostEffects.header_through""",
    )
    connected(
        "required",
        "HostOperations.verified ReadProvider.delivery HostEffects.required_trace HostEffects.Comparison",
    )
    connected("Witness.no_policy", "ReadDisclosure.pending")
    connected(
        "Witness.mismatch",
        "HostOperations.refused HostOperations.unique HostEffects.unique",
    )
    connected("reject", "HostEffects.trace_iff")
