"""Offline HostEffects witness generation and cross-checks."""

import itertools
import json
import sys
from pathlib import Path

from baseline import require
from supervisor import encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, DEMO, command

PINS = {
    "Bad.lean": "1433f6fea37b88b89f0171cdf63b5b5d61e4388830cba6ae1ae810aa3b7478b3",
    "Evidence.lean": "03c0c5ccb0bb15ea3e7fe5240da92d61c02aece3a15e8e1e8a4a8b523125b320",
    "cases.jsonl": "ae581f4303842363307064351301080b40652bcc9f96f1c75b4768764468c7ab",
    "effects-closures.jsonl": "71b28f22e29411ca0c248658e9759300172a3360698f36ebd1105e713ed41128",
    "effects-dependencies.jsonl": "113714ef33cb214b33beff96c38993ff6e0c2c7171fde407af36cfabff573451",
    "effects-statements.jsonl": "d44616823c42fb65b9470eb46a154252b83b9aa368488b3fa60a1ed80e5dae3e",
    "profiles.bin": "81fda5eb16ff6683b8c676b9c68b7de80b4a347de8fd880a4a8d6c43f4d37bea",
}

LOGS = {
    "audit.log": b"Audited 623 theorems and 10804 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_effects [planted, propext, Classical.choice, Quot.sound]\n",
    "controls.log": b"156 file scenarios and 1872 stream results matched across both layouts and engines\n",
    "fixture.log": b"tools/task036_csv_header.sigil  |  Alloc, FFI, FsIO, Unsafe\nNo grant                R816   FsIO\nUnrelated directory     R803   403\nInput directory         OK     id,name,qty\nExtra network grant     R816   NetIO\nParent directory        OK     id,name,qty\n",
}


def literal(data):
    digits = "[" + ",".join(map(str, data["profiles.bin"])) + "]"
    return """import HostEffects.Controls
import CsvRead.Witness
import StreamLine.Witness
import FileWrite.Witness
import KeyValue.Witness
import HostSources.Witness
import HttpHost.Witness

namespace HostEffects.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def raw : Bytes := %s
def held : Bundle :=
  ⟨raw,CsvRead.Evidence.held,
    (fun | .normal => StreamLine.Evidence.line | .early => StreamLine.Evidence.advance),
    FileWrite.Evidence.captured,KeyValue.Evidence.captured,
    HostSources.Evidence.captured,HttpHost.Evidence.captured⟩

theorem canonical : raw = profiles := by decide +kernel

theorem accepted : check held = true := by
  refine valid.mpr ⟨canonical,CsvRead.Evidence.original,?_,FileWrite.Evidence.accepted,
    KeyValue.Evidence.accepted,HostSources.Evidence.accepted,HttpHost.Evidence.accepted⟩
  intro l
  cases l
  · exact ⟨rfl,StreamLine.Evidence.line_checked⟩
  · exact ⟨rfl,StreamLine.Evidence.advance_checked⟩

theorem contract : Model held := sound.mp accepted
theorem possible : Examples.Demonstrates held := Examples.concrete contract.checked

theorem exact_bundle (b) : Model b ↔ b = held := by
  constructor
  · exact fun h => unique h.checked contract.checked
  · rintro rfl
    exact contract

theorem mismatch {b} (ne : b ≠ held) :
    (∀ m name arity, lookup b m name arity = none) ∧
    ∀ l engine p xs es ys, verify b l engine p xs es ys = false :=
  no_fallback fun valid => ne (unique valid contract.checked)

theorem wrong : check {held with csv := CsvRead.Evidence.altered} = false := by
  exact Bool.eq_false_iff.mpr fun h =>
    CsvRead.Evidence.refused (CsvRead.sound.mp (valid.mp h).csv)

theorem omitted (l) : check {held with line := fun _ => StreamLine.Evidence.mutant l} = false := by
  exact Bool.eq_false_iff.mpr fun h => StreamLine.Evidence.rejected l ((sound.mp h).line l)

theorem altered :
    check {held with write := {held.write with entry := "other"}} = false ∧
    check {held with store := {held.store with writer := held.store.remover}} = false ∧
    check {held with sources := {held.sources with single := held.sources.double}} = false ∧
    check {held with http := {held.http with hdrs := held.http.secret}} = false := by
  refine ⟨Bool.eq_false_iff.mpr ?_,Bool.eq_false_iff.mpr ?_,
    Bool.eq_false_iff.mpr ?_,Bool.eq_false_iff.mpr ?_⟩
  · exact fun h => Bool.eq_false_iff.mp FileWrite.Evidence.altered.2.2 (valid.mp h).write
  · exact fun h => Bool.eq_false_iff.mp KeyValue.Evidence.altered.1 (valid.mp h).store
  · exact fun h => Bool.eq_false_iff.mp HostSources.Evidence.altered.1 (valid.mp h).sources
  · exact fun h => Bool.eq_false_iff.mp HttpHost.Evidence.altered.2.2.1 (valid.mp h).http

end HostEffects.Evidence
""".replace("%s", digits).encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_effects : HostEffects.Model {HostEffects.Evidence.held with declarations := []} :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HostEffects.Evidence.contract then `false_effects else n
  let statements""",
        )
        .replace(b'"effects-', b'"negative-')
    )


RUN = b"import Evidence\n#eval HostEffects.Controls.observations HostEffects.Evidence.held\n"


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
        not command([*args, work / "HostEffects/capture.rs", "-o", probe]),
        "unexpected build output",
    )
    image = command([probe], work)

    require(len(image) == 2753 and sha(image) == PINS["profiles.bin"], "profile suite")
    log = command([sys.executable, "-ISB", DEMO])
    require(log == LOGS["fixture.log"], "permission demo")
    return {"profiles.bin": image, "fixture.log": log}


def pack(xs):
    return [len(xs), *xs]


def expected_cases():
    # Output groups follow Controls.lean. First test the full suite and
    # sixteen invalid suites. Then test each installed import three ways.
    yield [1, 1, 1]
    for _ in range(16):
        yield [0, 0, 0]
    for i in range(15):
        yield [int(3 <= i < 14), 0, 0]
    for size in range(4):
        for word in itertools.product((0, 10, 13, 44, 255), repeat=size):
            xs = list(word)
            csv = xs[: next((j for j, x in enumerate(xs) if x in (10, 13)), size)]
            line = xs[: xs.index(10) + 1] if 10 in xs else xs
            # Preserve the sign as well as the magnitude of every status.
            short = [1, 500] if len(line) > 1 else [0, 0]
            yield (
                pack(xs)
                + pack(csv)
                + [0, 0]
                + pack(csv)
                + short
                + pack(line[:1])
                + [1, 403, 1, 42]
            )
            for q in (0, 1, 3):
                n = q + 1
                end = ((len(line) + n - 1) // n) * n
                got = xs[:end]
                row = [*pack(xs), q, *pack(csv), *pack(line), *pack(got)]
                # An unobserved suffix is unconstrained only after LF.
                yield [
                    *row,
                    1,
                    0,
                    int(not line),
                    int(csv == line),
                    int(10 in line),
                    0,
                    0,
                    0,
                    0,
                ]
                for _ in range(3):
                    yield [*row, 1]


def sessions(raw):
    rows = raw.splitlines()
    require(len(rows) == 2060, "case coverage")
    for actual, expected in zip(rows, expected_cases(), strict=True):
        require(actual == encode(expected), "observation differs")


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
    sessions(data["cases.jsonl"])


def produce(work, inputs):
    data = exercise(work)
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "HostEffects.Evidence." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "contract",
        """
      HostEffects.Evidence.canonical HostEffects.sound HostEffects.laws
      HostEffects.lookup_complete HostEffects.compare_runs HostEffects.failures
      HostEffects.mediated HostEffects.required_trace HostEffects.write_failed
      CsvRead.Evidence.original CsvRead.unpaid CsvRead.switched CsvRead.restricted
      StreamLine.Evidence.line_checked StreamLine.Evidence.advance_checked StreamLine.guarantee
      FileWrite.Evidence.accepted FileWrite.no_rollback FileWrite.no_write_grant
      KeyValue.Evidence.accepted KeyValue.sound HostSources.Evidence.accepted
      HostSources.Coupling.arbitrary_cut HostSources.sufficient HttpHost.Evidence.accepted
      HttpHost.origin HttpHost.confidential HttpHost.sufficient
    """,
    )
    connected(
        "exact_bundle",
        "HostEffects.Evidence.contract HostEffects.unique HostEffects.exact_line",
    )
    connected("mismatch", "HostEffects.no_fallback HostEffects.unique")
    connected(
        "possible",
        "HostEffects.verified HostEffects.trace_iff HostEffects.partial_write HostEffects.reject_stream",
    )
    connected("wrong", "CsvRead.Evidence.refused")
    connected("omitted", "StreamLine.Evidence.rejected")
    connected(
        "altered",
        "FileWrite.Evidence.altered KeyValue.Evidence.altered HostSources.Evidence.altered HttpHost.Evidence.altered",
    )
