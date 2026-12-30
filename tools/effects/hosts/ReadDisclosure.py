"""Offline ReadDisclosure witness generation and cross-checks."""

import itertools
import json
import re

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "6e73346c9ad91e1f53014c5946002284e4502b3566a7523e29cce8c577632448",
    "Evidence.lean": "d6ba3f67842fa169281302aba03318312a8321eac0a7a268f340845cb037a171",
    "disclosure-closures.jsonl": "4386526dd70b1822008a43f1576b79041499c8951b14cb7c6d73ccdf1fe078bc",
    "disclosure-dependencies.jsonl": "ce0286f83a2ac38b03f0c8789c883a09de60b0896e0caf2306f364bbc2c38f5c",
    "disclosure-statements.jsonl": "817008d449d77364d90f9b31122a527656c004d09b593093156f9efdecb632e2",
    "live.jsonl": "5e5ab1bbc2a5bf981ca287bc50f675e021be7795e88b5467e0ee5f7ebb538959",
    "paths.jsonl": "a39e86c8255387932c39c5030e9972a678f4fe85968b4b4d0e7e1a7520d0bb8b",
    "program.json": "dcf88f163d597d3faaee03b2a408324f427ae60e2e0cbd0eb76c4f44cb8343ff",
}

LOGS = {
    "audit.log": b"Audited 434 theorems and 9329 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_disclosure [planted, propext]\n",
    "controls.log": b"3422 model rows checked, 2886 public calls matched including 120 trace events\n",
    "fixture.log": b"52 return blocks and six trace paths matched across the two compiler profiles\n",
}


def native(work):
    common = [
        "cargo",
        "build",
        "--locked",
        "--offline",
        "--release",
        "--quiet",
        "--message-format=json",
        "-p",
    ]
    plain = list(
        map(
            json.loads,
            command(
                [*common, "sigil", "--bin", "sigil", "--features", "solver"]
            ).splitlines(),
        )
    )
    full = list(
        map(
            json.loads,
            command(
                [*common, "sigil-runtime", "--lib", "--features", "solver,trace"]
            ).splitlines(),
        )
    )
    tracing = library(full, "tracing")
    base = library(plain, "sigil_runtime", {"default", "solver"})
    traced = library(full, "sigil_runtime", {"default", "solver", "trace"})
    require(
        base != traced and any(x.get("executable") == str(CLI) for x in plain),
        "runtime build",
    )
    result = b""
    for name, runtime in (("plain", base), ("traced", traced)):
        wd = work / name
        wd.mkdir(mode=0o700)
        args = [
            "rustc",
            "--edition=2024",
            "-O",
            "-Dwarnings",
            "-L",
            f"dependency={CLI.parent / 'deps'}",
            "--extern",
            f"sigil_runtime={runtime}",
            "--extern",
            f"tracing={tracing}",
        ]
        if name == "traced":
            args += ["--cfg", "traced"]
        require(
            not command([*args, work / "probe.rs", "-o", wd / "probe"]),
            "unexpected Rust output",
        )
        result += command([wd / "probe"], wd)
    return result


DENIAL = [["sigil_runtime::ffi", "TRACE", "ffi_shim_exit", "fs_read", -403, 0]]


def error(code):
    msg = f"tool returned error ({code})"
    return [2, msg, "tool trapped: " + msg]


def rows(program):
    samples = [
        b"",
        b"\n",
        b"\r",
        b"x\ny",
        b"x\nz",
        b"x\nyz",
        b"x\ry",
        b"a,b\nx\n",
        b"\xff\0,\n",
        b"a,b",
    ]
    for mode in range(3):
        for grant, name, xs in itertools.product(
            [True, False, True, True], range(6), samples
        ):
            for b in [0, len(xs), len(xs) + 1, 2**64 - 1]:
                events = []
                if name == 5:
                    result = error(400)
                elif name >= 3:
                    result = error(404)
                elif not grant:
                    result = error(403)
                    if mode == 2:
                        events = DENIAL
                elif b <= len(xs):
                    result = [1, b, f"tool exhausted fuel budget after {b} units"]
                else:
                    result = [0, list(re.split(b"[\r\n]", xs)[0]), len(xs) + 1]
                yield [mode, result, events]
        yield [mode, error(413), []]
        yield [mode, error(413), []]
    for a, b, c, d in itertools.product([False, False, True], repeat=4):
        for traced in [False, True]:
            yield [3, a and b and c and (not traced or d)]
    for enabled, level, current, interest, live in itertools.product(
        [False, True], repeat=5
    ):
        tag = (
            0
            if not enabled
            else 1
            if not level
            else 2
            if not current
            else 3
            if not interest
            else 4
            if not live
            else 5
        )
        yield [4, program["trace"][tag], DENIAL if tag == 5 else []]
    for mode in range(3):
        for code in [400, 413, 404, 403, 404, 413, 500, 500]:
            yield [5, error(code), DENIAL if mode == 2 and code == 403 else []]
        for xs in samples:
            for _ in range(len(xs) + 1):
                yield [6, error(404), []]
            for _ in range(2):
                yield [7, error(500), []]
    for is_trace in [False, True]:
        for i, path in enumerate(program["trace" if is_trace else "returns"]):
            for index in range(len(path)):
                yield [8, is_trace, i, index]


def compare(program, paths, live):
    require(sha(program) == PINS["program.json"], "wrong disclosure sites")
    model = paths.splitlines(keepends=True)
    measured = live.splitlines(keepends=True)
    require(len(model) == 3422 and len(measured) == 2886, "probe count")
    for i, (expected, line) in enumerate(
        zip(rows(json.loads(program)), model, strict=True)
    ):
        require(line == encode(expected) + b"\n", "model mismatch")
        if i < len(measured):
            require(line == measured[i], "runtime mismatch")


def literal(data):
    program = json.loads(data["program.json"])
    return (
        """import ReadDisclosure.Controls

namespace ReadDisclosure.Witness
open ReadProvider ReadRuntime

def subject : Program :=
  ⟨ReadProvider.Witness.subject,
    """
        + encode(program["returns"]).decode().strip()
        + """,
    """
        + encode(program["trace"]).decode().strip()
        + """⟩

theorem extracted : accepts subject = true := by
  exact Bool.and_eq_true .. |>.mpr ⟨ReadProvider.Witness.accepted,by decide +kernel⟩

theorem contract :
    ReadProvider.Witness.linked subject.guest ∧ Meets subject.guest.previous.reader ∧
    ∀ i v, Valid subject i v →
      (∀ x : Filter, x.visit ∈ subject.trace ∧ check subject i x.mode =
        some ⟨render (i.signal v),x.dispatch (hooks (i.exit v).journal)⟩) ∧
      (∀ m j, j <+: (i.exit v).journal →
        CsvRead.Safe i.request ((i.host v).world i.request) (visible j) ∧
        listen m (hooks j) <+: (view m (i.signal v)).events ∧
        ((¬∃ name wire op, i.evidence = .resolved name wire (some op)) →
          ∀ e ∈ j, harmless e = true)) :=
  ⟨ReadProvider.Witness.contract.1,ReadProvider.Witness.contract.2.1,
    fun _ _ ok => ⟨selected ok,ok.guarantees⟩⟩

theorem complete (i m out) : check subject i m = some out ↔
    ∃ v, Valid subject i v ∧ out = view m (i.signal v) :=
  ReadDisclosure.checked

theorem comparison {i v j w} (left : Valid subject i v) (right : Valid subject j w) (m) :
    check subject i m = check subject j m ↔ i.signal v = j.signal w :=
  ReadDisclosure.comparison left right m

theorem result (i m ys charge) : check subject i m = some ⟨.ok ys charge,[]⟩ ↔
    ∃ v xs, Valid subject i v ∧
      CanDeliver i.fs i.config i.request i.arena i.budget i.evidence v xs ∧
      xs.length < i.budget ∧ ys = CsvRead.header xs ∧ charge = xs.length+1 := by
  constructor
  · intro eq
    obtain ⟨v,ok,_⟩ := (complete ..).mp eq
    obtain ⟨xs,rest⟩ := (reveal ok ..).mp eq
    exact ⟨v,xs,ok,rest⟩
  · rintro ⟨v,xs,ok,rest⟩
    exact (reveal ok ..).mpr ⟨xs,rest⟩

theorem policy (q trace) : compatible subject q trace = true ↔ Covers subject q trace :=
  permissions ..

theorem no_policy (trace) : compatible subject {} trace = false :=
  pending ..

theorem wrong {p} (diff : p ≠ subject) (i m) : check p i m = none :=
  mismatch (fun eq => diff (eq.trans (exact.mp extracted).symm)) i m

end ReadDisclosure.Witness
"""
    ).encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_disclosure : ReadDisclosure.compatible ReadDisclosure.Witness.subject {} false = true :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `ReadDisclosure.Witness.contract then `false_disclosure else n
  let statements""",
        )
        .replace(b'"disclosure-', b'"negative-')
    )


RUN = b"import Evidence\n#eval ReadDisclosure.Controls.controls ReadDisclosure.Witness.subject\n"


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "wrong disclosure sites")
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
        reached = audit.closure(graph, "ReadDisclosure." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.contract",
        """ReadProvider.Witness.contract ReadProvider.stable
    ReadDisclosure.selected ReadDisclosure.paths ReadDisclosure.implementation
    ReadDisclosure.Valid.guarantees ReadDisclosure.prefix_events ReadDisclosure.actual_hooks
    ReadRuntime.hook_iff ReadProvider.only_mediation ReadRuntime.safe
    ReadDisclosure.emitted ReadDisclosure.Valid.report ReadDisclosure.post_agrees
    ReadDisclosure.return_value ReadProvider.agreement""",
    )
    connected("Witness.complete", "ReadDisclosure.entered ReadDisclosure.checked")
    connected(
        "Witness.comparison",
        "ReadDisclosure.exact_view ReadDisclosure.injective ReadDisclosure.separate",
    )
    connected(
        "Witness.result",
        "ReadDisclosure.reveal ReadDisclosure.success ReadDisclosure.data_iff ReadProvider.delivery",
    )
    connected(
        "Witness.policy",
        """ReadDisclosure.permissions ReadDisclosure.Samples.resolution ReadDisclosure.Samples.length
      ReadDisclosure.Samples.before_grant ReadDisclosure.protected_cut ReadStartup.deny ReadDisclosure.denial_iff""",
    )
    connected(
        "denial_independent",
        "ReadDisclosure.isolation ReadDisclosure.observe_same ReadDisclosure.transfer_same",
    )
    connected(
        "truncated", "ReadProvider.Failures.partial_read ReadProvider.interrupted"
    )
    connected("Witness.no_policy", "ReadDisclosure.pending")
    connected("Witness.wrong", "ReadDisclosure.mismatch")
