"""Check both live typed parser projections and observe freshly compiled guests.

The old AIR and Wasm models apply only to their historical images. This replay
does not establish a lowering theorem for the current compiler or grant access.
"""

import os
import subprocess
from pathlib import Path

import families
import model
import observations
import parser_checks
import supervisor
import witnesses
from baseline import digest, require

TEST = Path("crates/sigil-runtime/tests/current_pair.rs")
TEST_PIN = "5efb2fc42276f220d57841e46c85afd5f5ae85de8a2e6c003b72474acdc5dec7"
SOURCE = model.LEAN / "Fallible/pair.sigil"
SOURCE_PIN = "2341f6dec79ef1ce085d97d4f0c0e2896efb5fa72d3a1e56ad1be36f4f21b913"
WITNESS = "0f45194a5b74501f63e3694b006ee57b76e1ffe022298ef719f72547858492a8"
AUDIT = "4f2c414a211d109b7d3dd7b4fed2d0a4c69f0819623218b47ae96bfb3578f15a"


def witness(current):
    lines = [
        """import ResultWasm.Evidence
open Fallible
namespace CurrentPair
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

-- This interpreter accepts only the two exact typed rows for this source.
-- Its result is independent of the AIR and guest observations below.
def output (o : Order) (rows : Rows) (xs : Input) : Option (List Nat) :=
  if rows.take 2 = [typedWords o, typedWords o] then some (typedRun xs).output else none
"""
    ]
    for name, (rows, _, wasm) in zip(parser_checks.ORDERS, current, strict=True):
        blocks = witnesses.chunks(list(wasm))
        lines.append(f"""def {name}Rows : Rows := {rows}
def {name}Guest := ({blocks} : List Functional.Wasm.Bytes).flatten
theorem {name}Typed :
    {name}Rows.take 2 = [typedWords .{name}, typedWords .{name}] := by decide +kernel
theorem {name}Output (xs : Input) :
    output .{name} {name}Rows xs = some (requested xs) := by
  rw [output, if_pos {name}Typed, typed_contract]
theorem {name}Distinct :
    Fallible.select .{name} {name}Rows = none ∧
    {name}Guest ≠ ResultWasm.encode .{name} .actual ∧
    {name}Guest ≠ ResultWasm.encode .{name} .aligned := by decide +kernel
#print axioms {name}Typed
#print axioms {name}Output
#print axioms {name}Distinct
""")
    return ("\n".join(lines) + "end CurrentPair\n").encode()


def compare(current):
    old = observations.historical_pair(current)
    # The first two experimental records are the bare-constructor form.
    # Later spellings have the same AIR and Wasm, as parser_checks verifies.
    corrected = parser_checks.matrix(supervisor.bounded(SOURCE))[:2]
    for fresh, previous, experimental in zip(current, old, corrected, strict=True):
        rows, wire, wasm = fresh
        old_rows, old_wire, old_wasm = previous
        updated, csir, guest = experimental
        require(
            rows[:2] == old_rows[:2]
            and updated[1:3] == [[*words, 40, 0] for words in rows[:2]]
            and all(
                a != b and a != c
                for a, b, c in zip(rows[2:], old_rows[2:], updated[3:], strict=True)
            )
            and wire not in (old_wire, csir)
            and wasm not in (old_wasm, guest),
            "current parser mixed with historical lowering",
        )


def execute(root, compiler, current):
    # The test compiles the local fixture independently, never a supplied guest.
    test = "current_pair_matches_decimal_contract_in_both_orders"
    raw = subprocess.check_output(
        [
            "cargo",
            "test",
            "--release",
            "--locked",
            "--offline",
            "-p",
            "sigil-runtime",
            "--features",
            "functional-pilot",
            "--test",
            "current_pair",
            "--",
            "--test-threads=1",
            "--show-output",
        ],
        timeout=2400,
        env={**os.environ, "SIGIL_Z3_CACHE": "off"},
    )
    model.check_tests(raw.decode(), "current parser", 1, [test])
    expected = [f"compiler {compiler}"]
    observed = {}
    for label, (_, wire, guest) in zip(parser_checks.LABELS, current, strict=True):
        name = label.decode()
        expected.append(f"parser {name} {digest(wire)} {digest(guest)} 214 199")
        observed[name] = {
            "csir_sha256": digest(wire),
            "wasm_sha256": digest(guest),
            "outputs": 214,
            "fuel_refusals": 199,
        }
    lines = raw.decode().splitlines()
    require(
        [line for line in lines if line.startswith(("compiler ", "parser "))]
        == expected,
        "different current parser execution subject",
    )
    (root / "execution.log").write_bytes(raw)
    return observed


def run(proofs, compiler, capture_pin):
    pair = proofs / "pair.capture"

    def inputs():
        data = supervisor.bounded(pair, 1 << 20)
        require(
            digest(data) == capture_pin
            and digest(supervisor.bounded(TEST)) == TEST_PIN
            and digest(supervisor.bounded(SOURCE)) == SOURCE_PIN,
            "current parser input drift",
        )
        return observations.decode("pair", data, compiler)

    current = inputs()
    compare(current)
    source = witness(current)
    require(digest(source) == WITNESS, "changed current parser witness")
    root = proofs / "current-pair"
    root.mkdir(mode=0o700)
    files = families.inputs(
        {"lean-toolchain": families.manifest()["inputs"]["lean-toolchain"]}
    )
    files["CurrentPair.lean"] = source
    families.snapshot(root, files)
    search = os.pathsep.join([str(root), str(proofs / "objects")])
    log = families.invoke(root, search, ["-o", "CurrentPair.olean", "CurrentPair.lean"])
    require(
        digest(log) == AUDIT
        and families.closure(root, search, "CurrentPair.lean", log) == 6,
        "current parser theorem inventory",
    )
    (root / "axioms.log").write_bytes(log)
    observed = execute(root, compiler, current)
    require(
        current == inputs()
        and all(supervisor.bounded(root / k) == v for k, v in files.items()),
        "current parser inputs changed during replay",
    )
    print(
        "Checked six current parser roots for the typed contract and distinct images. "
        "Observed 428 outputs and 398 fuel refusals across both fresh guests.",
        flush=True,
    )
    return {
        "status": "typed contract only, current AIR and Wasm unproved",
        "capture_sha256": capture_pin,
        "witness_sha256": WITNESS,
        "audit_sha256": AUDIT,
        "runtime": observed,
    }
