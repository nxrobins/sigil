"""Build M3 Lean inputs from checked observations and pinned historical controls.

Each group has its own Lean search path. In particular, Matched and Observed
refer to different subjects in different groups. Keep the historical theorem
statements and literal layout so their original SHA-256 comparisons still apply.
"""

import json
from pathlib import Path

import observations
from baseline import digest, require

BUFFERS = ("reverse", "upper", "sort")
CODECS = {
    "encode": "encode",
    "stream_encode": "streamEncode",
    "decode": "decode",
    "stream_decode": "streamDecode",
}

# Exact generated Lean inputs from the original offline studies.
INPUTS = {
    "BufferCore/Images.lean": "2e38868af251ad0b67a0fc1b7a4048cd35d9b8895c256aae7b29f109d74c925b",
    "BufferTyped/Matched.lean": "2aeddab4c33563f02f177568bae8e6aa577d5050ccaa6b5c416f64fb54662a13",
    "Codec/Matched.lean": "b00822d0eac1ea56af07dec8dd47f1e124c8e9a83dc9ffc2198091c8bee92451",
    "Codec/Checked.lean": "7486f41b6abc266c9ce5f891b5ba0b11372ee27db8c827325574af28fc36b7a3",
    "Codec/Decoded.lean": "60684301ea61ca3a85f0857d77fb777a084e7ebc2f4e42bcff97a1bb792842ee",
    "Codec/Typed.lean": "6742debedeaf8f2caf14f911c84a2b44933062514546890a90ad07a31f787e09",
    "Codec/Wasm.lean": "965aed19cd23845e60e11f4ff9de953b165eb3e4be5b57e87258d3a08e63058c",
    "Codec/Studies.lean": "87ec7b55b07a2f61eca70a685457880fd4c3f693278baa924ec8b9fa9e221693",
    "Expressions/Proof.lean": "599fc5b12e42c4887b549b364a28b9ff1ff14ca3a6840865b0d47a08eb5d042d",
    "Expressions/Certified.lean": "3ab992ee009e2747c930dffd6ec1760f6a18dfd963e301441d7884e7a0d7156c",
    "Expressions/Paired.lean": "f6d32af8fa10db272e21ddfbc3883eec2b080d9a33b2389ebfff72245d4ddd5a",
    "Expressions/Subjects.lean": "60141ad921b7f7343963e234d3249f57d286cf9ef5dc3354a032e10cf4467835",
    "RecursiveCalls/Observed.lean": "678e8239ac2fd989dc36680f3f520a29e121ee2826921fb2295ae4ec53144c29",
    "Fallible/Observed.lean": "863257cc24d41fe9398caba725eb2361edbf8bbaaa02d305d0d894e4e46d004e",
}

# Expected stdout of the three separately compiled static control runners.
CONTROLS = {
    "BufferCore": b"300 AIR executions matched output and fuel controls.\n",
    "BufferTyped": (
        b"346 lowering changes and 3 scope or refinement errors refused.\n"
        b"150 typed and metered AIR runs matched including every event.\n"
    ),
    "Codec": (
        b"Refused 11514 single-word AIR edits and 16 helper or type controls.\n"
        b"430 paired runs agreed including 40 malformed cases across five budgets each.\n"
    ),
}

# Expected SHA-256 of each proof's complete stdout, including axiom reports.
RESULTS = {
    "BufferCore/Images.lean": "7e1a779c76ff2cff5c67d3000ed5753eecf2946c630c356c0f420b6e61d0a936",
    "BufferTyped/Matched.lean": "21aa67688968ba4a01f831e508e9e8c86f2d22b8d0717b1cdc24b208755073af",
    "Codec/Matched.lean": "e9539ec4a03a70f78e3dcbbbfa4126dd7412d96cba2b9314d37d17fbfe5a9211",
    "Codec/Checked.lean": "d269082b610689732962447bd2dea021947053f9a1bc6bffd3da778d3b8e0d11",
    "Codec/Decoded.lean": "171893b8785b847123a1643e5fa7463d3e87bf7c0ff332a6bde61aab29e27c97",
    "Codec/Typed.lean": "90d7398374663ef8ff8b1bcd2cbedb311579f9029a3a3e706102a7ca986df0cb",
    "Codec/Wasm.lean": "0b9bd65930dacb84d66b55fba94e828e142587b892cbe350aab191ab623dd595",
    "Codec/Studies.lean": "def01348426e47f7117f93cd8d2ee113c2466e8497664332472ec8fe4df67956",
    "Expressions/Proof.lean": "a64e2b5c4b54e67cb13ca6b1a065ec28457431347c3a9a1b61251213385763a1",
    "Expressions/Certified.lean": "7a6e381306bcecb316e924232c99910cde9611b43be6409cfaf807525cc00fa5",
    "Expressions/Paired.lean": "60cc9631d04ffb62c1c3db0f4cc056a2f1e6c72c56993e8e909da10f745330bd",
    "Expressions/Subjects.lean": "0984e300e5ee17cb8e6f213fa7d922f12ab55feea70c5b437696577e4eb2c43c",
    "RecursiveCalls/Observed.lean": "2742b7d3fbdab17d6fc9c84cba82c58b5ae7b9e3e58f51f02d18cdc5ad0c936c",
    "Fallible/Observed.lean": "be2a74a167f20de2ed6e10121be0016a9e06fa7aaf01c523f41cbefe718b0788",
}


def chunks(words):
    return [words[i : i + 32] for i in range(0, len(words), 32)]


def buffer_air(stages):
    rows = ["import BufferCore.Controls", "open BufferCore"]
    for name in BUFFERS:
        for index, words in enumerate(stages[name]):
            parts = chunks(words)
            rows.append(
                f"def {name}_{index} : List Nat := ({parts} : List (List Nat)).flatten"
            )
        rows.append(f"""
def image_{name} : Sections := ⟨{name}_0,{name}_1,{name}_2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem observed_{name} : matchesTool .{name} image_{name} = true := by decide +kernel
theorem result_{name} : Claims .{name} image_{name} := sound observed_{name}
#print axioms observed_{name}
#print axioms result_{name}
""")
    rows.append("#eval Controls.images image_reverse image_upper image_sort\n")
    return "\n".join(rows).encode()


def buffer_typed(captures):
    rows = ["import BufferTyped.Controls", "open BufferTyped"]
    for name in BUFFERS:
        for field, words in zip(
            ("t", "d", "a0", "a1", "a2"), captures[name], strict=True
        ):
            parts = chunks(words)
            rows.append(
                f"def {name}_{field} : List Nat := ({parts} : List (List Nat)).flatten"
            )
        rows.append(f"""
def full_{name} : Capture :=
  ⟨{name}_t,{name}_d,⟨{name}_a0,{name}_a1,{name}_a2⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem matches_{name} : matchesCapture .{name} full_{name} = true := by decide +kernel
theorem claims_{name} : Evidence .{name} full_{name} := sound matches_{name}
#print axioms matches_{name}
#print axioms claims_{name}
""")
    rows.append("#eval Controls.images full_reverse full_upper full_sort\n")
    return "\n".join(rows).encode()


def codec_air(captures):
    lines = [
        "import Codec.Controls",
        "open Codec.Air",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 20000000",
    ]
    for name, tool in CODECS.items():
        for i, row in enumerate(captures[name]):
            parts = chunks(row)
            lines.append(
                f"def {name}_{i} : List Nat := ({parts} : List (List Nat)).flatten"
            )
        lines.append(f"""
def raw_{name} : Capture := ⟨⟨{name}_0,{name}_1⟩,⟨{name}_2,{name}_3⟩,⟨{name}_4,{name}_5⟩⟩
theorem checked_{name} : matchesCode .{tool} raw_{name} = true := by decide +kernel
theorem proof_{name} : Evidence .{tool} raw_{name} := sound checked_{name}
#print axioms checked_{name}
#print axioms proof_{name}
""")
    lines.append(
        "#eval Codec.Air.Controls.images raw_encode raw_stream_encode raw_decode raw_stream_decode\n"
    )
    return "\n".join(lines).encode()


CODEC_LOOPS = """import Matched
import CodecLoops.Controls

open Codec Codec.Air Codec.Loops
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem block_verified : Verified .block raw_encode :=
  verify (t := .block) checked_encode
theorem stream_verified : Verified .stream raw_stream_encode :=
  verify (t := .stream) checked_stream_encode
theorem pair_verified (xs : Array Codec.Byte) (hx : xs.size ≤ 4096)
    {k l fuel gas : Nat} {y z : Codec.Bytes}
    (p : readResult (reached .encode xs fuel k) = some y)
    (q : readResult (reached .streamEncode xs gas l) = some z) :
    y = z ∧ y = Codec.format xs.toList :=
  same_result block_verified stream_verified xs hx p q

theorem swapped :
    matchesCode .encode raw_stream_encode = false ∧
    matchesCode .streamEncode raw_encode = false := by decide +kernel

#print axioms block_verified
#print axioms stream_verified
#print axioms pair_verified
#print axioms swapped
#eval Codec.Loops.Checks.tests
""".encode()


CODEC_DECODE = """import Checked
import CodecDecode.Controls

open Codec Codec.Air Codec.Decoders
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem block_decoded : Verified .block raw_decode :=
  verify (t := .block) checked_decode
theorem stream_decoded : Verified .stream raw_stream_decode :=
  verify (t := .stream) checked_stream_decode
theorem decoders_agree (xs : Array Codec.Byte) (hx : xs.size ≤ 5464)
    {k l fuel gas : Nat} {y z : Codec.Bytes}
    (p : readResult (reached .decode xs fuel k) = some y)
    (q : readResult (reached .streamDecode xs gas l) = some z) :
    y = z ∧ y = tag (Codec.Block.decode xs.toList) :=
  sameResult block_decoded stream_decoded xs hx p q

theorem switched :
    matchesCode .decode raw_stream_decode = false ∧
    matchesCode .streamDecode raw_decode = false := by decide +kernel

theorem compositions (e d : Codec.Loops.Kind)
    (xs : Array Codec.Byte) (hx : xs.size ≤ 4096) {k fuel : Nat} {y : Codec.Bytes}
    (p : readResult (reached e.tool xs fuel k) = some y) (gas l : Nat) :
    y.length ≤ 5464 ∧
    (readResult (reached (tool d) y.toArray gas l) = some (0::xs.toList) ↔
      chargeDue d y.toArray ≤ gas ∧ endTime d y.toArray ≤ l) := by
  cases e <;> cases d
  · exact compose block_verified block_decoded xs hx p gas l
  · exact compose block_verified stream_decoded xs hx p gas l
  · exact compose stream_verified block_decoded xs hx p gas l
  exact compose stream_verified stream_decoded xs hx p gas l

#print axioms block_decoded
#print axioms stream_decoded
#print axioms decoders_agree
#print axioms switched
#print axioms compositions
#eval Codec.Decoders.Tests.tests
""".encode()


def codec_typed(rows):
    lines = [
        "import Decoded",
        "import CodecTyped.Controls",
        "open Codec Codec.Air Codec.Typed",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 20000000",
    ]
    for name, tool in CODECS.items():
        for label, row in zip(("t", "d"), rows[name], strict=True):
            parts = chunks(row)
            lines.append(
                f"def {label}_{name} : List Nat := ({parts} : List (List Nat)).flatten"
            )
        lines.append(f"""
def subject_{name} : Observed := ⟨t_{name},d_{name},raw_{name}⟩
theorem matchT_{name} : accepts .{tool} subject_{name} = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checked_{name}⟩
theorem proofT_{name} : Verified .{tool} subject_{name} := verify matchT_{name}
#print axioms matchT_{name}
#print axioms proofT_{name}
""")
    lines.append("""
theorem fixed_round_trips (e d : Codec.Loops.Kind)
    (xs : Array Codec.Byte) (hx : xs.size ≤ 4096) (b k i gas l j : Nat) (z : Codec.Bytes) :
    let p := schedule e.tool xs
    let q := schedule (Codec.Decoders.tool d) (Codec.format xs.toList).toArray
    roundTrip e d xs b k i gas l j z ↔
      p.fee ≤ b ∧ p.ticks ≤ k ∧ q.fee ≤ gas ∧ q.ticks ≤ l ∧ z = 0::xs.toList := by
  cases e <;> cases d
  · exact compose (e := .block) (d := .block) proofT_encode proofT_decode xs hx b k i gas l j z
  · exact compose (e := .block) (d := .stream) proofT_encode proofT_stream_decode xs hx b k i gas l j z
  · exact compose (e := .stream) (d := .block) proofT_stream_encode proofT_decode xs hx b k i gas l j z
  exact compose (e := .stream) (d := .stream) proofT_stream_encode proofT_stream_decode xs hx b k i gas l j z

#print axioms fixed_round_trips
#eval Codec.Typed.Tests.tests subject_encode subject_stream_encode subject_decode subject_stream_decode
""")
    return "\n".join(lines).encode()


def codec_wasm(modules):
    lines = [
        "import Typed",
        "import CodecWasm.Controls",
        "open CodecWasm",
        "open Codec.Typed (schedule)",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 100000000",
    ]
    for name, tool in CODECS.items():
        row = list(modules[name])
        parts = chunks(row)
        lines.append(f"""
def image_{name} : Functional.Wasm.Bytes := ({parts} : List (List UInt8)).flatten
theorem matchW_{name} : accepts .{tool} subject_{name} image_{name} = true :=
  Bool.and_eq_true_iff.mpr ⟨matchT_{name}, by decide +kernel⟩
theorem proofW_{name} : Verified .{tool} subject_{name} image_{name} := sound matchW_{name}
#print axioms matchW_{name}
#print axioms proofW_{name}
""")
    lines.append("""
theorem wasm_round_trips (e d : Codec.Loops.Kind)
    (xs : Array Codec.Byte) (hx : xs.size ≤ 4096) (b gas : Nat) (z : Codec.Bytes) :
    let p := schedule e.tool xs
    let q := schedule (Codec.Decoders.tool d) (Codec.format xs.toList).toArray
    roundTrip e d xs b gas z ↔
      p.fee ≤ b ∧ q.fee ≤ gas ∧ z = 0::xs.toList := by
  cases e <;> cases d
  · exact paired (e := .block) (d := .block) proofW_encode proofW_decode xs hx b gas z
  · exact paired (e := .block) (d := .stream) proofW_encode proofW_stream_decode xs hx b gas z
  · exact paired (e := .stream) (d := .block) proofW_stream_encode proofW_decode xs hx b gas z
  exact paired (e := .stream) (d := .stream) proofW_stream_encode proofW_stream_decode xs hx b gas z

#print axioms wasm_round_trips
#eval CodecWasm.Tests.tests image_encode image_stream_encode image_decode image_stream_decode
""")
    return "\n".join(lines).encode()


DIRECT_CALLS = b"""import Wasm
import DirectCalls.Controls

open DirectCalls

theorem study_encode : Study .encode subject_encode image_encode :=
  study matchW_encode
#print axioms study_encode

theorem study_stream_encode : Study .streamEncode subject_stream_encode image_stream_encode :=
  study matchW_stream_encode
#print axioms study_stream_encode

theorem study_decode : Study .decode subject_decode image_decode :=
  study matchW_decode
#print axioms study_decode

theorem study_stream_decode : Study .streamDecode subject_stream_decode image_stream_decode :=
  study matchW_stream_decode
#print axioms study_stream_decode

#eval DirectCalls.Controls.tests
#eval DirectCalls.Controls.swaps
"""


def expression_air(stages):
    rows = [
        "import Expressions.Controls",
        "open Expressions.Air",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 100000000",
    ]
    for name, guest in [("interpret", "interpreter"), ("compile", "compiler")]:
        for index, words in enumerate(stages[name]):
            parts = chunks(words)
            rows.append(
                f"def {name}_{index} : List Nat := ({parts} : List (List Nat)).flatten"
            )
        rows.append(f"""
def image_{name} : BufferCore.Sections := ⟨{name}_0,{name}_1,{name}_2⟩
theorem observed_{name} : accepts .{guest} image_{name} = true := by decide +kernel
theorem verified_{name} : Verified .{guest} image_{name} := sound observed_{name}
#print axioms observed_{name}
#print axioms verified_{name}
""")
    rows.append("""
theorem actual_pairs (r : Trial) (h : r ∈ casesToCheck) :
    Pair image_interpret image_compile r := suite observed_interpret observed_compile r h
#print axioms actual_pairs
#eval Tests.tests image_interpret image_compile
""")
    return "\n".join(rows).encode()


def expression_compiler():
    return """import Proof
import ExpressionCompiler.Controls

open Expressions Expressions.Air ExpressionCompiler

theorem compiler_checked : Refines image_compile := checked observed_compile

theorem compiler_exact (xs : Array UInt8) (h : xs.size ≤ bound) :
    Instance .compiler xs (fee (bytes xs)) (cutoff xs) :=
  compiler_checked.exact xs h

theorem certified_costs (t : Trial) (mem : t ∈ casesToCheck) :
    t.b = fee (bytes t.xs) :=
  unique_fee (actual_pairs t mem).writerRun.inDomain (actual_pairs t mem).writerRun

#print axioms compiler_checked
#print axioms compiler_exact
#print axioms certified_costs
#eval Checks.tests
""".encode()


def expression_interpreter():
    return """import Certified
import ExpressionInterpreter.Controls

open Expressions Expressions.Air ExpressionInterpreter

theorem both_checked : Together image_interpret image_compile :=
  joint observed_interpret observed_compile

theorem interpreter_exact (xs : Array UInt8) (h : xs.size ≤ bound) :
    Instance .interpreter xs (fee (bytes xs)) (cutoff xs) :=
  both_checked.interpreter.exact xs h

theorem every_pair (xs : Array UInt8) (h : xs.size ≤ bound) :
    Pair image_interpret image_compile (row xs) :=
  both_checked.both xs h

theorem interpreter_costs (t : Trial) (mem : t ∈ casesToCheck) :
    t.a = fee (bytes t.xs) :=
  unique_fee (actual_pairs t mem).readerRun.inDomain (actual_pairs t mem).readerRun

#print axioms both_checked
#print axioms interpreter_exact
#print axioms every_pair
#print axioms interpreter_costs
#eval Checks.tests
""".encode()


def expression_typed(images):
    rows = [
        "import Paired",
        "import ExpressionTyped.Controls",
        "open Expressions Expressions.Air ExpressionTyped",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 100000000",
    ]
    for name in ("interpret", "compile"):
        for label, words in zip(("t", "d"), images[name], strict=True):
            rows.append(
                f"def {label}_{name} : List Nat := "
                + json.dumps(words, separators=(",", ":"))
            )
        guest = "interpreter" if name == "interpret" else "compiler"
        rows.extend(
            [
                f"def observed_{name}_typed : Capture := ⟨t_{name},d_{name},image_{name}⟩",
                f"theorem {name}_typed : acceptsAll .{guest} observed_{name}_typed = true := by decide +kernel",
                f"#print axioms {name}_typed",
            ]
        )
    rows.extend(
        [
            "theorem both_typed : Together observed_interpret_typed observed_compile_typed :=",
            "  joint interpret_typed compile_typed",
            "#print axioms both_typed",
            "#eval ExpressionTyped.Checks.tests observed_interpret_typed observed_compile_typed",
        ]
    )
    return ("\n".join(rows) + "\n").encode()


def recursive_air(rows):
    # All eleven records become literal kernel inputs, even if identical.
    return f"""import RecursiveCalls.Audit
open RecursiveCalls
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
def observed : Rows := {rows}
theorem linked_parity : exactImage observed = true := by decide +kernel
theorem verified_parity : Evidence observed := sound linked_parity
#print axioms linked_parity
#print axioms verified_parity
#check verified_parity.run
#check verified_parity.output
#check verified_parity.reject
""".encode()


def fallible(subjects):
    lines = [
        "import Fallible.Audit",
        "open Fallible",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 5000000",
    ]
    for name, (rows, _, _) in zip(("libraryFirst", "toolFirst"), subjects, strict=True):
        lines.append(f"def {name} : Rows := {rows}")
        lines.append(f"""theorem {name}_observed : recognizes .{name} .actual {name} = true := by decide +kernel
theorem {name}_rejected : Counterexample .{name} {name} := negative {name}_observed
#print axioms {name}_observed
#print axioms {name}_rejected
#check {name}_rejected.mismatch
#check {name}_rejected.budgets
#check {name}_rejected.rejected""")
    return ("\n".join(lines) + "\n").encode()


def generate(out: Path, compiler: str) -> dict[str, dict[str, bytes]]:
    """Return isolated Lean modules in dependency order after checking every pin."""

    def read(name):
        with (out / f"{name}.capture").open("rb") as record:
            data = record.read((1 << 20) + 1)
        return observations.decode(name, data, compiler)

    rows, modules = {}, {}
    for name in observations.CAPTURES:
        if name != "pair":
            ((rows[name], _, modules[name]),) = read(name)
    syntax = {name: words[:2] for name, words in rows.items()}
    stages = {name: words[2:] for name, words in rows.items()}
    groups = {
        "BufferCore": {"Images.lean": buffer_air(stages)},
        "BufferTyped": {"Matched.lean": buffer_typed(rows)},
        "Codec": {
            "Matched.lean": codec_air(stages),
            "Checked.lean": CODEC_LOOPS,
            "Decoded.lean": CODEC_DECODE,
            "Typed.lean": codec_typed(syntax),
            "Wasm.lean": codec_wasm(modules),
            "Studies.lean": DIRECT_CALLS,
        },
        "Expressions": {
            "Proof.lean": expression_air(stages),
            "Certified.lean": expression_compiler(),
            "Paired.lean": expression_interpreter(),
            "Subjects.lean": expression_typed(syntax),
        },
        "RecursiveCalls": {
            "Observed.lean": recursive_air(rows["parity"]),
        },
        "Fallible": {
            "Observed.lean": fallible(observations.historical_pair(read("pair")))
        },
    }
    checked = set()
    for family, files in groups.items():
        for name, data in files.items():
            path = f"{family}/{name}"
            require(digest(data) == INPUTS[path], f"changed Lean witness {path}")
            checked.add(path)
    require(checked == INPUTS.keys(), "M3 witness inventory")
    require(checked == RESULTS.keys(), "M3 result inventory")
    return groups
