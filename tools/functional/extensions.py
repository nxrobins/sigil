"""Build the three M4 Wasm witnesses from the same six checked M3 captures.

Append each module to the indicated isolated example group. The expression
and recursive proofs import that group's M3 Subjects and Observed modules.
BufferWasm has its own Matched module, distinct from BufferTyped and Codec.
"""

from pathlib import Path

import observations
import witnesses
from baseline import digest, require

PARITY_WASM = "1967351eedbe903e6004b52ad876dc46da87241b885a7adea083becc9930a87c"

INPUTS = {
    "BufferWasm/Matched.lean": "8e1152de09e303824042b372239935c8ffdc8b021669edd70ce9329f7d2a0847",
    "Expressions/Guests.lean": "55e17c9b0715a9acb72bd0ec134da102b400241573de98737a1299e291e561b1",
    "RecursiveCalls/Guest.lean": "faad72913a30a0e05f2204fe07194a018a9b90dc6040cc7b96c701190c7ab13d",
}

RESULTS = {
    "BufferWasm/Matched.lean": "f599bdc803252d5c865d7962e12f4ce5368444911f14395d0ded2264a7b968a9",
    "Expressions/Guests.lean": "f070cb8879d89824950919cb67d238b708deb87ad4b884d311bb1f3f07c7a310",
    "RecursiveCalls/Guest.lean": "fb5b099057343a48d75ae9475a054f9f5e95af8310d00ed4b3767c1cad30bc8c",
}

AUDITS = {
    "BufferWasm/Audit.lean": [
        81,
        "0fa0a2e090b521bebbfdbf65759447a975f9dd19f72a3be7c82fa521b8adea86",
    ],
    "ExpressionWasm/Audit.lean": [
        108,
        "c2ad8bf2242d8567019bb0c62dadef94819129d4d2312b904fe11b800b8cc295",
    ],
    "RecursiveWasm/Audit.lean": [
        89,
        "8fe7a3d0350e194e39e0cf9257c3f26b49e52cd41b56ec283d45943de4c9c52c",
    ],
}

# Run only the separately built, static BufferWasm.Controls executable.
CONTROLS = {
    "BufferWasm": (
        b"Refused 18672 bit flips (3449 parsed, 1972 typed), 7008 length edits and 52 bad hints.\n"
        b"150 Wasm and metered AIR executions matched including ordered events.\n"
    ),
}


def buffers(typed, modules):
    # Retain the original typed literals and six theorems. The last #eval
    # uses BufferWasm.Controls instead of the BufferTyped selection suite.
    literals, marker, _ = typed.partition(b"#eval Controls.images")
    require(
        marker and literals.startswith(b"import BufferTyped.Controls\n"),
        "typed witness format",
    )
    rows = [
        literals.decode().replace(
            "import BufferTyped.Controls", "import BufferWasm.Controls"
        )
    ]
    rows.append("set_option maxRecDepth 32768\nset_option maxHeartbeats 20000000")
    for name in witnesses.BUFFERS:
        raw = list(modules[name])
        chunks = witnesses.chunks(raw)
        rows.append(f"""
def raw_{name} : Functional.Wasm.Bytes := ({chunks} : List (List UInt8)).flatten
theorem checked_{name} :
    BufferWasm.check .{name} full_{name} raw_{name} = true := by decide +kernel
theorem complete_{name} : BufferWasm.Evidence .{name} full_{name} raw_{name} :=
  BufferWasm.sound checked_{name}
#print axioms checked_{name}
#print axioms complete_{name}
""")
    rows.append(
        "#eval BufferWasm.Controls.images full_reverse full_upper full_sort raw_reverse raw_upper raw_sort\n"
    )
    return "\n".join(rows).encode()


def expressions(modules):
    rows = [
        "import Subjects",
        "import ExpressionWasm.Controls",
        "open ExpressionWasm",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 100000000",
    ]
    for name in ("interpret", "compile"):
        guest = "interpreter" if name == "interpret" else "compiler"
        rows.extend(
            [
                f"def {name}_binary : Functional.Wasm.Bytes := "
                + str(list(modules[name])),
                f"theorem {name}_checked : check .{guest} observed_{name}_typed {name}_binary = true := by",
                f"  exact (check_iff ..).mpr ⟨{name}_typed,by decide +kernel⟩",
                f"#print axioms {name}_checked",
                f"theorem {name}_guest : Evidence .{guest} observed_{name}_typed {name}_binary := sound {name}_checked",
                f"#print axioms {name}_guest",
            ]
        )
    rows.extend(
        [
            "theorem both_guests : Together observed_interpret_typed observed_compile_typed interpret_binary compile_binary :=",
            "  joint interpret_checked compile_checked",
            "#print axioms both_guests",
            "#eval Controls.tests observed_interpret_typed observed_compile_typed interpret_binary compile_binary",
        ]
    )
    return ("\n".join(rows) + "\n").encode()


def recursive(guest):
    require(len(guest) == 584 and digest(guest) == PARITY_WASM, "changed guest")
    rows = witnesses.chunks(list(guest))
    return f"""import RecursiveWasm.Audit
import Observed
open RecursiveWasm
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
def parityGuest : Binary := ({rows} : List Binary).flatten
theorem matched_image : inspect observed parityGuest = some fromAIR := by decide +kernel
theorem exact_guest : Verified observed parityGuest fromAIR := checked matched_image
#print axioms matched_image
#print axioms exact_guest
#check exact_guest.trace
#check exact_guest.safety
#check exact_guest.agreement
#check exact_guest.refusal
#check exact_guest.visible
""".encode()


def generate(out: Path, compiler: str) -> dict[str, dict[str, bytes]]:
    """Check the historical inputs without reading saved Lean sources or binaries."""
    rows, modules = {}, {}
    for name in (*witnesses.BUFFERS, "interpret", "compile", "parity"):
        with (out / f"{name}.capture").open("rb") as record:
            data = record.read((1 << 20) + 1)
        ((rows[name], _, modules[name]),) = observations.decode(name, data, compiler)
        limit = 2048 if name in witnesses.BUFFERS else 3072
        require(0 < len(modules[name]) <= limit, f"changed {name} guest extent")

    # Check that all three lower-level witnesses still correspond to these
    # captures before constructing the statements about the guest programs.
    typed = witnesses.buffer_typed(rows)
    syntax = {name: rows[name][:2] for name in ("interpret", "compile")}
    for path, raw in (
        ("BufferTyped/Matched.lean", typed),
        ("Expressions/Subjects.lean", witnesses.expression_typed(syntax)),
        ("RecursiveCalls/Observed.lean", witnesses.recursive_air(rows["parity"])),
    ):
        require(digest(raw) == witnesses.INPUTS[path], f"changed prerequisite {path}")

    groups = {
        "BufferWasm": {"Matched.lean": buffers(typed, modules)},
        "Expressions": {"Guests.lean": expressions(modules)},
        "RecursiveCalls": {"Guest.lean": recursive(modules["parity"])},
    }
    actual = {
        f"{group}/{name}": digest(data)
        for group, files in groups.items()
        for name, data in files.items()
    }
    require(
        actual == INPUTS and actual.keys() == RESULTS.keys(), "changed M4 witnesses"
    )
    return groups
