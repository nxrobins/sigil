"""Offline DigestHost witness generation and cross-checks."""

import hashlib
import itertools
import json
from pathlib import Path

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "8be07567e11c2a5ef0b7b7fd93ad09f53e3b6831706b6ebb17b6a070a2dff668",
    "Evidence.lean": "a9a6d61570be25ae9b774a54a01760ef30e7c58fb128b420b79ecd96500489ee",
    "digest-closures.jsonl": "54a11a352753f62f86e9c38acc390b6db7db713e7345a515efb6448bf39ff391",
    "digest-dependencies.jsonl": "16ab1dd66b66f21b285f910496f1a5e5bf5d8928c082769e0855f54e31193075",
    "digest-statements.jsonl": "1e48abde82737b4ecd355ebb998a4a947e8f826f766be1f6d0987c9849d272f8",
    "fixed.jsonl": "e4c40c1f5815a2f8e46e7920bda91989d5b80f945e0f4e3ac1c4b0193083df12",
    "image.bin": "e59b1cdc217038fadc338f76f2cd28d9c2d78e0b343c2768c5c743a8353b0be3",
    "live.jsonl": "23bf73140263c6e8306b51a11bd2616896b450962348c0279a47efc6ce6b9a9f",
    "paths.jsonl": "15c0c00a0ff350bcf43711d1a59cba1bd0eb5a08b48c3cdbf8c99d126d12c144",
    "program.json": "19162cd8b2d6811047263b94ef99715d0d295a43582aa4d270016fc968215714",
}

LOGS = {
    "audit.log": b"Audited 1725 theorems and 20642 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_digest [planted, propext, Quot.sound]\n",
    "controls.log": b"224 model and Rust comparisons, 62 fixed guest calls, 1792 trace filters, 5076 history edits, 92 graph edits, 13 binding and 6 ABI or method refusals matched\n",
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
    require(len(raw) == 1322, "guest size")

    def digits(blob):
        return "[" + ",".join(map(str, blob)) + "]"

    return f"""import DigestHost.Controls

namespace DigestHost.Witness

def subject : Package := ⟨DirectoryHost.Witness.subject,
  ⟨⟨{digits(raw[:297])},{digits(raw[297:542])},{digits(raw[1084:])},"tool__tool_main"⟩,
   ⟨{digits(raw[542:839])},{digits(raw[839:1084])},{digits(raw[1084:])},"tool__tool_main"⟩⟩,
  ⟨{render(program["dispatch"])},{render(program["wrapper"])},{render(program["runner"])},
   {render(program["inner"])},{render(program["output"])}⟩,{program["limits"]}⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same

theorem result {{c r f e v}} (ok : verify subject c r f e = some v) :
    invoke (subject.suite.image c.k) c.k c.input c.arg.ptr c.arg.len r = some v :=
  guest ok

theorem success {{c xs}} (h : Installed c xs) (size : xs.length ≤ FileWrite.bodyCap) (f : Filter) :
    ∃ v, verify subject c {{}} f (expected c {{}} f (plan c)) = some v ∧
      invoke (template c.k) c.k c.input c.arg.ptr c.arg.len {{}} = some v ∧
      DirectoryHost.exposure v = .ok (digest c.k xs) := by
  rw [same]
  exact mandatory h size f

end DigestHost.Witness
""".encode()


RUN = (
    b"import Evidence\n#eval DigestHost.Controls.controls DigestHost.Witness.subject\n"
)


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_digest : DigestHost.linked DigestHost.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `DigestHost.Witness.accepted then `false_digest else n
  let statements""",
        )
        .replace(b'"digest-', b'"negative-')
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
        sha2 = library(table, "sha2")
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
            "--extern",
            f"sha2={sha2}",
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
    require(sha(program) == PINS["program.json"], "digest projection")
    fixed = capture(work)
    data = {
        "program.json": program,
        "live.jsonl": native(work),
        "image.bin": fixed[:1322],
        "fixed.jsonl": fixed[1322:],
    }
    data["Evidence.lean"] = literal(data)
    return data


LENGTHS = [
    0,
    1,
    2,
    3,
    7,
    31,
    32,
    54,
    55,
    56,
    57,
    63,
    64,
    65,
    110,
    111,
    112,
    113,
    127,
    128,
    129,
    257,
]


def answer(i, n):
    unit = bytes((37 * j + 11) % 256 for j in range(256))
    data = b"abc" if n == 3 else unit * (n // 256) + unit[: n % 256]
    return (hashlib.sha256 if i == 0 else hashlib.sha512)(data).digest()


def installed(raw):
    sizes = sorted(
        [*LENGTHS, 255, 256, 1024, 64512, 65535, 65536, 5242879, 5242880, 5242881]
    )
    want = (
        [i, n, *(answer(i, n) if n <= 5242880 else b"")]
        for i in range(2)
        for n in sizes
    )
    require(len(raw.splitlines()) == 62, "guest count")
    require(
        raw == b"".join(json.dumps(row).encode() + b"\n" for row in want),
        "guest mismatch",
    )


def samples():
    for i, j, m in itertools.product(range(2), range(28), range(4)):
        valid = j < len(LENGTHS)
        delivered = valid and m == 0
        output = answer(i, LENGTHS[j]) if valid else b""
        packed = (LENGTHS[j] + 2) * 2**32 + len(output) if delivered else 0
        code = (
            packed
            if delivered
            else -500
            if valid or j == 22
            else -413
            if j == 25
            else -400
        )
        row = [
            i,
            j,
            m,
            code,
            1,
            int(valid),
            int(delivered),
            packed,
            len(output) if delivered else 0,
            *output,
        ]
        runner = [0, 1, 3, 4, 7, 8, 14] if j == 22 else [0, 1, 2, 5, 6, 13, 8, 14]
        inner = (
            []
            if j == 22
            else [0, 1, 2, 4, 7, 8, 9, 10, 11, 16]
            if valid
            else [0, 1, 2, 5, 6, 11, 16]
        )
        writer = (
            []
            if not valid
            else [0, 1, 2, 3, 5, 7, 8, 9, 10, 11]
            if delivered
            else [0, 1, 2, 3, 6, 10, 11]
        )
        yield row, [[0, 1, 2], [0, 1, 2, 3], runner, inner, writer]


def model_rows(program):
    proj = json.loads(program)
    keys = ["dispatch", "wrapper", "runner", "inner", "output"]
    visited = [set() for _ in keys]
    edits = 0
    for row, frames in samples():
        for xs, key, edges in zip(frames, keys, visited, strict=True):
            for a, b in itertools.pairwise(xs):
                require(b in proj[key][a], "edge")
                edges.add((a, b))
        edits += 3 * (4 + 3 * row[5] + row[6]) + 3
        yield row
        yield from frames
    require(list(map(len, visited)) == [2, 3, 11, 12, 11] and edits == 5076, "coverage")
    yield [*(2 * len(proj[key]) for key in keys), 13, 6, edits]


def compare(paths, live, program):
    require(len(paths.splitlines()) == 1345, "probe count")
    require(len(live.splitlines()) == 224, "runtime count")
    require(
        live == b"".join(json.dumps(row).encode() + b"\n" for row, _ in samples()),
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
        reached = audit.closure(graph, "DigestHost." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.result",
        "DigestHost.guest DigestHost.stack DigestHost.verified FileWrite.returned",
    )
    connected(
        "Witness.accepted", "DigestHost.exact_package DirectoryHost.exact_package"
    )
    connected(
        "Witness.success",
        "DigestHost.mandatory DigestHost.ordinary DigestHost.decoded DigestHost.required DigestHost.exact_result DigestHost.complete KeyValue.placement KeyValue.unpack",
    )
    connected(
        "delivered",
        "DigestHost.packed DigestHost.failures DigestHost.computed DigestHost.valid_input FileWrite.exact_copy DigestHost.Standard.answer",
    )
    connected(
        "computed",
        "DigestHost.Standard.replay DigestHost.Standard.final_state DigestHost.Standard.scheduled DigestHost.Standard.unique DigestHost.Standard.parameters DigestHost.exact_chunks DigestHost.collects DigestHost.parsed",
    )
    connected(
        "sound",
        "DigestHost.Listing.compiled DigestHost.Listing.pending DigestHost.Listing.no_reply DigestHost.Listing.projection",
    )
    connected(
        "startup_trace",
        "DigestHost.observed DigestHost.exit_value DigestHost.bump_visible DigestHost.ordinary",
    )
    connected("copy_fault", "DigestHost.failed KeyValue.output")
    connected("Standard.limit", "DigestHost.minimal DigestHost.parsed")
    connected("wrong_method", "DigestHost.distinct")
    connected("oversize", "FileWrite.copy FileWrite.window")
