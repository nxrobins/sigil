"""Offline DirectoryHost witness generation and cross-checks."""

import itertools
import json
from pathlib import Path

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "57933c04020ed068743e413ac95e76efda60ff37dd65b78ef6f2d5585f9c736c",
    "Evidence.lean": "f02941c1402051ff490a32ac8837979fcd3d59c5324208425e9c6e2394f74c97",
    "directory-closures.jsonl": "7e05165ce01de3cf1ffc1d06ef357355c79799705c166050fb4e484975534a62",
    "directory-dependencies.jsonl": "2b29f6bdb6b5b602d4b1125d78afa785aef126ee5fef5a8d7493584b8028a715",
    "directory-statements.jsonl": "09030cac956a5c1aec15b6f99a624f5cc4945d07f505821acc4a5dd55bf9a3b3",
    "image.bin": "fde5d4436c728dc73aca47f1762ed6c80cdd980f13164c81f64e679ddffa590a",
    "live.jsonl": "0f250f540f2e9a5422909086c176e0c0afb9a87f15017774478a76ccf0b2eedb",
    "paths.jsonl": "e8d9adec2044b09e15c54d8840c206d2fecf0767ea32efda6d478d377849ff61",
    "program.json": "af7619977d6c361ee46f4b5700d996d1625d8cbf033ce022243ae71584fc7afb",
}

LOGS = {
    "audit.log": b"Audited 1653 theorems and 19996 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_directory [planted, propext, Quot.sound]\n",
    "controls.log": b"120 model and Rust comparisons, 12 native cap cases, 8 fixed guest calls, 3984 history edits, 192 graph edits, 8 binding and 10 identity edits matched\n",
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
    require(len(raw) == 812, "guest size")

    def digits(blob):
        return "[" + ",".join(map(str, blob)) + "]"

    return f"""import DirectoryHost.Controls

namespace DirectoryHost.Witness

def subject : Package := ⟨HttpShim.Witness.subject,
  ⟨{digits(raw[:297])},{digits(raw[297:536])},{digits(raw[536:])},"tool__tool_main"⟩,
  {render(program["runner"])},{render(program["graph"])},{program["limits"]}⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem same : subject = canonical := rfl
theorem accepted : linked subject = true := exact_package.mpr same

theorem result {{w c a r e d v}} (ok : verify subject w c a r e = some (d,v)) :
    invoke subject.image w c.input c.arg.ptr c.arg.len a r = some v :=
  guest ok

theorem success {{w c q b r}} (auth : Authorized w c q) (safe : Valid w q b)
    (ready : Ready c.input) (done : b.eof = true)
    (enough : KeyValue.Enough c.input r (render b.names)) :
    let route := Route.allowed q (.opened b)
    ∃ v, verify subject w c (.opened b) r (expected c r route) = some (route,v) ∧
      invoke subject.image w c.input c.arg.ptr c.arg.len (.opened b) r = some v ∧
      exposure v = .ok (render b.names) := by
  rw [same]
  exact required auth safe ready done enough

end DirectoryHost.Witness
""".encode()


RUN = b"import Evidence\n#eval DirectoryHost.Controls.controls DirectoryHost.Witness.subject\n"


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_directory : DirectoryHost.linked DirectoryHost.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `DirectoryHost.Witness.accepted then `false_directory else n
  let statements""",
        )
        .replace(b'"directory-', b'"negative-')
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
    require(sha(program) == PINS["program.json"], "directory projection")
    data = {
        "program.json": program,
        "live.jsonl": native(work),
        "image.bin": capture(work),
    }
    data["Evidence.lean"] = literal(data)
    return data


NAMES = {
    9: [],
    10: [[122], [255], [10]],
    11: [],
    12: [[122], [97], [115, 117, 98]],
    13: [[90], [97], [65], [46, 97]],
    14: [[255], [254], [239, 191, 189]],
    15: [[241, 144, 128, 128], [128], [240, 144, 128, 128]],
    16: [[97, 10, 98]],
    17: [[97], [98]],
    18: [[10], [122, 10], [10, 97]],
    19: [[195, 169], [101, 204, 129]],
    20: [[192, 128], [193], [194, 127], [194, 128], [223, 191]],
    21: [[224, 159, 128], [224, 160, 128], [237, 160, 128], [237, 159, 191]],
    22: [
        [240, 143, 191, 191],
        [240, 144, 128, 128],
        [244, 143, 191, 191],
        [244, 144, 128, 128],
        [245, 140, 128, 128],
    ],
    23: [[241, 128, 65], [242, 128, 128, 65], [237, 128], [230], [241, 128, 128]],
    24: [[46, 104], [32], [9], [13, 10], [92], [127]],
    25: [[34], [239, 187, 191], [226, 128, 168], [97, 13]],
    26: [[100], [100], [100]],
    27: [[97, 97], [97], [97, 97, 97], [98]],
    28: [[224, 160, 10], [244, 143, 191], [127, 128], [195, 169, 255]],
    29: [
        [254],
        [224, 160, 10],
        [241, 128, 128, 65],
        [10, 10],
        [194, 128],
        [46, 104],
        [239, 191, 189],
    ],
}

CAP = 5 * 1024 * 1024


def sample(k, m):
    caller = [0, 1, 2, 5, 6, 13, 8, 14] if k else [0, 1, 3, 4, 7, 8, 14]
    prefix = [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13]
    attempt = [*prefix, 14, 21, 23, 24, 25, 26]
    n = len(NAMES.get(k, [])) if k < 30 else 20480 + int(k != 30)
    data = b""
    size = 0
    if k <= 8:
        blocks = [
            [],
            *([[0, 1, 2, 5, 64, 65, 82]] * 5),
            [0, 1, 2, 4, 6, 7, 8, 10, 79, 63, 64, 65, 82],
            [*prefix, 15, 16, 18, 19, 20, 74, 73, 63, 64, 65, 82],
            [*attempt, 28, 80, 72, 74, 63, 64, 65, 82],
        ][k]
        code = [-500, -400, -400, -413, -400, -400, -404, -403, -404][k]
    else:
        # The three native size cases use short unique ASCII names.
        # For those, inspect counters and cap arithmetic without expanding
        # a huge list of repeated MIR edges or a multi-megabyte Lean term.
        if k >= 30:
            size = 20480 * 255 + (1 if k > 30 else 0) - (1 if k == 31 else 0) + n - 1
            require(size == CAP + k - 31, "cap oracle")
            blocks = None
        else:
            blocks = (
                attempt
                + [27, 29, 30]
                + [31, 32, 34, 35, 36, 39, 40, 41, 42, 43, 44, 30] * n
            )
            if k < 11:
                blocks.extend([31, 32, 34, 35, 37, 38, 72, 74, 63, 64, 65, 82])
            else:
                blocks.extend(
                    [31, 33, 45, 46, 47, 48, 49, 50, 56, 57, 59, 60, 61, 62, 65, 82]
                )
                data = "\n".join(
                    sorted(bytes(x).decode("utf8", "replace") for x in NAMES[k])
                ).encode()
                size = len(data)
        code = (
            -413
            if size > CAP
            else -500
            if k < 11 or m in [1, 2] or (m == 3 and size)
            else 2**32 + size
        )
    copy = k >= 11 and size <= CAP
    row = [
        k,
        m,
        code,
        int(k >= 6),
        int(k >= 8),
        n,
        int(k >= 11),
        int(k in [9, 10]),
        int(k >= 9),
        int(k == 7),
        int(copy),
        size if copy else 0,
        *data,
    ]
    return row, caller, blocks


def samples(n):
    for k, m in itertools.product(range(n), range(4)):
        yield sample(k, m)


def model_rows(program):
    proj = json.loads(program)
    visited = [set(), set()]
    edits = 0
    for row, o, i in samples(30):
        k = row[0]
        for j, (xs, key) in enumerate([(o, "runner"), (i, "graph")]):
            for a, b in itertools.pairwise(xs):
                require(b in proj[key][a], "edge")
                visited[j].add((a, b))
        events = (
            2
            if k <= 5
            else 3
            if k == 6
            else 5
            if k <= 8
            else 8 + len(NAMES[k]) + 2 * (k >= 11)
        )
        edits += 3 * events + 3
        yield row
        yield o
        yield i
    require(list(map(len, visited)) == [11, 69] and edits == 3984, "coverage")
    require(58 in proj["graph"][57] and 74 in proj["graph"][58], "size branch")
    yield [28, 164, 8, 10, edits]


def compare(paths, live, program):
    require(len(paths.splitlines()) == 361, "probe count")
    require(len(live.splitlines()) == 132, "runtime count")
    require(
        live == b"".join(json.dumps(row).encode() + b"\n" for row, _, _ in samples(33)),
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
    compare(data["paths.jsonl"], data["live.jsonl"], data["program.json"])


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "DirectoryHost." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.result",
        "DirectoryHost.guest DirectoryHost.stack DirectoryHost.verified FileWrite.returned",
    )
    connected("Witness.accepted", "DirectoryHost.exact_package HttpShim.exact_package")
    connected(
        "Witness.success",
        "DirectoryHost.required DirectoryHost.pack_ok DirectoryHost.opened DirectoryHost.complete KeyValue.placement KeyValue.unpack",
    )
    connected(
        "authorized_entry",
        "DirectoryHost.prefix_entries DirectoryHost.mediated DirectoryHost.opened ReadProvider.chosen ReadProvider.ancestor ReadProvider.protected_prefix",
    )
    connected(
        "once",
        "DirectoryHost.sound DirectoryHost.before DirectoryHost.no_early DirectoryHost.Listing.compiled DirectoryHost.Listing.cycle DirectoryHost.Listing.reads",
    )
    connected(
        "only_trace",
        "DirectoryHost.denied DirectoryHost.diagnostic ReadProvider.decoded",
    )
    connected(
        "partial_failure",
        "DirectoryHost.counted DirectoryHost.sound DirectoryHost.collect",
    )
    connected("oversized", "DirectoryHost.sound DirectoryHost.render")
    connected("failed_copy", "DirectoryHost.verified KeyValue.output")
    connected(
        "delivered",
        "DirectoryHost.pack_ok DirectoryHost.failures DirectoryHost.bad_text DirectoryHost.opened DirectoryHost.output_codes HttpShim.bounds",
    )
    connected(
        "bound",
        "DirectoryHost.size DirectoryHost.joined DirectoryHost.loss_size DirectoryHost.span_bound",
    )
    connected(
        "stable", "DirectoryHost.permutation DirectoryHost.ordered DirectoryHost.unique"
    )
    connected("requested", "FileWrite.exact_copy HttpHost.readText")
