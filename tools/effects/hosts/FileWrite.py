"""Offline FileWrite witness generation and cross-checks."""

import itertools
import json
from pathlib import Path

import endpoint as model
from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

PINS = {
    "Bad.lean": "2fcf961caa795ffb2c310fd3939f521ca232a23ff8d66d2af65270dfa1f4b1ce",
    "Evidence.lean": "622247e6485f92d67c9752231d06158388cdda3d99f2a18a9becd685eb7046ab",
    "cases.jsonl": "58b821c1f8cda90e62ae9724c0a7e4f565ed138afb5f2d927a72997dc8f23721",
    "images.bin": "077708aeb04c777cf3fefa18e8416c2e9bfb8b5df448ed4ecdfec7912664eaa7",
    "live.txt": "65e828585c788711f8d65a2fe44da773a7052a457dfb86c5d9acb2db80d5238e",
    "write-closures.jsonl": "c160fa7530720fb7637ddbc40711297cf5b240f5b9cd4c6935f088bb760399b1",
    "write-dependencies.jsonl": "f6e02646f9d4976d90224b2621e55d955ecef53ec06f25860793b4e750184726",
    "write-statements.jsonl": "3de35804b07961fbcb2463b8a0258c97fbe0770705aa2e0dd2469bb89b43a135",
    "write.v9": "a18350e29f9523f2bf056ebcf4c135f01915aac84ad233f540e113b4a5ab2846",
}

LOGS = {
    "audit.log": b"Audited 76 theorems and 4584 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_write [planted, propext, Classical.choice, Quot.sound]\n",
    "controls.log": b"4433 guest histories matched the independent oracle\n",
    "fixture.log": b"352 host cases and 3 certified CLI refusals matched\n",
}

SOURCE = {"write": "proofs/lean/FileWrite/write.sigil"}

HOST = model.HOST


def literal(data):
    raw = data["images.bin"]
    require(len(raw) == 874, "image lengths")

    def digits(blob):
        return "[" + ",".join(str(x) for x in blob) + "]"

    return f"""import FileWrite.Controls

namespace FileWrite.Evidence
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def captured : Image :=
  ⟨{digits(raw[:297])},
   {digits(raw[297:579])},
   {digits(raw[579:])},
   "tool__tool_main"⟩

theorem accepted : check captured = true := by decide +kernel

theorem contract : Meets captured := sound accepted

theorem altered :
    check {{captured with executable := captured.executable.set 206 106}} = false ∧
    check {{captured with contract := []}} = false ∧
    check {{captured with entry := "other"}} = false := by decide +kernel

end FileWrite.Evidence
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_write : FileWrite.Meets {FileWrite.template with entry := "other"} :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `FileWrite.Evidence.contract then `false_write else n
  let statements""",
        )
        .replace(b'"write-', b'"negative-')
    )


def check_certificates(data):
    image = data["images.bin"]
    path = SOURCE["write"]
    cert = json.loads(data["write.v9"])
    require(
        cert["schema_version"] == 9
        and cert["formal"]["model_version"] == 9
        and cert["source_name"] == path
        and cert["effects_required"] == ["FFI", "FsIO", "Unsafe"]
        and cert["capability"]["solver_verified"] is True,
        "v9 context",
    )
    for field, blob in [
        ("source", b"\x00" + path.encode() + b"\x00" + bounded(Path(path))),
        ("wasm_inner", image[:297]),
        ("wasm_outer", image[297:579]),
    ]:
        require(
            cert[field + "_fingerprint"]
            == dict(algorithm="sha2-256", bytes=len(blob), hash=sha(blob)),
            field + " fingerprint",
        )
    require(
        image[547:579] == bytes.fromhex(sha(bytes.fromhex(bounded(HOST).decode()))),
        "profile requirement",
    )
    require(sha(image) == PINS["images.bin"], "image or contract")


def bodies():
    for n in range(5):
        for xs in itertools.product([0, 10, 13, 255], repeat=n):
            yield list(xs)


def live(raw):
    expected = [
        "create ff000a 0",
        "absent ff000a -403",
        "read ff000a -403",
        "sibling ff000a -403",
        "directory ff000a -500",
        "missing ff000a -404",
        "utf8 ff000a -400",
        "large +5242881 -413",
        "order +5242881 -413",
        "first +5242881 -400",
        "cap +5242880 0",
    ]
    expected.extend(f"overwrite {bytes(xs).hex()} 0" for xs in bodies())
    require(
        len(expected) == 352 and raw == ("\n".join(expected) + "\n").encode(),
        "live cases",
    )


def expected(xs, style):
    # Integer wire codes are local to Controls.lean. Derive every offer
    # from the committed prefix, independent of the Lean state machine.
    def chunk(bs):
        return [len(bs), *bs]

    events = [1000, 1001, *chunk(b"out/data")]
    trace = []
    content = [42]

    def result(code):
        return [style, code, *chunk(xs), *chunk(content), *trace, 999, *events]

    if style in (9, 10):
        code = -404 if style == 9 else -400
        events.extend([1002 if style == 9 else 1003, 1007, code, 0])
        return result(code)
    allow = style not in (7, 8)
    events.extend([1004, 7, 1005, 1, int(allow)])
    if allow:
        events.extend([1006, 1])
    if not allow or style in (11, 12):
        code = -500 if style == 12 else -403
        events.extend([1007, code, 1])
        trace = [code, 0]
        return result(code)
    turns = [
        [],
        [1, "retry", 1],
        ["retry", "retry", 2, 1],
        ["error"],
        [0],
        [1, "error"],
        [2, "retry", 0],
    ][style]
    events.extend([1008, 7])
    content = []
    code = 0
    while len(content) < len(xs):
        rest = xs[len(content) :]
        events.extend([1009, 7, *chunk(rest)])
        action = turns.pop(0) if turns else len(rest)
        if action == "retry":
            events.append(1011)
        elif action in ("error", 0):
            events.append(1013 if action == "error" else 1012)
            code = -500
            break
        else:
            delivered = rest[:action]
            events.extend([1010, 7, *chunk(delivered)])
            content.extend(delivered)
    events.extend([1014, 7, 1015, code])
    trace = [code, 0 if code else len(xs)]
    return result(code)


def sessions(raw):
    lines = raw.splitlines()
    require(len(lines) == 4433, "schedule coverage")
    for blob, (xs, style) in zip(
        lines, itertools.product(bodies(), range(13)), strict=True
    ):
        require(encode(expected(xs, style)) == blob, "session differs")


def exercise(work, inputs):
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
        not command([*args, work / "probe.rs", "-o", probe]), "unexpected build output"
    )
    image = command([probe, "capture"], work)
    require(sha(image) == PINS["images.bin"], "compiler or descriptor mismatch")
    with (work / "reviewed.bin").open("xb") as out:
        out.write(image)
    # Keep the original logical source name in the isolated CLI workspace.
    src = SOURCE["write"]
    staged = work / src
    staged.parent.mkdir(parents=True)
    staged.write_bytes(inputs["write.sigil"])

    def cli(args, err=None):
        obj = json.loads(
            command(
                [CLI, *args, "--host-profile", "ephemeral", "--json"],
                work,
                int(err is not None),
            )
        )
        require(
            obj["schema_version"] == 2 and obj["command"] == args[0], "CLI response"
        )
        if err:
            require(
                obj["status"] == "error"
                and [x["code"] for x in obj["diagnostics"]] == [err],
                "wrong refusal",
            )
            return obj["diagnostics"][0]["message"]
        require(obj["status"] == "ok", "CLI check")
        return obj["data"]

    check = cli(["check", src, "--cert", "write.v9", "--emit-wasm", "inner.bin"])
    cert = bounded(work / "write.v9", 16384)
    require(
        sha(cert) == PINS["write.v9"]
        and json.loads(cert) == check["certificate"]
        and check["solver_verified"] is True
        and bounded(work / "inner.bin") == image[:297],
        "certificate disagreement",
    )
    data = {"images.bin": image, "write.v9": cert}
    check_certificates(data)
    data["live.txt"] = command([probe, "exercise"], work)
    live(data["live.txt"])
    # Use a separate existing guest's fresh certificate for a mismatch.
    command(
        [
            CLI,
            "check",
            "tools/task036_csv_header.sigil",
            "--host-profile",
            "ephemeral",
            "--json",
            "--cert",
            work / "other.v9",
        ]
    )
    payload = bounded(work / "out/data")
    for grant, cert, err in [
        ([], "write.v9", "R816"),
        (["--fs", "out"], "write.v9", "R803"),
        (["--fs", "out"], "other.v9", "R819"),
    ]:
        msg = cli(
            [
                "forge",
                src,
                "--cert",
                cert,
                "--input-hex",
                b"out/data\xff\x00\x0a".hex(),
                *grant,
            ],
            err,
        )
        if err == "R803":
            require(
                msg == "tool trapped: tool returned error (403)",
                "expected write denial",
            )
        require(bounded(work / "out/data") == payload, "changed CLI file")
    require(staged.read_bytes() == inputs["write.sigil"], "staged source drift")
    data["fixture.log"] = LOGS["fixture.log"]
    return data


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
    check_certificates(data)
    sessions(data["cases.jsonl"])
    live(data["live.txt"])


def produce(work, inputs):
    data = exercise(work, inputs)
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


RUN = b"import Evidence\n#eval FileWrite.Controls.observations\n"


def links(graph, statements, provider):

    required = {
        "FileWrite." + n
        for n in [
            "correct",
            "sound",
            "exact_return",
            "stack",
            "required_guest",
            "frame_args",
            "input_decoded",
            "completes_call",
            "admitted",
            "completes",
            "required",
            "success",
            "no_rollback",
            "failure",
            "denial",
            "transferred",
            "every_cut",
            "post",
            "accumulate",
            "cut",
            "accounted",
            "frame",
            "Evidence.accepted",
        ]
    }
    require(
        required <= audit.closure(graph, "FileWrite.Evidence.contract"),
        "disconnected contract",
    )
    require(
        {"FileWrite.realize", "FileWrite.conforms", "FileWrite.stopped"}
        <= audit.closure(graph, "FileWrite.stopped_realizable"),
        "disconnected handle semantics",
    )
