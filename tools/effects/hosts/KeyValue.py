"""Offline KeyValue witness generation and cross-checks."""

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
    "Bad.lean": "9bcadead801dd91b5de252da7c471c232fd8bbd11a69cc0c452bd044b8d56450",
    "Evidence.lean": "02cc8ead151c2d5e927df4feb2c1af0c3ff367a83fd5fdba9766c7b60e66334c",
    "cases.jsonl": "c77abdf3a65870e3f328d20110dc97b0d8880814e0706193f63975c6bf907b11",
    "delete.v9": "2d8fdae0bf5dde8f699585058c6ec32ca20f25176bff8d5f300bbf6fbef85c36",
    "get.v9": "1ee23ab86954c760e4a38be92889377b95cbfc99daf6e782b210ec3041686dc0",
    "images.bin": "8b7e58066a36804e3bf4ed6771660e364f03e7aa5287cf98916198e14d09a4b1",
    "kv-closures.jsonl": "b421c1961d0b2ec2bffeb9f7807272eabdbe7fee4381994aa88287bd5a2a5e94",
    "kv-dependencies.jsonl": "ed025cbdf039cc63f159e3b754236d2ccf341b6279fde5c157158c8725ff6c49",
    "kv-statements.jsonl": "5dbeeceda9947673544a6d9958418e056e2f3de54dd1e0cd4ad905beeb947b5d",
    "live.jsonl": "bbcd6455033731ddba1c7024255002da3f3b15c0ec489537cc93ee3a4dbb21db",
    "put.v9": "c01bcbbdf305bdd2dcc426846fef63a601b0c2bd7dcbc6ea71e0f42df27c4eea",
}

LOGS = {
    "audit.log": b"Audited 88 theorems and 4629 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_kv [planted, propext, Classical.choice, Quot.sound]\n",
    "controls.log": b"5456 guest histories and 341 cross-call sequences matched\n",
    "fixture.log": b"361 certified CLI cases matched including grant order and stale certificate refusals\n",
}

SOURCE = {k: f"proofs/lean/KeyValue/{k}.sigil" for k in ("put", "get", "delete")}

HOST = model.HOST


def literal(data):
    raw = data["images.bin"]
    require(len(raw) == 2241, "image lengths")

    def digits(blob):
        return "[" + ",".join(str(x) for x in blob) + "]"

    def guest(offset, size):
        return f'⟨{digits(raw[offset : offset + 297])},{digits(raw[offset + 297 : offset + 297 + size])},spec,"tool__tool_main"⟩'

    return f"""import KeyValue.Controls

namespace KeyValue.Evidence
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def spec : Bytes := {digits(raw[1761:])}
def captured : Trio :=
  ⟨{guest(0, 307)},
   {guest(604, 280)},
   {guest(1181, 283)}⟩

theorem accepted : check captured = true := by decide +kernel
theorem contract : Meets captured := sound accepted
theorem possible :
    ∃ r, series captured (Example.packet [255,0,10]) Example.permissions Example.service
      Example.base = some r ∧ Expected (Example.packet [255,0,10]) Example.base Example.slot r :=
  Example.witness accepted

theorem altered :
    check {{captured with writer := captured.remover}} = false ∧
    check {{captured with reader := {{captured.reader with contract := []}}}} = false ∧
    check {{captured with remover := {{captured.remover with entry := "other"}}}} = false := by
  decide +kernel

end KeyValue.Evidence
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_kv : KeyValue.Meets {KeyValue.standard with writer := KeyValue.standard.reader} :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `KeyValue.Evidence.contract then `false_kv else n
  let statements""",
        )
        .replace(b'"kv-', b'"negative-')
    )


def modules(raw, name):
    start, size = {"put": (0, 307), "get": (604, 280), "delete": (1181, 283)}[name]
    return raw[start : start + 297], raw[start + 297 : start + 297 + size]


def check_certificates(data):
    raw = data["images.bin"]
    for name, path in SOURCE.items():
        cert = json.loads(data[name + ".v9"])
        inner, outer = modules(raw, name)
        effects = (["Alloc"] if name == "get" else []) + ["FFI", "KvIO", "Unsafe"]
        require(
            cert["schema_version"] == 9
            and cert["formal"]["model_version"] == 9
            and cert["source_name"] == path
            and cert["effects_required"] == effects
            and cert["capability"]["solver_verified"] is True,
            "v9 context",
        )
        for field, blob in [
            ("source", b"\x00" + path.encode() + b"\x00" + bounded(Path(path))),
            ("wasm_inner", inner),
            ("wasm_outer", outer),
        ]:
            require(
                cert[field + "_fingerprint"]
                == dict(algorithm="sha2-256", bytes=len(blob), hash=sha(blob)),
                field + " fingerprint",
            )
        require(
            inner[-32:]
            == outer[-32:]
            == bytes.fromhex(sha(bytes.fromhex(bounded(HOST).decode()))),
            "profile requirement",
        )
    require(sha(raw) == PINS["images.bin"], "image or contract")


def bodies():
    for n in range(5):
        for xs in itertools.product([0, 10, 13, 255], repeat=n):
            yield list(xs)


def expected(xs, style):
    # Independent reconstruction of each request, committed change, reply,
    # guest bytes and exit instrumentation. Codes mirror Controls.entry.
    def chunk(b):
        return [-1] if b is None else [len(b), *b]

    ptr = 1028 + (len(xs) if style <= 6 else 0)
    tail = [55, 66, 77, 88]
    current = [42] if style <= 6 else None if style in (11, 13) else xs
    tmp = [99]
    allowed = style not in (6, 10, 15)
    events = [120, 121, 2 if allowed else -1, 2, 0, 255]

    def add(*args):
        events.extend([2, *args])

    code = 0
    count = 0
    if not allowed:
        code = -403
    elif style <= 5:
        add(105)
        if style == 5:
            code = -500
        else:
            add(106)
            tmp = []
            turns = [[1, "retry", 1], [0], [1, "error"], [], []][style]
            while len(tmp) < len(xs):
                rest = xs[len(tmp) :]
                add(107, 2, *chunk(rest))
                action = turns.pop(0) if turns else len(rest)
                if action == "retry":
                    add(109)
                elif action in ("error", 0):
                    add(111 if action == "error" else 110)
                    code = -500
                    break
                else:
                    part = rest[:action]
                    add(108, 2, *chunk(part))
                    tmp += part
            add(112, 2)
            add(113, code)
            if code == 0:
                add(114)
                if style in (3, 4):
                    add(116)
                    if style == 3:
                        add(117)
                        tmp = None
                    code = -500
                else:
                    add(115)
                    current, tmp = tmp, None
                    count = len(xs)
    elif style <= 11:
        add(100)
        if style in (8, 11):
            add(101, 0, *chunk(xs[:2] if style == 8 else []))
            code = -404
        else:
            add(101, 1, *chunk(xs))
            ptr += len(xs)
            add(102, ptr)
            add(103, ptr)
            if style == 9:
                code = -500
            else:
                add(104, 1028, *chunk(xs))
                tail[: len(xs)] = xs
                code = (1028 << 32) + len(xs)
                count = len(xs)
    else:
        add(118)
        if style == 13:
            code = -404
        elif style == 14:
            code = -500
        else:
            add(119)
            current = None
    if code < 0 and allowed:
        count = -1
    return [
        style,
        code,
        ptr,
        *chunk(xs),
        *chunk(current),
        *chunk(tmp),
        *chunk(tail),
        *events,
        122,
        code,
        count,
    ]


def sessions(raw):
    lines = raw.splitlines()
    require(len(lines) == 5456, "schedule coverage")
    for blob, (xs, style) in zip(
        lines, itertools.product(bodies(), range(16)), strict=True
    ):
        require(encode(expected(xs, style)) == blob, "session differs")


def scenarios():
    for idx, body in enumerate(itertools.islice(bodies(), 85)):
        label = b"db" + idx.to_bytes(2, "big")
        for name in ["put", "get", "delete", "get"]:
            yield (
                name,
                label + (bytes(body) if name == "put" else b""),
                ("db=a", "db=b") if name == "get" else (),
                () if name == "get" else ("db=a", "db=b"),
                False,
            )
    label = b"db\x00\xff"
    read = ("db=a",)
    write = ("db=b", "db=a")
    # A read grant never implies write, even for the same physical store.
    yield "get", label, (), (), False
    yield "put", label + b"X", read, (), False
    yield "delete", label, read, (), False
    yield "put", label + b"old", (), read, False
    yield "put", label + b"Y", (), write, False
    yield "get", label, read, (), False
    yield "get", label, write, (), False
    yield "get", b"xy" + label[2:], ("xy=a",), (), False
    yield "get", label, ("xy=a",), (), False
    yield "put", label + b"new", (), read, True
    yield "delete", label, (), read, True
    yield "get", label, read, (), True
    yield "get", label, read, (), False
    yield "put", label + b"new", (), read, False
    yield "get", label, read, (), False
    yield "get", b"\xff\x00", (), (), False
    yield "put", b"db", (), read, False
    yield "get", b"db" + b"x" * 1025, (), (), False
    yield "get", b"db" + b"x" * 1024, read, (), False
    yield "delete", label, (), read, False
    yield "get", label, ("db=b",), (), False


def samples():
    files = {"a": {}, "b": {}}
    for name, arg, reads, writes, stale in scenarios():
        cert = ("delete" if name != "delete" else "get") if stale else name
        grant = reads if name == "get" else writes
        dest = next((g[-1] for g in grant if g[:2].encode() == arg[:2]), None)
        key = arg[2:4] if name == "put" else arg[2:]
        leaf = sha(key) + ".kv"
        code = 0
        answer = b""
        if stale:
            code = "R819"
        elif arg.startswith(b"\xff") or (name == "put" and len(arg) < 4):
            code = -400
        elif len(key) > 1024:
            code = -413
        elif not dest:
            code = -403
        elif name == "put":
            files[dest][leaf] = arg[4:]
        elif leaf not in files[dest]:
            code = -404
        elif name == "get":
            answer = files[dest][leaf]
        else:
            del files[dest][leaf]
        yield [
            name,
            arg.hex(),
            list(reads),
            list(writes),
            cert,
            code,
            answer.hex(),
            {d: {k: b.hex() for k, b in f.items()} for d, f in files.items()},
        ]


def live(raw):
    rows = raw.splitlines()
    require(len(rows) == 361, "live coverage")
    for got, want in zip(rows, samples(), strict=True):
        require(got == encode(want), "live cases")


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
        not command([*args, work / "capture.rs", "-o", probe]),
        "unexpected build output",
    )
    image = command([probe], work)
    require(sha(image) == PINS["images.bin"], "compiler or descriptor mismatch")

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

    data = {"images.bin": image}
    for name, src in SOURCE.items():
        staged = work / src
        staged.parent.mkdir(parents=True, exist_ok=True)
        with staged.open("xb") as out:
            out.write(inputs[staged.name])
        key = name + ".v9"
        check = cli(["check", src, "--cert", key, "--emit-wasm", name + ".inner"])
        cert = bounded(work / key, 16384)
        require(
            sha(cert) == PINS[key]
            and json.loads(cert) == check["certificate"]
            and check["solver_verified"] is True
            and bounded(work / (name + ".inner")) == modules(image, name)[0],
            "certificate disagreement",
        )
        data[key] = cert
    check_certificates(data)
    for d in ("a", "b"):
        (work / d).mkdir(mode=0o700)
    observations = []
    for name, arg, reads, writes, cert, code, answer, files in samples():
        argv = [
            "forge",
            SOURCE[name],
            "--cert",
            cert + ".v9",
            "--input-hex",
            arg,
            "--fuel",
            "0",
        ]
        for flag, grants in [("--kv", reads), ("--kv-write", writes)]:
            for grant in grants:
                argv.extend([flag, grant])
        error = ("R819" if code == "R819" else "R803") if code else None
        reply = cli(argv, error)
        if code:
            if error == "R803":
                require(
                    reply == f"tool trapped: tool returned error ({-code})",
                    "ABI status",
                )
            output = ""
        else:
            require(
                reply["fuel_consumed"] == 0
                and reply["wasm_bytes"] == len(modules(image, name)[1]),
                "unexpected guest",
            )
            output = reply["output_hex"]
        disk = {
            d: {f.name: bounded(f, 1024).hex() for f in (work / d).iterdir()}
            for d in ("a", "b")
        }
        require(output == answer and disk == files, "CLI output or persistent state")
        observations.append(
            encode([name, arg, reads, writes, cert, code, output, disk]) + b"\n"
        )
    for src in SOURCE.values():
        require(bounded(work / src) == inputs[Path(src).name], "staged source drift")
    data["live.jsonl"] = b"".join(observations)
    live(data["live.jsonl"])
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
    live(data["live.jsonl"])


def produce(work, inputs):
    data = exercise(work, inputs)
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


RUN = b"import Evidence\n#eval KeyValue.Controls.observations KeyValue.Evidence.captured\n"


def links(graph, statements, provider):

    required = {
        "KeyValue." + n
        for n in [
            "sound",
            "exact_result",
            "stack",
            "Packet.slices",
            "Packet.decoded",
            "ordered",
            "Packet.authorized",
            "selected_iff",
            "every_cut",
            "untouched",
            "read_cut",
            "put_cut",
            "staged_prefix",
            "delete_cut",
            "failed_at_cut",
            "holds",
            "roundtrip",
            "put_success",
            "complete_read",
            "read_only",
            "delete_success",
            "placement",
            "unpack",
            "Evidence.accepted",
        ]
    }
    require(
        required | {"FileWrite.conforms", "FileWrite.cut", "FileWrite.success"}
        <= audit.closure(graph, "KeyValue.Evidence.contract"),
        "disconnected contract",
    )
    require(
        {
            "KeyValue.Example.witness",
            "KeyValue.holds",
            "KeyValue.Example.valid",
            "KeyValue.Example.available",
        }
        <= audit.closure(graph, "KeyValue.Evidence.possible"),
        "disconnected witness",
    )
