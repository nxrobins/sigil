"""Offline HttpHost witness generation and cross-checks."""

import json
from pathlib import Path

import endpoint as model
from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

PINS = {
    "Bad.lean": "9c3e18647f4a5cee8624b553cfd462fc1a4d44d9a1e00018dc17d655456d01fa",
    "Evidence.lean": "d5458b0796a8919d298b772577e5a46bd04edadf86ca5d30b079f69666f1ab2c",
    "cases.jsonl": "2829452fd962fcb2771a3e63d97cbd8411d3ee454adbfd705ce6669778264508",
    "get.v9": "eb48624a261f7e390fae7cfc4cce94f9eba6d7f42e5d8afec4451564417e7d70",
    "hdrs.v9": "14a7e45cd021804ddf56cad194d719729b4775736b49f7a31c74ef853db12524",
    "http-closures.jsonl": "5189bc1c3e89f4fdbb5af25491c8af732d9d10eeacc650f75ea7bbf9d348f222",
    "http-dependencies.jsonl": "3d36c298440b87f5bedcce326478c22c7e12a9d51fdebbf4941c93bc21ca2c16",
    "http-statements.jsonl": "d4bb36decbf985e857d9e1d66b6d47d3610b27d36e4f46ec3f1cab8d57e4f236",
    "images.bin": "800cac4a4c41c28d8406f620baef28619026cd0973bc26e68956801228c8ffa7",
    "live.jsonl": "cd9d57e5570bf2d32295f9d479dcd7c392d6646e687b6e15b954a0227ade8a0f",
    "post.v9": "a708211dd1096534454e5f027cab1795401a6ea7d31b492a3b41dcc129ffd93a",
    "secret.v9": "8f87c24e6ceae4e3d37b183f520591317898686040b5edcbae68ebff96bc5875",
}

LOGS = {
    "audit.log": b"Audited 79 theorems and 5918 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_http [planted, propext, Classical.choice, Quot.sound]\n",
    "controls.log": b"6420 distinct simulated histories matched including output and attempted sends\n",
    "fixture.log": b"90 CLI refusals matched with no network requests required\n",
}

SOURCE = {
    k: f"proofs/lean/HttpHost/{k}.sigil" for k in ("get", "post", "hdrs", "secret")
}

HOST = model.HOST


def literal(data):
    raw = data["images.bin"]
    require(len(raw) == 2978, "image lengths")

    def digits(blob):
        return "[" + ",".join(str(x) for x in blob) + "]"

    def guest(offset, size):
        return f'⟨{digits(raw[offset : offset + 297])},{digits(raw[offset + 297 : offset + 297 + size])},spec,"tool__tool_main"⟩'

    return f"""import HttpHost.Controls

namespace HttpHost.Evidence
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def spec : KeyValue.Bytes := {digits(raw[2343:])}
def captured : Suite :=
  ⟨{guest(0, 240)},
   {guest(537, 283)},
   {guest(1117, 315)},
   {guest(1729, 317)}⟩

theorem accepted : check captured = true := by decide +kernel
theorem contract : Meets captured := sound accepted
theorem success : Required captured := sufficient accepted
theorem private_view : PrivateView captured := confidential accepted
theorem authority : Origin captured := origin accepted

theorem altered :
    check {{captured with get := captured.post}} = false ∧
    check {{captured with post := {{captured.post with contract := []}}}} = false ∧
    check {{captured with hdrs := captured.secret}} = false ∧
    check {{captured with secret := {{captured.secret with entry := "other"}}}} = false := by
  decide +kernel

end HttpHost.Evidence
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_http : HttpHost.Meets {HttpHost.standard with get := HttpHost.standard.secret} :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HttpHost.Evidence.contract then `false_http else n
  let statements""",
        )
        .replace(b'"http-', b'"negative-')
    )


def modules(raw, name):
    start, size = {
        "get": (0, 240),
        "post": (537, 283),
        "hdrs": (1117, 315),
        "secret": (1729, 317),
    }[name]
    return raw[start : start + 297], raw[start + 297 : start + 297 + size]


def check_certificates(data):
    raw = data["images.bin"]
    for name, path in SOURCE.items():
        cert = json.loads(data[name + ".v9"])
        inner, outer = modules(raw, name)
        effects = ["Alloc", "FFI", "NetIO", "Unsafe"]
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


def scenario(k, status, hops, j):
    header = ["x:{{secret:tag}}", " \r\n ", "bad", "x:{{secret:tag"]
    blob = header[j - 10 if 11 <= j <= 13 else 0] if k >= 2 else ""
    bump = 22 + (2 if k else 0) + len(blob)
    length = bump + (0 if j == 28 else 3)
    req = []
    beats = -1
    read = 0

    def row(code, advance=0, answer=()):
        return [
            k,
            status,
            hops,
            j,
            code,
            bump + advance,
            length,
            len(answer),
            *answer,
            beats,
            read,
            len(req) // 4,
            *req,
        ]

    if j == 8:
        return row(-403)
    if k == 3 and j in (9, 10):
        return row(-403 if j == 9 else -500)
    if k >= 2 and (j == 12 or (j == 13 and k == 3)):
        return row(-400)
    if j in (18, 19):
        return row(-502)
    fields = 0 if k < 2 or j == 11 else 1 if k == 3 else 3 if j == 13 else 2
    beats = 0
    post = int(k != 0)
    outcome = -310
    for i in range(6):
        req.extend([int(i != 0), post, post * 2, fields])
        code = status if i < hops else 200
        if j in (14, 15):
            outcome = -502
            break
        if code < 300:
            read = 1
            beats += 1
            outcome = -502 if j in (16, 17) else 0
            break
        if code >= 400:
            outcome = -code
            break
        if j == 1:
            outcome = -502
            break
        if fields:
            outcome = -403
            break
        if j == 2:
            outcome = -502
            break
        if code in (301, 302, 303):
            post = 0
        if j in (3, 4, 5) or (j == 6 and post) or (j == 7 and not post):
            outcome = -403
            break
        beats += 1
    if 20 <= j <= 27 and j - 20 <= beats:
        return row(-502)
    if outcome:
        return row(outcome)
    if 28 <= j <= 30:
        return row(-500, 3 if j == 30 else 0)
    return row((bump << 32) + 3, 3, [0, 255, 1])


def histories():
    for k in range(4):
        for status in range(300, 400):
            if status in (301, 307, 399):
                continue
            for j in (0, 1, 5, 6, 7, 11):
                yield scenario(k, status, 1, j)
        for status in (100, 200, 299, 301, 307, 399, 400, 404, 429, 500, 599):
            for hops in (1, 5, 6):
                for j in range(31):
                    yield scenario(k, status, hops, j)


def sessions(raw):
    rows = raw.splitlines()
    require(len(rows) == 6420, "schedule coverage")
    for actual, expected in zip(rows, histories(), strict=True):
        require(json.loads(actual) == expected, "session differs")


def scenarios():
    # No positive network cases. Even a well-formed destination is denied
    # at the gate, mismatches the host or fails local preparation.
    url = "http://api.invalid:808"
    assert len(url) == 22
    for name in SOURCE:
        text = url + ("" if name == "get" else "xy")
        for grant in ("other.invalid", "*.other.invalid", "*invalid"):
            yield name, text, grant, name, -403
        yield name, text, None, name, "R816"
        for other in SOURCE:
            if other != name:
                yield name, text, "other.invalid", other, "R819"
        for malformed in (
            "",
            "?",
            "---",
            "not a URL",
            "file:///fixture",
            "data:,hello",
            "ftp://api.invalid:808/",
            "http://[",
        ):
            yield name, malformed, "other.invalid", name, -400
        if name == "get":
            yield name, "x" * 65536, "other.invalid", name, -400
            yield name, "x" * 65537, "other.invalid", name, -413
        if name in ("hdrs", "secret"):
            for header in (
                "bad",
                "  a\r\n",
                "valid:value\nbroken",
                " " * 8191 + "x",
                " " * 8193,
            ):
                code = -431 if len(header) > 8192 else -400
                yield name, text + header, "api.invalid", name, code
                yield name, text + header, "other.invalid", name, -403
            yield name, url, "api.invalid", name, -431
            yield name, url + "x", "api.invalid", name, -431
        if name == "secret":
            for header in (
                "x:{{secret:tag}}",
                "{{secret:tag}}",
                "bad\nx:{{secret:tag}}",
                "x:{{secret:tag",
            ):
                yield (
                    name,
                    text + header,
                    "api.invalid",
                    name,
                    (-403 if header.endswith("}}") else -400),
                )


def live_row(name, text, grant, cert, code):
    return encode([name, sha(text.encode()), grant, cert, code]) + b"\n"


def live(raw):
    require(raw == b"".join(live_row(*case) for case in scenarios()), "live cases")


def exercise_cli(cli):
    records = []
    for case in scenarios():
        name, text, grant, cert, code = case
        argv = [
            "forge",
            SOURCE[name],
            "--cert",
            cert + ".v9",
            "--input",
            text,
            "--fuel",
            "0",
        ]
        if grant:
            argv.extend(["--net", grant])
        err = code if isinstance(code, str) else "R803"
        message = cli(argv, err)
        if err == "R803":
            require(
                message == f"tool trapped: tool returned error ({-code})", "ABI status"
            )
        records.append(live_row(*case))
    return b"".join(records)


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
    data["live.jsonl"] = exercise_cli(cli)
    for src in SOURCE.values():
        require(bounded(work / src) == inputs[Path(src).name], "staged source drift")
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


RUN = b"import Evidence\n#eval HttpHost.Controls.observations HttpHost.Evidence.captured\n"


def links(graph, statements, provider):

    def connected(name, required):
        prefix = "HttpHost."
        root = prefix + name
        require(
            {prefix + k for k in required.split()} <= audit.closure(graph, root),
            f"disconnected {name}",
        )

    connected(
        "Evidence.contract",
        """
       Evidence.accepted sound refused preempt admitted body_phase budget delivery
       detached empty_tail every_prefix exact_result granted missing_done necessary
       observed prefix_safe prepared read_ok redirected required retry safe sent_prefix
       slot_held stack timeout validated windows worker
       """,
    )
    connected(
        "Evidence.success",
        """
       Evidence.accepted sufficient success Packet.arguments_equal Packet.bounds
       Packet.payload_ok Packet.prepared_packet Packet.slices timely required stack
       """,
    )
    connected(
        "Evidence.private_view",
        "Evidence.accepted confidential coupled field_step settle_view worker_view exact_result",
    )
    connected(
        "Evidence.authority",
        """
        Evidence.accepted origin first_granted granted_fields scan_granted
        secret_request granted single empty_tail validated exact_result
        """,
    )
    connected("direct", "timely_route_exact required timeout")
    connected("failed_copy", "required timely admitted exact_body")
    require(
        {
            "KeyValue.placement",
            "KeyValue.unpack",
            "KeyValue.delivered",
            "FileWrite.input_copy",
        }
        <= audit.closure(graph, "HttpHost.Evidence.success"),
        "memory dependencies",
    )
    require(
        {
            "HttpHost." + k
            for k in [
                "mismatched",
                "no_forward",
                "no_forward_first",
                "missing",
                "last_redirect",
                "refused_redirect",
                "preserve",
                "switch",
                "status_code",
                "inherited_post",
                "independent_worker",
                "route_unique",
                "balance",
                "diagnostics",
            ]
        }
        <= statements.keys(),
        "missing boundary result",
    )
