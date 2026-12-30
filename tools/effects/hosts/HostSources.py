"""Offline HostSources witness generation and cross-checks."""

import json
from pathlib import Path

import endpoint as model
from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

PINS = {
    "Bad.lean": "8223cecbf598185983775f05b8e00d68e7d3a76b48a1c6038f1fababf068bbc1",
    "Evidence.lean": "8f74e3c00d055561c2f66f47c63f793b3776662b2451190675e20db1130a5b23",
    "cases.jsonl": "a108183481915c90857764c5197f629efa3675824671034973d741d34f37d848",
    "clock.v9": "f960bdd6e350f77e1063b30e4fb18e184328dd8b909500f70c2afbce79455d18",
    "draw.v9": "51171f6a639360ffd6104a5b0626840686c1f0323da09de7426ea6ac7efe1d1a",
    "images.bin": "12fbe4a5655f1068b4741d7654a421381951b69d7096ee9bc05fa440009e5256",
    "live.jsonl": "52addb614b2dfe969998a56eedb7c7c95ca8564419e880799145f41e63bcf3fd",
    "next.v9": "96ac199bba6fc6058c2a44cee858908fa4391cd7d8ded2d97a8213eda58aca94",
    "sources-closures.jsonl": "584635a7a59ce55218272406cb0ba924a62573ff5e13e91dab41667565fc026b",
    "sources-dependencies.jsonl": "12d4412c2f612e3c0a877e5e3017e1691fc5e53e51bc0cddde214f49d97711d5",
    "sources-statements.jsonl": "34eeabe414299497f175ef925fdd4435cf87689d5d38575ff1d2fff21b4bcaf0",
}

LOGS = {
    "audit.log": b"Audited 104 theorems and 3563 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_sources [planted, propext, Quot.sound]\n",
    "controls.log": b"3920 guest histories matched including complete simulated output bytes\n",
    "fixture.log": b"403 CLI cases matched including invalid seeds and stale certificate refusals\n",
}

SOURCE = {k: f"proofs/lean/HostSources/{k}.sigil" for k in ("clock", "draw", "next")}

HOST = model.HOST


def literal(data):
    raw = data["images.bin"]
    require(len(raw) == 2475, "image lengths")

    def digits(blob):
        return "[" + ",".join(str(x) for x in blob) + "]"

    def guest(offset, size):
        return f'⟨{digits(raw[offset : offset + 297])},{digits(raw[offset + 297 : offset + 297 + size])},spec,"tool__tool_main"⟩'

    return f"""import HostSources.Controls

namespace HostSources.Evidence
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def spec : Bytes := {digits(raw[2106:])}
def captured : Bundle :=
  ⟨{guest(0, 719)},
   {guest(1016, 241)},
   {guest(1554, 255)}⟩

theorem accepted : check captured = true := by decide +kernel
theorem contract : Meets captured := sound accepted
theorem success : Required captured := sufficient accepted
theorem possible :
    DrawSuccess captured settings window 17 {{}} {{}} (seeded 1 17) (seeded 1 1)
      (seeded (step 1) 17) := nonempty accepted

theorem altered :
    check {{captured with single := captured.double}} = false ∧
    check {{captured with double := {{captured.double with contract := []}}}} = false ∧
    check {{captured with time := {{captured.time with entry := "other"}}}} = false := by
  decide +kernel

end HostSources.Evidence
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_sources : HostSources.Meets {HostSources.standard with single := HostSources.standard.time} :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `HostSources.Evidence.contract then `false_sources else n
  let statements""",
        )
        .replace(b'"sources-', b'"negative-')
    )


def modules(raw, name):
    start, size = {"clock": (0, 719), "draw": (1016, 241), "next": (1554, 255)}[name]
    return raw[start : start + 297], raw[start + 297 : start + 297 + size]


def check_certificates(data):
    raw = data["images.bin"]
    for name, path in SOURCE.items():
        cert = json.loads(data[name + ".v9"])
        inner, outer = modules(raw, name)
        effects = ["Alloc", "FFI", "Unsafe"]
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


MASK = (1 << 64) - 1

PAGE = 65536

SEEDS = (1, 2, 17, 42, 1 << 32, 1 << 63, MASK)

LENGTHS = (
    -(1 << 31),
    -1,
    0,
    1,
    2,
    7,
    8,
    9,
    15,
    16,
    17,
    23,
    24,
    25,
    31,
    32,
    33,
    63,
    64,
    65,
    PAGE + 1,
    (1 << 31) - 1,
)


def generate(state, length):
    output = bytearray()
    while len(output) < length:
        state ^= (state << 13) & MASK
        state ^= state >> 7
        state ^= (state << 17) & MASK
        word = (state * 0x2545F4914F6CDD1D) & MASK
        output.extend(word.to_bytes(8, "little"))
    return state, bytes(output[:length])


def clock_cases():
    for k, grants in enumerate(
        [
            [],
            [None],
            [None, None],
            [0],
            [-403],
            [None, 93, 88],
            [(1 << 63) - 1],
            [-(1 << 63)],
            [-1, None],
        ]
    ):
        for idx, reading in enumerate(
            [None, 0, 1, 1779177600000, 1 << 63, (1 << 64) + 1]
        ):
            stamp = next((x for x in grants if x is not None), None)
            trace = [int(bool(grants))]
            if not grants:
                stamp = -403
            elif stamp is None:
                trace.extend([2, 3])
                stamp = int.from_bytes(
                    ((reading or 0) & MASK).to_bytes(8, "little"), "little", signed=True
                )
            trace.extend([4, stamp])
            for style in range(4):
                ok = style in (0, 3)
                extent = [66560, 66560, 1024, 1040][style]
                out = (
                    stamp.to_bytes(8, "little", signed=True)
                    if ok
                    else bytes(8 if style == 1 else 0)
                )
                yield [
                    0,
                    k,
                    idx,
                    style,
                    stamp,
                    10 if ok else 2,
                    1032 if ok else 1024,
                    extent,
                    ((1024 << 32) + 8) if ok else -1,
                    *out,
                    *trace,
                ]


def history(tag, seed, arg, k):
    header = [tag, seed, arg, k]
    if k >= 10:
        return [*header, -808]
    base = 1024 + (arg if 0 < arg <= PAGE else 0)
    limit = pointer = base
    memory = bytearray()
    state = -1 if k == 0 else seed if k <= 5 else -2
    rows = []
    for first in [False] if tag == 1 else [True, False]:
        n = 1 if first else arg
        events = [[0, int(k != 0)]]
        code = -500
        if k == 0:
            code = -403
        elif not 1 <= n <= PAGE:
            code = -400
        else:
            buf = None
            if k <= 5:
                state, buf = generate(state, n)
                events.append([1, (n + 7) // 8])
            else:
                events.append([2, n])
                if first and k == 7:
                    events.append([3, 1])
                elif not first and k >= 8:
                    events.append([3, min(2, n) if k == 8 else 0])
                else:
                    buf = (
                        bytes([12])
                        if first
                        else bytes((j * 17 + 99) % 256 for j in range(n))
                    )
                    events.append([4, n])
            if buf is not None:
                events.append([5])
                end = pointer + n
                if k != 5 and not (first and k == 2 and end > limit):
                    if end > limit:
                        events.append([6, end])
                        limit += ((end - limit + PAGE - 1) // PAGE) * PAGE
                    if first or k != 3:
                        prev = pointer
                        pointer = end
                        events.append([7, pointer])
                        if (first and k == 3) or (not first and k == 4):
                            memory.extend(bytes(n))
                        else:
                            code = (prev << 32) + n
                            memory.extend(buf)
                            events.extend([[8, prev, n], [9, code, n]])
        events.append([10, code])
        rows.extend([code, state, pointer, limit, len(memory), *memory, len(events)])
        for action in events:
            rows.extend(action)
    return [*header, code, tag, *rows]


def histories():
    yield from clock_cases()
    for tag in (1, 2):
        for x in SEEDS:
            for n in LENGTHS:
                for k in range(12):
                    yield history(tag, x, n, k)
        for n in (PAGE - 1, PAGE):
            for k in (1, 6):
                yield history(tag, 1, n, k)


def sessions(raw):
    rows = raw.splitlines(keepends=True)
    require(len(rows) == 3920, "schedule coverage")
    for got, want in zip(rows, histories(), strict=True):
        require(got == encode(want) + b"\n", "session differs")


def scenarios():
    for stamp in [None, 0, -403, -(1 << 63), (1 << 63) - 1, -1, 1, 1779177600000]:
        for size in [0, 1, 31, 64512, 65536]:
            times = [] if stamp is None else [70, stamp]
            yield "clock", size, times, [1], "clock"
    for name in ("draw", "next"):
        for x in (*SEEDS, None):
            for n in [
                0,
                1,
                2,
                7,
                8,
                9,
                15,
                16,
                17,
                31,
                32,
                33,
                63,
                64,
                65,
                257,
                1024,
                64512,
                PAGE - 1,
                PAGE,
                PAGE + 1,
            ]:
                yield name, n, [-403], [] if x is None else [93, x], name
    for name in SOURCE:
        for cert in SOURCE:
            if cert != name:
                for n in [0, 1, 16]:
                    yield name, n, [-403], [1], cert
        for seeds in ([0], [1, 0], [0, 1]):
            yield name, 8, [], seeds, name


def expected(name, n, times, seeds, cert):
    if 0 in seeds:
        return "R800", b""
    if name != cert:
        return "R819", b""
    if name == "clock":
        return 0, (times[-1] if times else -403).to_bytes(8, "little", signed=True)
    if not seeds:
        return -403, b""
    if not 1 <= n <= PAGE:
        return -400, b""
    state = seeds[-1]
    if name == "next":
        state, _ = generate(state, 1)
    return 0, generate(state, n)[1]


def live_row(case, code, out):
    return encode([*case, code, len(out), sha(out)]) + b"\n"


def live(raw):
    rows = raw.splitlines(keepends=True)
    require(len(rows) == 403, "live coverage")
    for got, case in zip(rows, scenarios(), strict=True):
        require(got == live_row(case, *expected(*case)), "live cases")


def exercise_cli(cli, image):
    records = []
    for case in scenarios():
        name, n, times, seeds, cert = case
        code, answer = expected(*case)
        argv = [
            "forge",
            SOURCE[name],
            "--cert",
            cert + ".v9",
            "--input",
            "x" * n,
            "--fuel",
            "0",
        ]
        for flag, values in [("--frozen-time", times), ("--random-seed", seeds)]:
            for value in values:
                argv.extend([flag, str(value)])
        error = code if isinstance(code, str) else "R803" if code else None
        response = cli(argv, error)
        if code:
            if error == "R803":
                require(
                    response == f"tool trapped: tool returned error ({-code})",
                    "ABI status",
                )
            if error == "R800":
                require(
                    response.startswith("--random-seed must be nonzero"),
                    "seed diagnostic",
                )
            out = b""
        else:
            require(
                response["fuel_consumed"] == 0
                and response["fuel_budget"] == 0
                and response["wasm_bytes"] == len(modules(image, name)[1]),
                "unexpected guest",
            )
            require(
                response["output_hex"] == answer.hex()
                and response["output_bytes"] == len(answer),
                "output",
            )
            out = bytes.fromhex(response["output_hex"])
        records.append(live_row(case, code, out))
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
                2 if err == "R800" else int(err is not None),
            )
        )
        require(
            obj["schema_version"] == 2
            and obj["command"] == ("<unknown>" if err == "R800" else args[0]),
            "CLI response",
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
    data["live.jsonl"] = exercise_cli(cli, image)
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


RUN = b"import Evidence\n#eval HostSources.Controls.observations HostSources.Evidence.captured\n"


def links(graph, statements, provider):

    def connected(name, required):
        prefix = "HostSources."
        root = prefix + name
        require(
            {prefix + k for k in required.split()} <= audit.closure(graph, root),
            f"disconnected {name}",
        )

    connected(
        "Evidence.contract",
        """
       Evidence.accepted sound refused exact_clock exact_draw exact_next clock_law
       clock_denied clock_fixed clock_live clock_cut stamp_exact stamp_success stamp_trap
       Stamp.stack Stamp.instructions Stamp.installed Stamp.location Stamp.replace Stamp.byte_at
       Stamp.masked Stamp.packed_ok single double correct every_cut extendible session_cut
       admissible authority no_provider initial_nonzero first_fixed live_iff progressed
       draw_fixed draw_live consumed fill_agrees exact_length delivered secure entropy_error
       """,
    )
    connected(
        "Evidence.success",
        """
       Evidence.accepted sufficient ordinary_clock ordinary_seeded ordinary_live
       ordinary_room ordinary_space after_one first_advanced
       """,
    )
    connected("Evidence.possible", "Evidence.accepted sufficient nonempty")
    connected(
        "Coupling.double_view",
        "double Coupling.one_call secure_view fixed_view delivery_shape",
    )
    connected("Coupling.arbitrary_cut", "Coupling.coupled Coupling.one_call preserved")
    connected("restarted", "seeded_session progressed append_state")
    require(
        {"KeyValue.placement", "KeyValue.unpack", "KeyValue.delivered"}
        <= audit.closure(graph, "HostSources.Evidence.contract"),
        "memory dependencies",
    )
    require(
        {
            "HostSources." + k
            for k in [
                "mismatched",
                "ambiguous",
                "stamp_collision",
                "discontinuous",
                "discard",
                "later_zero",
                "copy_error",
                "advance_on_error",
                "late_length",
                "report",
                "format",
            ]
        }
        <= statements.keys(),
        "missing boundary result",
    )
