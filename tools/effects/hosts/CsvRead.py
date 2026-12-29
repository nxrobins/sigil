"""Offline CsvRead witness generation and cross-checks."""

import json
from pathlib import Path

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

SOURCE = {
    "csv": "tools/task036_csv_header.sigil",
    "comma": "docs/formal/functional/fixtures/comma.sigil",
}

HOST = Path("docs/formal/functional/host-v1.hex")

PINS = {
    "Bad.lean": "ffc4d86a9c3b932242e6da5e611869d8f2464d65d9f898b2f277315fcee438bd",
    "Evidence.lean": "dd689958f5b1ef64aefce8cf1c47e3df41350c5f6bcadf3c888e3ee0c0ac65f5",
    "cases.jsonl": "7e2707754e06452a881a1f3fc3760c331547da583b24c6a3b195d788a1a3b887",
    "comma.json": "ced3a42f25cc9d805645115f96c6b4e97cb5fa342f841e26a6ccba1e5b6b4686",
    "csv-closures.jsonl": "d02016ec95f8c2903e33c5e35d89a53d3961f7d0b6fb796f9337f658ab448927",
    "csv-dependencies.jsonl": "2d67596424ddd4063fddae4b87917f53b9ae099689dbcc5198291ff0406d8deb",
    "csv-statements.jsonl": "9de6082482dffa34b2893dc93ebdd335a75a8205e2d81bdc31d18fad6efcebe0",
    "csv.json": "2a3c96a4a350b6b524181357e89a861d84c83eef4c9583adf9461df220de763e",
    "images.bin": "95d5e47361973929c64d6c9066a00924e9e9694bfd01730af1c0fcfc306c49a5",
}

LOGS = {
    "audit.log": b"Audited 104 theorems and 4678 declarations\n",
    "bad.log": b"Bad.lean:17:0: error: unexpected assumption false_csv [planted, propext, Classical.choice, Quot.sound]\n",
    "controls.log": b"12368 single-bit image changes rejected, 150 guest observations matched\n",
    "fixture.log": b"14 certified comparisons matched, including stale certificates and denied reads\n",
}


def literal(first, outer):
    def expr(data):
        parts = [list(data[n : n + 32]) for n in range(0, len(data), 32)]
        return f"({parts} : List Bytes).flatten"

    return f"""import CsvRead.Controls
namespace CsvRead.Evidence
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def held : Image := ⟨{expr(first)}, {expr(outer)}, "tool__tool_main"⟩
def altered : Image := {{held with second := held.second.set 334 44}}
theorem original : check held = true := by decide +kernel
theorem applied : ∃ d, held = image d ∧ Meets d := sound.mp original
theorem wrong : identify altered = some .comma := by decide +kernel
theorem refused : ¬∃ d, altered = image d ∧ Meets d := by
  rw [← sound,identity.mp wrong,refused_mutant]
  decide
end CsvRead.Evidence
""".encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_csv : CsvRead.Meets .comma := False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `CsvRead.correct then `false_csv else n
  let statements""",
        )
        .replace(b'"csv-', b'"negative-')
    )


def fingerprint(raw):
    return dict(algorithm="sha2-256", bytes=len(raw), hash=sha(raw))


def pair(data, k):
    at = 0 if k == "csv" else 773
    return data[at : at + 297], data[at + 297 : at + 773]


def matches(data):
    require(len(data["images.bin"]) == 1546, "wrong guest pair length")
    host = bytes.fromhex(bounded(HOST).decode())
    for k, path in SOURCE.items():
        first, outer = pair(data["images.bin"], k)
        cert = json.loads(data[k + ".json"])
        require(
            cert["schema_version"] == 9
            and cert["formal"]["model_version"] == 9
            and cert["source_name"] == path
            and cert["capability"]["solver_verified"] is True
            and cert["effects_required"] == ["Alloc", "FFI", "FsIO", "Unsafe"],
            "certificate context",
        )
        framed = b"\0" + path.encode() + b"\0" + bounded(Path(path))
        require(cert["source_fingerprint"] == fingerprint(framed), "source binding")
        for name, raw in [("inner", first), ("outer", outer)]:
            require(
                cert["wasm_" + name + "_fingerprint"] == fingerprint(raw),
                "certificate image",
            )
            require(
                raw.endswith(
                    b"\x12sigil.host-profile\x01\0\0\0" + bytes.fromhex(sha(host))
                ),
                "profile",
            )
    a, b = pair(data["images.bin"], "csv")
    u, v = pair(data["images.bin"], "comma")
    require(
        a == u and b[334] == 10 and v == b[:334] + b"," + b[335:],
        "expected LF to comma",
    )
    return literal(a, b)


def validate(inputs, data):
    require(data.keys() == PINS.keys() | LOGS.keys(), "outputs")
    for k, pin in PINS.items():
        require(sha(data[k]) == pin, "unexpected " + k)
    for k, log in LOGS.items():
        require(data[k] == log, "unexpected " + k)
    require(
        matches(data) == data["Evidence.lean"]
        and negative(inputs["Audit.lean"]) == data["Bad.lean"],
        "witness drift",
    )


def capture(work):
    # Ask Cargo which compiler the solver CLI actually links. A different
    # capture feature set must not silently supply the observed images.
    log = command(
        [
            "cargo",
            "build",
            "--quiet",
            "--locked",
            "--offline",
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
    libs = []
    built = []
    for entry in map(json.loads, log.splitlines()):
        if entry["reason"] != "compiler-artifact":
            continue
        if entry["target"]["name"] == "sigil_compiler":
            require("solver" in entry["features"], "not solver compiler")
            libs.extend(Path(f) for f in entry["filenames"] if f.endswith(".rlib"))
        if entry["target"]["name"] == "sigil":
            built.append(Path(entry["executable"]))
    require(
        built == [CLI] and len(libs) == 1 and libs[0].parent == CLI.parent / "deps",
        "unexpected Cargo layout",
    )
    binary = work / "capture"
    require(
        not command(
            [
                "rustc",
                "--edition=2024",
                "-Dwarnings",
                "-L",
                f"dependency={libs[0].parent}",
                "--extern",
                f"sigil_compiler={libs[0]}",
                work / "capture.rs",
                "-o",
                binary,
            ],
        ),
        "capture build output",
    )
    raw = command([binary])
    require(sha(raw) == PINS["images.bin"], "compiler output changed")
    return raw


def cli(args, error=None):
    raw = command(
        [CLI, *args, "--host-profile", "ephemeral", "--json"],
        status=int(error is not None),
    )
    obj = json.loads(raw)
    require(obj["command"] == args[0] and obj["schema_version"] == 2, "CLI response")
    if error is None:
        require(obj["status"] == "ok", "CLI failed")
        return obj["data"]
    require(
        obj["status"] == "error" and [d["code"] for d in obj["diagnostics"]] == [error],
        "wrong refusal",
    )
    return obj["diagnostics"][0]["message"]


def certificates(work, data):
    for key, path in SOURCE.items():
        target = work / (key + ".json")
        inner = work / (key + ".wasm")
        result = cli(["check", path, "--cert", target, "--emit-wasm", inner])
        raw = bounded(target, 16384)
        require(
            sha(raw) == PINS[key + ".json"]
            and result["certificate"] == json.loads(raw),
            "v9 certificate",
        )
        require(
            result["solver_verified"] is True
            and bounded(inner, 4096) == pair(data["images.bin"], key)[0],
            "inner or solver mismatch",
        )
        data[key + ".json"] = raw
    data["Evidence.lean"] = matches(data)


def fixtures(work):
    # The only live payloads in this replay are synthetic. Grant only
    # single-purpose private directories, never the evidence directory.
    inbox, other = work / "inbox", work / "other"
    inbox.mkdir(mode=0o700)
    other.mkdir(mode=0o700)
    sample = inbox / "data.csv"
    sample.write_bytes(b"a,b\nx\n")
    rows = []
    for key, path in SOURCE.items():
        current = work / (key + ".json")
        stale = work / ("comma.json" if key == "csv" else "csv.json")

        def call(
            cert=current,
            grant=inbox,
            budget=7,
            patharg=sample,
            err=None,
            *,
            path=path,
            key=key,
        ):
            args = ["forge", path, "--cert", cert, "--fuel", str(budget)]
            args += ["--input", patharg] if patharg else ["--input-hex", "ff"]
            if grant is not None:
                args += ["--fs", grant]
            reply = cli(args, err)
            # Retain the decisions, excluding temporary paths from diagnostics.
            rows.append(
                {
                    "program": key,
                    "certificate": cert.stem,
                    "root": grant.name if grant else None,
                    "file": patharg.name if patharg else None,
                    "input_hex": None if patharg else "ff",
                    "file_hex": sample.read_bytes().hex()
                    if patharg == sample
                    else None,
                    "budget": budget,
                    "diagnostic": err,
                    "outcome": reply if err in ("R803", "R801") else None,
                    "output": None if err else reply["output_hex"],
                    "spent": None if err else reply["fuel_consumed"],
                }
            )
            return reply

        okay = call()
        require(
            okay["output_hex"] == ("612c62" if key == "csv" else "61")
            and okay["fuel_consumed"] == 7
            and okay["wasm_bytes"] == 476,
            "answer or cost",
        )
        call(cert=stale, err="R819")
        call(grant=None, err="R816")
        require("after 6 units" in call(budget=6, err="R801"), "wrong fuel refusal")
        for grant, file, code in [
            (other, sample, 403),
            (other, inbox / "absent", 404),
            (inbox, None, 400),
        ]:
            message = call(grant=grant, budget=0, patharg=file, err="R803")
            require(
                message == f"tool trapped: tool returned error ({code})",
                "wrong host error",
            )
    require(len(rows) == 14, "missing runtime checks")
    return b"".join(encode(row) + b"\n" for row in rows)


def produce(work, inputs):
    data = {"images.bin": capture(work)}
    certificates(work, data)
    data["cases.jsonl"] = fixtures(work)
    data["fixture.log"] = LOGS["fixture.log"]
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


RUN = b"import Evidence\n#eval CsvRead.Controls.run\n"


def links(graph, statements, provider):

    def needs(root, names):
        reached = audit.closure(graph, "CsvRead." + root)
        require(
            all("CsvRead." + k in reached for k in names.split()),
            "missing theorem dependency",
        )

    needs(
        "Evidence.applied",
        "correct sound execution from_file every_prefix Sample.counterexample",
    )
    needs("Evidence.refused", "Sample.counterexample Evidence.wrong refused_mutant")
    needs(
        "payload_iff",
        "execution initialize_frame iteration read_byte output readback delivered",
    )
    needs("safe_cut", "consistent every_prefix After.only")
