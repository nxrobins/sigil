"""Offline StreamLine witness generation and cross-checks."""

import itertools
import json
from pathlib import Path

import endpoint as model
from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, ROOT, command

PINS = {
    "Bad.lean": "ee25073ccb8f5c324bcbb63f3a2adc90799665c0f333637cc0a28c22e3c691e5",
    "Evidence.lean": "96de86bcd41bcea16bb8ba84dc5fc19c55e157f053676d0ec075832a013b2c54",
    "advance.bundle": "26130462ed5dc03868c080389c681b4beac5f139a7e74b99db3b4f3f06877f89",
    "advance.v9": "9af6c4324d170cf7014a842ff992d450fb690a8f40e52d50f3d54c565812205c",
    "guests.jsonl": "7c98f5e027cd0a83396f4e02da381c6f6b05da779c61de3d125a9a3e4af04a54",
    "line.bundle": "ca0033cfad3a1fcba7791c1eccc46b2e0ff307172c653c7f7fec891ceadc7f73",
    "line.v9": "4faa91e240a44fd34f8e82d40cc3a0ee8e5cb8b9b7f9220ce89ff76afd74420b",
    "omit.bundle": "85f29d642af0eced1667378ed2d61376cbde1fd4ba255983c28ea402336f5b1e",
    "omit.v9": "74029cae0fdefd6c63d70b533d64550978d6eb60b90a95ea881bb47b0aea82a2",
    "sessions.jsonl": "6b415ba0375f27c38dacb43c3fe55928f8acf59caad9118a95cf7b596919ad38",
    "stream-closures.jsonl": "286a89c240d49955bf386e68661345c9a7f894cd4006b1a1d48b5c8ac0b7caef",
    "stream-dependencies.jsonl": "4f6cc0c33f6a05b8dba0c5d0d556769c46f2f7d47ba28ab55bd73835c1c3d9c5",
    "stream-statements.jsonl": "da2a713d679a3c5b4e4e0855fa66a594d96bae2b073bc1e87f9614377ec4265d",
}

LOGS = {
    "audit.log": b"Audited 117 theorems and 4463 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_stream [planted, propext, Quot.sound]\n",
    "controls.log": b"1032 complete histories matched in 4128 guest runs\n",
    "fixture.log": b"45 CLI guest cases matched, including stale certificates and exhaustion\n",
}

SOURCE = {
    "line": "docs/formal/functional/fixtures/first_line.sigil",
    "advance": "docs/formal/functional/pilot/advance_first.sigil",
    "omit": "docs/formal/functional/fixtures/omit_lf.sigil",
}

EXPORTER = ROOT / "target/release/examples/functional_export"

HOST = model.HOST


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


def check_certificates(data):
    host = bytes.fromhex(bounded(HOST).decode())
    for name, path in SOURCE.items():
        parts = model.split_record(data[name + ".bundle"])
        raw = bounded(Path(path))
        cert = json.loads(data[name + ".v9"])
        require(
            parts[1] == b"pilot.sigil" and parts[2] == raw and parts[3] == host,
            "bundle context",
        )
        require(parts[13] == b"" and parts[12] and parts[6] == parts[7], "guest stages")
        require(
            cert["schema_version"] == 9
            and cert["formal"]["model_version"] == 9
            and cert["source_name"] == path
            and cert["effects_required"] == []
            and cert["capability"]["solver_verified"] is True
            and cert["wasm_outer_fingerprint"] is None,
            "v9 context",
        )
        for field, blob in [
            ("source", b"\x00" + path.encode() + b"\x00" + raw),
            ("wasm_inner", parts[12]),
        ]:
            require(
                cert[field + "_fingerprint"]
                == dict(algorithm="sha2-256", bytes=len(blob), hash=sha(blob)),
                field + " fingerprint",
            )


def fixtures(work, data):
    rows = []
    for name, path in SOURCE.items():
        cert = work / (name + ".v9")
        module = work / (name + ".wasm")
        answer = cli(["check", path, "--cert", cert, "--emit-wasm", module])
        data[cert.name] = bounded(cert, 16384)
        require(
            answer["solver_verified"] is True
            and answer["certificate"] == json.loads(data[cert.name]),
            "fresh certificate",
        )
        require(
            bounded(module, 2048) == model.split_record(data[name + ".bundle"])[12],
            "CLI image",
        )
    check_certificates(data)
    for name, path in SOURCE.items():
        cert = work / (name + ".v9")

        def test(xs, b, chosen, code=None, *, name=name, path=path):
            row = {
                "program": name,
                "cert": chosen.stem,
                "input": xs.hex(),
                "budget": b,
                "error": code,
            }
            args = [
                "forge",
                path,
                "--cert",
                chosen,
                "--input-hex",
                xs.hex(),
                "--fuel",
                str(b),
            ]
            result = cli(args, code)
            if code is None:
                head, lf, _ = xs.partition(b"\n")
                expected = head if name == "omit" else head + lf
                require(
                    result["output_hex"] == expected.hex()
                    and result["fuel_consumed"] == len(head) + 1,
                    "wrong guest observation",
                )
                row.update(output=expected.hex(), spent=result["fuel_consumed"])
            rows.append(row)

        for xs in (
            b"",
            b"\n",
            b"\r\na",
            b"\xff\0",
            b"a\nb\n",
            b"\xff" * 4095 + b"\n",
            b"x" * 4096,
        ):
            cost = len(xs.partition(b"\n")[0]) + 1
            test(xs, cost, cert)
            test(xs, cost - 1, cert, "R801")
        test(b"a\nb", 4, work / ("advance.v9" if name == "line" else "line.v9"), "R819")
    require(len(rows) == 45, "guest cases")
    data["guests.jsonl"] = b"".join(encode(r) + b"\n" for r in rows)


def literal(data):
    """Only pinned binary sections are translated into numeric literals."""
    rows = [
        "import StreamLine.Guarantee",
        "import StreamLine.Controls",
        "open Functional Functional.Pilot",
        "namespace StreamLine.Evidence",
        "set_option maxRecDepth 65536",
    ]
    for name, layout in [("line", "normal"), ("advance", "early"), ("omit", "normal")]:
        parts = model.split_record(data[name + ".bundle"])
        values = []
        for tag, extension in {6: "air", **model.STAGES}.items():
            key = f"{name}_{extension}"
            rows.append(model.literal(key, parts[tag]))
            values.append(key + ".toByteArray")
        base = ",".join(values)
        if name == "omit":
            rows.append(f"def mutant (l : Layout) : Image := ⟨l,{base}⟩")
            continue
        rows.extend(
            [
                f"def {name} : Image := ⟨.{layout},{base}⟩",
                f"theorem {name}_exact : {name} = reference .{layout} := by rfl",
                f"theorem {name}_checked : checked {name} = true := by",
                f"  rw [{name}_exact]; exact accepts .{layout}",
                f"theorem {name}_contract : Guarantee {name} := guarantee {name}_checked",
            ]
        )
    rows.extend(
        [
            "theorem refused (l : Layout) : checked (mutant l) = false := by",
            "  apply Bool.eq_false_iff.mpr",
            "  intro h",
            "  have bind := (Wasm.checked h).2.2.2.2.1",
            "  change Wasm.binary (Wasm.body (.line l)) = omit_wasm.toByteArray.data.toList at bind",
            "  simp at bind",
            "  cases l with",
            "  | normal =>",
            "    have eq : Wasm.binary (Wasm.body (.line .normal)) = line_wasm := by rfl",
            "    rw [eq] at bind",
            "    exact (by decide +kernel : line_wasm[343]? ≠ omit_wasm[343]?) (congrArg (·[343]?) bind)",
            "  | early =>",
            "    have eq : Wasm.binary (Wasm.body (.line .early)) = advance_wasm := by rfl",
            "    rw [eq] at bind",
            "    exact (by decide +kernel : advance_wasm[343]? ≠ omit_wasm[343]?) (congrArg (·[343]?) bind)",
            "theorem rejected (l : Layout) : ¬ Guarantee (mutant l) := by",
            "  rw [← sound,refused]; decide",
            "theorem same (x y p schedule fuel source) :",
            "    emit line x p schedule fuel source = emit advance y p schedule fuel source :=",
            "  independent line_checked advance_checked ..",
            "end StreamLine.Evidence",
        ]
    )
    return ("\n".join(rows) + "\n").encode()


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_stream : StreamLine.Guarantee (StreamLine.Evidence.mutant .normal) :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `StreamLine.Evidence.line_contract then `false_stream else n
  let statements""",
        )
        .replace(b'"stream-', b'"negative-')
    )


def expected(source, style):
    """Operational oracle using byte search and a cursor per direction."""

    def pack(xs):
        return [len(xs), *xs]

    events = []
    k = 0

    def quota():
        if style == 0:
            return 1, 0, 0
        if style == 1:
            return k % 4 + 1, k % 2, k % 3
        return 5, 0, 0

    def call(op, xs=b""):
        nonlocal k
        _, before, after = quota()
        events.extend(
            [0, k, *op]
            + [1, k] * before
            + [2, k, *op, *pack(xs)]
            + [1, k] * after
            + [3, k, 1]
        )
        k += 1

    call([0, 7, 11])
    r = w = 0
    while True:
        xs = source[r : r + min(quota()[0], 4)]
        call([1, 7, 4], xs)
        r += len(xs)
        if not xs:
            break
        body, lf, _ = xs.partition(b"\n")
        end = w + len(body) + len(lf)
        while w < end:
            offer = source[w:end]
            ys = offer[: quota()[0]]
            call([2, 11, *pack(offer)], ys)
            w += len(ys)
        if lf:
            break
    call([3, 7])
    call([3, 11])
    require(
        source[:w] == source[: source.index(10) + 1]
        if 10 in source
        else w == len(source),
        "oracle",
    )
    return [*pack(source), *pack(source[:r]), *pack(source[:w]), k, *events]


def sessions(raw):
    domain = [
        bytes(xs)
        for length in range(5)
        for xs in itertools.product([0, 10, 13, 255], repeat=length)
    ]
    domain.extend([b"ABCDEF\nXY", b"\0\0\xff\xff\r\r\r\r\n", b"\xff" * 16])
    rows = raw.splitlines()
    require(len(rows) == 1032, "schedule coverage")
    for index, (xs, style) in enumerate(itertools.product(domain, range(3))):
        require(
            rows[index] == json.dumps(expected(xs, style)).encode(), "session differs"
        )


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
    sessions(data["sessions.jsonl"])


def produce(work, inputs):
    data = {}
    for n in SOURCE:
        raw = command([EXPORTER, n, "bundle"])
        require(sha(raw) == PINS[n + ".bundle"], "stale capture")
        require(
            command([EXPORTER, n, "air"]) == model.split_record(raw)[6], "AIR capture"
        )
        data[n + ".bundle"] = raw
    fixtures(work, data)
    data["fixture.log"] = LOGS["fixture.log"]
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


RUN = b"import Evidence\n#eval StreamLine.Controls.observations\n"


def links(graph, statements, provider):

    shared = {
        "StreamLine." + n
        for n in [
            "guarantee",
            "every_cut",
            "no_restart",
            "retained",
            "failed",
            "emission",
            "exact_output",
            "required",
            "total_fuel",
            "descends",
            "evaluate_air",
            "evaluate_wasm",
            "chunk",
            "offer_eq",
        ]
    }
    shared.update(["Functional.Pilot.line_correct", "Functional.Wasm.validated_output"])
    for name, other in [("line", "advance"), ("advance", "line")]:
        stem = "StreamLine.Evidence."
        reached = audit.closure(graph, stem + name + "_contract")
        require(
            shared | {stem + name + "_exact", stem + name + "_checked"} <= reached
            and stem + other not in reached,
            "mismatched stream proof",
        )
    require(
        {"StreamLine.sound", "StreamLine.Evidence.refused"}
        <= audit.closure(graph, "StreamLine.Evidence.rejected"),
        "unchecked counterexample",
    )
