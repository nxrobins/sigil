"""Offline WriteIdentity witness generation and cross-checks."""

import itertools
import json
from pathlib import Path

from baseline import require

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

PINS = {
    "Bad.lean": "33f5e8f1292927a5f0eb3b4060904d008531cf91a7594dd14249e5ded6249ef2",
    "identity-closures.jsonl": "716d5d0f6bd92b40c4b8ddfbdb1a7bf3aa7c7df229c16a17a6da4b1a58aa31b3",
    "identity-dependencies.jsonl": "b4c436305bf1cfeff8ebe163a62c0c79354523b88506b33a4e90390d5f26cad3",
    "identity-statements.jsonl": "fedbd7fba9babf40ed09854564abb67d3e6a1b6c71ea4071cb57a3cca1722dcf",
    "live.jsonl": "1427fd7af44d9e37d94ddd014de4c5105696d964b0dee8419a82bd989a5b9ea3",
    "paths.jsonl": "6df53e9c2b73cc6b7b87aa59aea1bf894aea1a2d0a8efa561b5baaba0a77d117",
}

LOGS = {
    "audit.log": b"Audited 1035 theorems and 14788 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_identity [planted, propext, Quot.sound]\n",
    "controls.log": b"324 runtime comparisons, 54 guards, 48 sessions, 244 cuts and 440 invalid ticket logs matched\n",
}


def exercise(work):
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
    wanted = {"sigil_runtime", "sigil_abi"}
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
        not command([*args, work / "probe.rs", "-o", probe]),
        "unexpected build output",
    )
    cases = work / "cases"
    cases.mkdir(mode=0o700)
    return {"live.jsonl": command([probe], cases)}


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_identity : HostOperations.bound HostOperations.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `WriteIdentity.correspondence then `false_identity else n
  let statements""",
        )
        .replace(b'"identity-', b'"negative-')
    )


RUN = b"import WriteIdentity.Contract\n#eval WriteIdentity.Controls.controls HostOperations.Witness.subject\n"


def expected():
    bodies = ([], [0], [255, 0, 13, 10, 65])
    for name, grant, old, xs in itertools.product(
        range(9), range(6), [False, True], bodies
    ):
        writable = grant in (3, 5) or (grant == 4 and name == 0)
        code = {6: -404, 7: -400, 8: -404}.get(
            name, -403 if not writable else -500 if name == 5 else 0
        )
        yield [
            name,
            grant,
            old,
            xs,
            code,
            xs if code == 0 else [17, 34, 200, 42] if old else None,
        ]

    for old in [False, True]:
        yield [old, [True] * 4 + [False] * 23]
        for xs in bodies:
            # Positive counts commit bytes, None interrupts, zero and -1 terminate.
            for plan in (
                (),
                (None,),
                (1, None),
                (0,),
                (-1,),
                (1, -1),
                (1, 0),
                (2, None, 1, -1),
            ):
                saved = []
                code = 0
                length = 2  # drop, reply
                for step in (*plan, len(xs)):
                    if len(saved) == len(xs):
                        break
                    length += 2
                    if step is None:
                        continue
                    if step <= 0:
                        code = -500
                        break
                    saved = xs[: len(saved) + step]
                yield [
                    old,
                    xs,
                    length,
                    code,
                    saved,
                    [[code, 0 if code else len(xs)]],
                    True,
                    True,
                ]


def compare(paths, live):
    rows = list(expected())
    require(len(rows) == 374 and len(paths.splitlines()) == len(rows), "probe count")
    require(len(live.splitlines()) == 324, "runtime count")
    for line, row in zip(paths.splitlines(), rows, strict=True):
        require(
            line == json.dumps(row, separators=(",", ":")).encode(), "model mismatch"
        )
    require(live == b"".join(paths.splitlines(keepends=True)[:324]), "runtime mismatch")


def validate(inputs, data):
    require(data.keys() == PINS.keys() | LOGS.keys(), "outputs")
    for k, pin in PINS.items():
        require(sha(data[k]) == pin, "unexpected " + k)
    for k, log in LOGS.items():
        require(data[k] == log, "unexpected " + k)
    require(
        negative(inputs["Audit.lean"]) == data["Bad.lean"],
        "witness drift",
    )
    compare(data["paths.jsonl"], data["live.jsonl"])


def produce(work, inputs):
    data = exercise(work)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "WriteIdentity." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "correspondence",
        """WriteIdentity.scope WriteIdentity.passes WriteIdentity.binding_at WriteIdentity.pending
      WriteIdentity.unique_path WriteIdentity.state_at WriteIdentity.after_open WriteIdentity.replaced
      ReadProvider.protected_prefix FileWrite.realize FileWrite.cut FileWrite.post HostOperations.Witness.exact_package""",
    )
    connected(
        "completed",
        """WriteIdentity.scope WriteIdentity.finished WriteIdentity.returns
      HostEffects.permitted FileWrite.stopped_realizable FileWrite.reports FileWrite.abi FileWrite.failure FileWrite.success""",
    )
    connected(
        "all_sessions",
        """WriteIdentity.every_prefix WriteIdentity.stable WriteIdentity.passes
      WriteIdentity.append_bytes FileWrite.accounted HostOperations.Witness.accepted""",
    )
    connected("possible", "WriteIdentity.tags FileWrite.realize FileWrite.cut")
    connected(
        "refused",
        "WriteIdentity.decline WriteIdentity.refused_journal FileWrite.denial FileWrite.refusal",
    )
    connected("full", "HostEffects.write_all FileWrite.required")
    connected("mismatch", "HostOperations.unique HostEffects.unique")
    connected("reject_edit", "WriteIdentity.held")
    connected(
        "interleaved",
        "WriteIdentity.commutes WriteIdentity.checked_cut WriteIdentity.possible WriteIdentity.correspondence",
    )
