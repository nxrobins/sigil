"""Offline WriteShim witness generation and cross-checks."""

import json

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts import WriteIdentity
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "a1b1873a1c454e4e39bd236639ff6ac7b33033e949447402e3bb841b5cba3087",
    "Evidence.lean": "3993adec6632ece65cb38dbd1d64b31e761bd7400d373fddeb459dfe33ea0d72",
    "live.jsonl": "4235b57a49e4f68f60000f94557ce7a22bdb79b60bf0cf8f5dcc3b347194990d",
    "paths.jsonl": "2d0d5186ee6cc5fa48e9de7bdff0e3336177d718c653b5609d372c12f7aa555e",
    "program.json": "a57cb152ab3b90bece59db439ef8cde8ac7b83b2c6d97f5faad4c71be6f32da9",
    "shim-closures.jsonl": "3ae3e3859da9880b5ff2b7e816bfdc128024334dc341e0553cf3db93c8924e01",
    "shim-dependencies.jsonl": "dd454978ed6b8084c7133da53f570eb9483eca7e3740ef1d6adf7260f4118387",
    "shim-statements.jsonl": "a24d11b4efa663e50ddaa9ae20eedd96e9908833dcda053789cbd50df9038d71",
    "uses.bin": "6ab638f75967ceea33b06072fbfac0d01e78fd1934efd55312e17cde78e4ce42",
}

LOGS = {
    "audit.log": b"Audited 1089 theorems and 15417 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_shim [planted, propext, Quot.sound]\n",
    "controls.log": b"1800 comparisons, 720 profile refusals, 21 fault and service controls, 256 table mutations and 64 policy checks matched\n",
}


def literal(data):
    p = json.loads(data["program.json"])

    def render(op, edge, *args):
        if edge == "branch" and len(args) == 3:
            args = (*args[:2], f"(some {args[2]})")
        return f"(.{op},." + " ".join([edge, *map(str, args)]) + ")"

    rows = ["[" + ",".join(render(*x) for x in fn) + "]" for fn in p["graph"]]
    return (
        """import WriteShim.Controls

namespace WriteShim.Witness

def subject : Package :=
  ⟨HostOperations.Witness.subject,
    ["""
        + ",\n     ".join(rows)
        + "],\n    "
        + encode(list(data["uses.bin"])).decode()
        + """⟩

theorem same : subject = canonical := rfl
theorem hook_routes : entryPaths = """
        + encode(p["entry"]).decode()
        + """ := rfl
theorem accepted : bound subject = true := exact_package.mpr same

end WriteShim.Witness
"""
    ).encode()


def native(work):
    # Select disambiguated Cargo artifacts even when multiple features are cached.
    data = {}
    live = bytearray()
    for features in (["solver", "trace"], ["solver"], ["trace"], []):
        name = "-".join(features) or "ordinary"
        args = [
            "cargo",
            "build",
            "--offline",
            "--locked",
            "--release",
            "--quiet",
            "--lib",
            "-p",
            "sigil-runtime",
            "--message-format=json",
        ]
        if features:
            args += ["--features", ",".join(features)]
        table = list(map(json.loads, command(args).splitlines()))
        runtime = library(table, "sigil_runtime", set([*features, "default"]))
        abi = library(table, "sigil_abi")
        if "trace" in features:
            tracing = library(table, "tracing")
        folder = work / name
        folder.mkdir(mode=0o700)
        binary = work / ("probe-" + name)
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
            f"sigil_abi={abi}",
            "--extern",
            f"tracing={tracing}",
        ]
        if "solver" in features:
            build += ["--cfg", "compatible"]
        if len(features) == 2:
            build += ["--cfg", "filtered"]
        require(
            not command([*build, work / "probe.rs", "-o", binary]),
            "unexpected probe build output",
        )
        observed = command([binary], folder)
        require(
            len(observed.splitlines()) == (1440 if len(features) == 2 else 360),
            "wrong case count",
        )
        live.extend(observed)
        if "solver" in features:
            raw = bounded(folder / "uses.bin")
            require(
                data.setdefault("uses.bin", raw) == raw, "inconsistent declarations"
            )
    data["live.jsonl"] = bytes(live)
    return data


def exercise(work):
    program = bounded(work / "program.json")
    require(sha(program) == PINS["program.json"], "write projection")
    data = {"program.json": program, **native(work)}
    data["Evidence.lean"] = literal(data)
    return data


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_shim : WriteShim.bound WriteShim.Witness.subject = false :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `WriteShim.Witness.accepted then `false_shim else n
  let statements""",
        )
        .replace(b'"shim-', b'"negative-')
    )


RUN = b"import Evidence\n#eval WriteShim.Controls.controls WriteShim.Witness.subject\n"


def enumerate_routes(graph):
    # Enumerate the normal return paths independently of the Lean route table.
    paths = {}

    def visit(f, pc, stack, trace):
        require([f, pc] not in trace and len(trace) < 62, "cyclic or long route")
        current = [*trace, [f, pc]]
        _, op, *args = graph[f][pc]
        if op == "ret":
            if stack:
                visit(*stack[-1], stack[:-1], current)
            else:
                require(len(current) not in paths, "ambiguous length")
                paths[len(current)] = current
        elif op == "call":
            visit(args[0], 0, [*stack, (f, args[1])], current)
        elif op == "next":
            visit(f, args[0], stack, current)
        else:
            require(
                op == "branch"
                and (len(args) == 2 or graph[f][args[2]][1] == "impossible"),
                "illegal branch",
            )
            # The caller retests the callee result. Only the File drop on
            # the Ok arm can resume at the success exit.
            targets = (
                [args[0 if [4, 15] in current else 1]]
                if (f, pc) == (3, 33)
                else args[:2]
            )
            for dest in targets:
                visit(f, dest, stack, current)

    visit(0, 0, [], [])
    seen = {tuple(site) for p in paths.values() for site in p}
    require(
        seen
        == {
            (f, k)
            for f, fn in enumerate(graph)
            for k, row in enumerate(fn)
            if row[1] != "impossible"
        }
        and len(seen) == 83,
        "coverage",
    )
    require(sorted(paths) == [9, 17, 22, 29, 35, 41, 57, 61, 62], "wrong paths")
    return paths


def signals(f, code, size, exit_site):
    result = ["entry"] if f & 1 else []
    if f & 2 and exit_site:
        result.append(
            [
                "sigil_runtime::ffi",
                "TRACE",
                "ffi_shim_exit",
                "fs_write",
                code,
                0 if code else size,
            ]
        )
    return result


def expected(program):
    # The first nine names are the exact prior writer grid.
    grid = list(WriteIdentity.expected())[:324]
    grid.extend(
        [
            [9, g, old, xs, -400, [17, 34, 200, 42] if old else None]
            for _, g, old, xs, _, _ in grid[:36]
        ]
    )
    for mode in range(7):
        f = min(mode, 3)
        for n, g, old, xs, code, saved in grid:
            if mode >= 5:
                # A refusal before the guest starts uses a probe-only sentinel.
                yield [f, n, g, old, xs, 1, [17, 34, 200, 42] if old else None, []]
            else:
                yield [
                    f,
                    n,
                    g,
                    old,
                    xs,
                    code,
                    saved,
                    signals(f if mode < 4 else 0, code, len(xs), n < 6),
                ]
    routes = enumerate_routes(json.loads(program)["graph"])
    for length, code, saved in (
        [(9, -500, None)] * 2
        + [
            (length, code, None)
            for length in (17, 22)
            for code in (-400, -400, -400, -413)
        ]
        + [
            (29, -404, None),
            (35, -400, None),
            (41, -403, None),
            (57, -403, None),
            (57, -500, None),
            (57, -500, None),
        ]
        + [(61, 0, [17, 42, 67])] * 2
        + [(62, -500, xs) for xs in ([], [17], [17, 42])]
    ):
        yield [routes[length], code, saved, signals(3, code, 3, length >= 41)]
    yield [256, 64]


def compare(paths, live, program):
    rows = [encode(row) + b"\n" for row in expected(program)]
    require(len(rows) == 2542 and len(paths.splitlines()) == 1822, "probe count")
    require(len(live.splitlines()) == 2520, "runtime count")
    require(paths == b"".join(rows[:1800] + rows[2520:]), "model mismatch")
    require(live == b"".join(rows[:2520]), "runtime mismatch")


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
        reached = audit.closure(graph, "WriteShim." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "Witness.accepted",
        "WriteShim.exact_package WriteShim.Witness.same HostOperations.Witness.exact_package",
    )
    connected(
        "threshold",
        "WriteShim.executes WriteShim.decodedBody WriteShim.decodedPath WriteShim.string_eq WriteShim.bytes_eq",
    )
    connected(
        "guest_report",
        "WriteShim.admitted WriteIdentity.returns WriteShim.refinement WriteShim.reassemble",
    )
    connected(
        "authority",
        "WriteShim.any_cut WriteShim.at_use WriteIdentity.stable WriteShim.executes",
    )
    connected(
        "effects",
        "WriteIdentity.all_sessions WriteIdentity.full FileWrite.no_rollback WriteShim.project_cut",
    )
    connected("denied", "WriteShim.authority")
    connected("at_cut", "WriteShim.both WriteShim.trace ReadDisclosure.paths")
    connected("hide_payload", "WriteShim.same_status WriteShim.reassemble")
    connected(
        "refused", "WriteShim.comparison WriteShim.admitted WriteShim.exact_package"
    )
