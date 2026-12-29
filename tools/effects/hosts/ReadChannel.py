"""Offline ReadChannel witness generation and cross-checks."""

import itertools
import json

from baseline import require

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command, library

PINS = {
    "Bad.lean": "f097e5074bd1ade1489c8dfa64bec592a599b35e8a5e1ae4bc1c210c00ccf44d",
    "channel-closures.jsonl": "f3bad9840abe72bda4e7b83bddf0c8e9aacfee3ff9c3ed2f32499e47966d8b18",
    "channel-dependencies.jsonl": "65e77a4fbc9fdfbbcefb06ce0a8662e93c75d93ef720f033f650342144783d70",
    "channel-statements.jsonl": "973c005318f9a4c10de8f5e3a0e4b2c543fe7a95522f5801800d92fd7496c1e8",
    "live.jsonl": "00fac6b6722e989fa359e054878b3bd4a8e6d9bb21d6454ab51ca85eb1906446",
    "paths.jsonl": "e61930c8cab1f7930a9d3f4435dea91c3d523248e08624e539dfe09d82a34d08",
    "refused.jsonl": "8779a7060d9bc8e4d9910cbc1c2af047bd0d2111de715393de0a88cbce8f88b6",
}

LOGS = {
    "audit.log": b"Audited 406 theorems and 7605 declarations\n",
    "bad.log": b"Bad.lean:17:0: error: unexpected assumption false_channel [planted]\n",
    "controls.log": b"41371 channel histories, 360 CSV schedules, 360 interrupted reads and 5760 refusals checked\n",
    "fixture.log": b"Four runtime profiles, 372 FIFO and regular pairs plus denial and missing per profile, 252 fresh replacement reads per compatible profile\n",
}


def corpus():
    sources = [
        [],
        [10],
        [13],
        [97, 44, 98, 10, 120, 10],
        [0, 44, 13, 255],
        [255, 0],
        [1, 2, 3],
        [65, 13, 10, 98],
        [44, 44, 44],
        [65, 66, 67, 68, 69, 70, 71, 10, 255],
    ]
    for index, (xs, mode, roots) in enumerate(
        itertools.product(sources, range(3), range(3))
    ):
        for j, budget in enumerate((0, len(xs), len(xs) + 1, 2**64 - 1)):
            yield (
                (index + j) % 3,
                roots,
                mode,
                (1, 3, 7)[(index + 2 * j) % 3],
                budget,
                xs,
            )


def plans():
    return "".join(
        "\t".join(map(str, [name, root, edit, chunk, b, *xs])) + "\n"
        for name, root, edit, chunk, b, xs in corpus()
    ).encode()


def oracle():
    for _name, _root, _edit, _chunk, b, xs in corpus():
        n = len(xs)
        if b <= n:
            yield [801, b]
        else:
            cut = next((i for i, x in enumerate(xs) if x in [10, 13]), n)
            yield [0, n + 1, *xs[:cut]]


def boundary():
    for n in (65535, 65536, 65537, 5242879, 5242880, 5242881):
        for b in (n, n + 1):
            yield (
                [-413, 0]
                if n > 5242880
                else [801, b]
                if b == n
                else [0, n + 1, 97, 44, 98, 255]
            )


def state(ops):
    phase = 0
    closed = 0
    kept = 0
    xs = []
    for op in ops:
        if phase in (7, 8):
            return [-1]
        if op == 13:
            continue
        if op in (0, 1, 3) and not closed and phase <= 2:
            if op == 3:
                closed = 1
            else:
                xs.extend([65] if op == 0 else [65, 66])
        elif phase == 0 and op in (4, 5, 12):
            phase = 5 if op == 12 else op - 3
        elif phase in (1, 2) and op in (6, 7):
            bs = [65] if op == 6 else [65, 66]
            if len(bs) > phase or xs[kept : kept + len(bs)] != bs:
                return [-1]
            kept += len(bs)
            phase = 0
        elif phase in (1, 2) and op == 8 and closed and kept == len(xs):
            phase = 6
        elif phase in (1, 2) and op in (9, 10):
            phase = 0 if op == 9 else 5
        elif phase in (5, 6) and op == 11:
            phase += 2
        else:
            return [-1]
    return [phase, closed, kept, *xs]


def prefixes():
    for length in range(5):
        for ops in itertools.product(range(14), repeat=length):
            yield state(ops)


def compare(paths, live, refused):
    cases = [[-403, 0], [-404, 0], *oracle()]

    def check(raw, rows, error):
        require(len(raw.splitlines()) == len(rows), "probe count")
        require(
            all(
                json.dumps(json.loads(line)) == json.dumps(row)
                for line, row in zip(raw.splitlines(), rows, strict=True)
            ),
            error,
        )

    check(paths, [*cases, [360, 5760], *prefixes()], "model mismatch")
    check(live, [*cases, *boundary()], "runtime mismatch")
    check(refused, [[-1, 0]] * 374, "profile mismatch")


def native(work):
    outs = []
    for features in (["solver"], ["solver", "trace"], [], ["trace"]):
        log = command(
            [
                "cargo",
                "build",
                "--locked",
                "--offline",
                "--release",
                "--quiet",
                "--lib",
                "-p",
                "sigil-runtime",
                "--features",
                ",".join(features),
                "--message-format=json",
            ]
        )
        records = [
            r
            for r in map(json.loads, log.splitlines())
            if r.get("profile", {}).get("opt_level") == "3"
        ]
        libc = library(records, "libc", {"default", "std"})
        dep = library(records, "sigil_runtime", set([*features, "default"]))
        binary = work / ("reader-" + str(len(outs)))
        require(
            not command(
                [
                    "rustc",
                    "--edition=2024",
                    "-O",
                    "-Dwarnings",
                    "-L",
                    f"dependency={CLI.parent / 'deps'}",
                    "--extern",
                    f"sigil_runtime={dep}",
                    "--extern",
                    f"libc={libc}",
                    work / "probe.rs",
                    "-o",
                    binary,
                ]
            ),
            "build output",
        )
        out = command([binary, "match" if "solver" in features else "mismatch"], work)
        require(
            not (work / "a").exists() and not (work / "aa").exists(),
            "unclean test directory",
        )
        outs.append(out)
    require(outs[0] == outs[1] and outs[2] == outs[3], "feature disagreement")
    return outs[0], outs[2]


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_channel : (1 : Nat) = 0 := False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `ReadChannel.Witness.canonical then `false_channel else n
  let statements""",
        )
        .replace(b'"channel-', b'"negative-')
    )


RUN = b"import ReadChannel.Witness\n#eval ReadChannel.Controls.cases ReadProvider.Witness.subject\n#eval ReadChannel.Controls.prefixes\n"


def validate(inputs, data):
    require(data.keys() == PINS.keys() | LOGS.keys(), "outputs")
    for k, pin in PINS.items():
        require(sha(data[k]) == pin, "unexpected " + k)
    for k, log in LOGS.items():
        require(data[k] == log, "unexpected " + k)
    require(
        inputs["plans.tsv"] == plans()
        and negative(inputs["Audit.lean"]) == data["Bad.lean"],
        "witness drift",
    )
    compare(data["paths.jsonl"], data["live.jsonl"], data["refused.jsonl"])


def produce(work, inputs):
    live, refused = native(work)
    data = {
        "live.jsonl": live,
        "refused.jsonl": refused,
        "Bad.lean": negative(inputs["Audit.lean"]),
    }
    return data


def links(graph, statements, provider):

    extra = set(statements) - set(provider)
    require(
        len(extra) == 45 and all(k.startswith("ReadChannel.") for k in extra),
        "new census",
    )
    for name, required in {
        "every_prefix": "binding bound_all prefix_state accepted precheck",
        "project": "simulate one future",
        "needs_seal": "simulate accounting",
        "quiet": "recorded match_source needs_seal",
        "rebind": "edit_after_open assessClosed",
        "failed_read": "recorded match_source",
        "required": "precheck completion drains blocks part",
        "Witness.canonical": "exact completion finished recorded accept",
        "Witness.example_run": "required precheck",
        "Witness.wrong": "Witness.rejected no_access",
    }.items():
        reached = audit.closure(graph, "ReadChannel." + name)
        require(
            {"ReadChannel." + word for word in required.split()} <= reached,
            "disconnected " + name,
        )
    for name, required in {
        "Witness.canonical": "ReadProvider.result ReadProvider.service ReadProvider.held ReadProvider.protected_prefix ReadProvider.IO.transition ReadProvider.Witness.subject",
        "Witness.example_run": "ReadProvider.Witness.accepted ReadStartup.Evidence.accepted",
        "Witness.wrong": "ReadStartup.Evidence.wrong",
        "failed_read": "ReadProvider.Failures.partial_read",
        "every_prefix": "ReadProvider.protected_prefix ReadProvider.IO.healthy",
    }.items():
        require(
            set(required.split()) <= audit.closure(graph, "ReadChannel." + name),
            "missing provider link " + name,
        )
