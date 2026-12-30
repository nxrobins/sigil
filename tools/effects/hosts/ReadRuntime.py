"""Offline ReadRuntime witness generation and cross-checks."""

import itertools
import json
from pathlib import Path

from baseline import require
from supervisor import bounded, encode

from functional_evidence import audit
from functional_evidence.audit import sha
from hosts.common import CLI, command

PINS = {
    "Bad.lean": "31f5760c9427937281bfaed8e6f36521d139cd4b8a55a0ceb6add32cd3f9d01d",
    "Evidence.lean": "963b8dc55d528e0fea25768b7101177439157fcb5df0dcf13784d2eddfa923ab",
    "cases.jsonl": "6ea8d465a0c47289b0fa807ff2ed1512a37202036345282e88939a1143094a3a",
    "listing.json": "cddace0fd753fd8a1e94aca524cd53a33f9a975dc546aaa7fa5a31653d5cb8e4",
    "live.jsonl": "32f9c19961da9ea7121e7e2bd296df4bd9d72be3b42c1a6db1ab3e7826c19489",
    "runtime-closures.jsonl": "a696155fce96d0cfb094fe28a6d66c853254940e01f7317f96c25b5ec4255b32",
    "runtime-dependencies.jsonl": "f3c0c4ffb773ed524c5916d8ce30b2b7f867e59994e72be4a8e1d41ca6ec7a16",
    "runtime-statements.jsonl": "9fc3dc1403e91f2ae40c16f2ee2e344e163210924c60d85eb4a1f39beb761c1b",
}

LOGS = {
    "audit.log": b"Audited 181 theorems and 5169 declarations\n",
    "bad.log": b"Bad.lean:18:0: error: unexpected assumption false_read [planted, propext, Classical.choice, Quot.sound]\n",
    "controls.log": b"88 listing edits refused, 516 model observations and 996 release observations matched\n",
    "fixture.log": b"40 read_path blocks and eight helper listings reproduced, including 19 helper blocks\n",
}


def literal(data):
    lifted = json.loads(data["listing.json"])

    def listing(pairs):
        return (
            "[" + ",\n".join(f"({pc},{json.dumps(body)})" for pc, body in pairs) + "]"
        )

    blocks = listing(lifted["blocks"])
    boundary = "[" + ",\n".join(map(listing, lifted["boundary"])) + "]"
    return (
        """import ReadRuntime.Controls
import ReadRuntime.Inverse
import CsvRead.Witness

namespace ReadRuntime.Evidence
open CsvRead
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

def raw : Listing := %s

def boundary : List Listing := %s

def captured : Artifact := ⟨raw,boundary,CsvRead.Evidence.held⟩

theorem reproduced : raw = listing ∧ boundary = helpers := by decide +kernel

theorem accepted : ReadRuntime.check captured = true := by
  simp [ReadRuntime.check,captured,matches_listing,reproduced,CsvRead.Evidence.original]

theorem contract : ReadRuntime.Meets captured := ReadRuntime.sound.mp accepted

theorem outcome {h r m b} (stable : Stable (h.world r) r) (ys) :
    (∃ hist obs, verify captured r h m b = some (.ran hist obs (.ok ys))) ↔
      Placed h.arena r m ∧ b < 18446744073709551616 ∧
      ∃ xs, Delivered r (h.world r) xs ∧ xs.length < b ∧ ys = header xs := by
  rw [answer_iff stable,and_iff_right (ReadRuntime.exact.mp accepted)]

theorem possible :
    (∃ hist obs, verify captured Sample.request Cases.basic Sample.memory 7 =
      some (.ran hist obs (.ok [97,44,98]))) ∧
    (∃ hist obs, verify captured Sample.request Cases.basic Sample.memory 6 =
      some (.ran hist obs .fuel)) := Cases.possible contract

theorem wrong :
    ReadRuntime.check {captured with guest := CsvRead.Evidence.altered} = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have raw := (Bool.and_eq_true _ _).mp pass
  exact CsvRead.Evidence.refused (CsvRead.sound.mp raw.2)

theorem changed {a} (different : a ≠ captured) (r h m b) : verify a r h m b = none :=
  mismatch (fun x => different (x.trans (ReadRuntime.exact.mp accepted).symm)) r h m b

end ReadRuntime.Evidence
""".replace("%s", blocks, 1)
        .replace("%s", boundary, 1)
        .encode()
    )


def negative(script):
    return (
        script.replace(
            b"open Lean",
            b"""open Lean
axiom planted : False
theorem false_read : ReadRuntime.Meets {ReadRuntime.Evidence.captured with raw := []} :=
  False.elim planted""",
        )
        .replace(
            b"  let statements",
            b"""  roots := roots.map fun n => if n == `ReadRuntime.Evidence.contract then `false_read else n
  let statements""",
        )
        .replace(b'"runtime-', b'"negative-')
    )


RUN = b"import Evidence\n#eval ReadRuntime.Controls.observations ReadRuntime.Evidence.captured\n"

ROUTES = [
    [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 74, 73, 63, 64, 65],
    [
        0,
        1,
        2,
        4,
        6,
        7,
        8,
        9,
        11,
        12,
        13,
        14,
        22,
        51,
        52,
        53,
        54,
        56,
        57,
        59,
        60,
        61,
        62,
        65,
    ],
    [
        0,
        1,
        2,
        4,
        6,
        7,
        8,
        9,
        11,
        12,
        13,
        14,
        22,
        51,
        52,
        53,
        54,
        56,
        57,
        58,
        74,
        63,
        64,
        65,
    ],
    [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14, 22, 51, 52, 53, 55, 81, 74, 63, 64, 65],
    [0, 1, 2, 4, 6, 7, 8, 10, 79, 63, 64, 65],
    [0, 1, 2, 5, 64, 65],
]


def samples(sep):
    for n in range(4):
        for word in itertools.product([0, 10, 13, 44, 255], repeat=n):
            end = next((k for k, c in enumerate(word) if c in (sep, 13)), n)
            for budget in [0, n, n + 1] if n else [0, 1, 2]:
                yield [801, budget] if budget <= n else [0, n + 1, *word[:end]]


def traces():
    yield [-400, 1, 1025, 0, 2, *ROUTES[5]]
    yield [-413, 2, 66561, 0, 2, *ROUTES[5]]
    yield [-404, 1, 1027, 0, 4, *ROUTES[4]]
    yield [-403, 1, 1027, 1, 5, *ROUTES[0]]
    for _ in range(3):
        yield [-404, 1, 1027, 0, 7, *ROUTES[3]]
    yield [-413, 1, 1027, 0, 7, *ROUTES[2]]
    for n in [0, 6, 64509, 64510, 130045]:
        extra = (1027 + n - 1) // 65536
        for grow, bump, copy in itertools.product((False, True), repeat=3):
            reserved = (not extra or grow) and bump
            written = reserved and copy
            yield [
                (1027 << 32) + n if written else -500,
                1 + extra * grow,
                1027 + n * reserved,
                0,
                7 + reserved + written,
                *ROUTES[1],
            ]


def sessions(raw):
    expected = [*samples(10), *traces()]
    require(len(expected) == 516 and len(raw.splitlines()) == 516, "case coverage")
    require([encode(r) for r in expected] == raw.splitlines(), "observation differs")


def boundaries():
    # Successful delivery scans the entire vector even with an early CR.
    # Zero for a trapped call is an unavailable counter, not proof of cost.
    fit = 65536 - 1024 - len(b"data/in")
    cap = 5 << 20
    for n in [fit - 1, fit, fit + 1, fit + 65536, fit + 65537, cap - 1, cap, cap + 1]:
        if n > cap:
            yield from [[-413, 0]] * 3
            continue
        yield [801, n]
        yield [0, n + 1, 65]
        yield [0, n + 1, 65] if n <= fit else [-500, 0]
    for code in (400, 404, 413, 404, 404, 403):
        yield [-code, 0]


def live(raw, lean):
    rows = [json.loads(line) for line in raw.splitlines()]
    expected = [
        r for sep in (10, 44) for r in itertools.chain(samples(sep), boundaries())
    ]
    require(len(rows) == len(expected) == 996, "runtime coverage")
    require(
        rows == expected
        and rows[:468] == list(map(json.loads, lean.splitlines()[:468])),
        "runtime observation differs",
    )


def exercise(work):
    listing = bounded(work / "listing.json")
    require(sha(listing) == PINS["listing.json"], "changed projection")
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
    wanted = {"sigil_runtime"}
    libs = {}
    built = []
    for entry in map(json.loads, log.splitlines()):
        if entry["reason"] != "compiler-artifact":
            continue
        name = entry["target"]["name"]
        if name == "sigil":
            built.append(Path(entry["executable"]))
        if name in wanted:
            require(
                set(entry["features"]) == {"default", "solver"}
                and entry["profile"]["opt_level"] == "3",
                "runtime profile differs",
            )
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
        not command([*args, work / "ReadRuntime/probe.rs", "-o", probe]),
        "unexpected build output",
    )
    return {
        "listing.json": listing,
        "fixture.log": LOGS["fixture.log"],
        "live.jsonl": command([probe], work),
    }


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
    sessions(data["cases.jsonl"])
    live(data["live.jsonl"], data["cases.jsonl"])


def produce(work, inputs):
    data = exercise(work)
    data["Evidence.lean"] = literal(data)
    data["Bad.lean"] = negative(inputs["Audit.lean"])
    return data


def links(graph, statements, provider):

    def connected(name, required):
        reached = audit.closure(graph, "ReadRuntime.Evidence." + name)
        require(set(required.split()) <= reached, "disconnected " + name)

    connected(
        "contract",
        """
      ReadRuntime.Evidence.accepted ReadRuntime.Evidence.reproduced ReadRuntime.matches_listing
      ReadRuntime.sound ReadRuntime.executes ReadRuntime.enumerated ReadRuntime.correspondence
      ReadRuntime.hook_iff ReadRuntime.stop_before_read ReadRuntime.stability_iff
      ReadRuntime.physical ReadRuntime.destination ReadRuntime.agrees ReadRuntime.delivered_iff
      CsvRead.Evidence.original CsvRead.successful_iff CsvRead.physical_line CsvRead.out_of_fuel
    """,
    )
    connected(
        "outcome",
        "ReadRuntime.answer_iff ReadRuntime.prerequisites ReadRuntime.exact CsvRead.required",
    )
    connected("possible", "ReadRuntime.Evidence.contract ReadRuntime.Cases.possible")
    connected("wrong", "CsvRead.Evidence.refused")
    connected("changed", "ReadRuntime.exact ReadRuntime.mismatch")
