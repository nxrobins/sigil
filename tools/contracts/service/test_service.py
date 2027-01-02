"""Replay all development obligations and require negative controls."""

import json
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit
import check
from audit import CORE_ROOTS, HERE, READ_ROOTS, c, names

STORAGE = names(
    "ServiceStorage",
    "publication refines rejected unfunded paid published stableRead found deleted writePrefix traceSafe everyPrefix runRefines resumeWrite resumePut examples",
)
ACTORS = names(
    "ServiceActors",
    "all_schedules safety compose denial transfer no_reuse cancellation restart fault_retains resume_retains progress eventual",
)
EXAMPLES = names(
    "ServiceActors",
    "development refusals BatchExample.boot_valid interrupted continued",
)
FIXED = HERE / "example"
COMMAND = [sys.executable, "-ISB", HERE / "check.py", FIXED / "read.json"]
REPLAY = [*COMMAND, FIXED / "review.json", FIXED / "trace.json"]


class Service(unittest.TestCase):
    def prove(self, code, expected, checker=audit.check):
        start = time.monotonic()
        result = checker(code, expected)
        self.assertEqual(list(result["roots"]), expected)
        print(
            len(expected),
            "roots",
            result["size"],
            "bytes",
            result["sha256"],
            f"{time.monotonic() - start:.2f}s",
            flush=True,
        )

    def test_stream(self):
        self.prove(audit.source(audit.STREAM), audit.REPLAY_ROOTS)

    def test_storage(self):
        self.prove(
            audit.source(("Core", *audit.STORE, "storage/Bridge")),
            [*CORE_ROOTS, *STORAGE, "ServiceStorage.cuts", "ServiceStorage.implements"],
        )

    def test_actors(self):
        self.prove(
            audit.source(audit.ACTORS),
            [
                *CORE_ROOTS,
                *ACTORS,
                *names(
                    "ServiceActors",
                    "responds linearize cut_safe checked replay_safe reject_forged",
                ),
                *EXAMPLES,
                *names("ServiceActors.Controls", "actual_checked declined fair"),
            ],
        )

    def test_protocol(self):
        guest = audit.component(FIXED, "shard", "inbox__slot")
        self.prove(
            audit.source((*audit.EXAMPLE, "example/Unique"), guest),
            [
                "Broad.subject",
                *CORE_ROOTS,
                *READ_ROOTS,
                *STORAGE,
                *names(
                    "Inbox",
                    "layout guest dispatch no_dispatch metered published runs Example.witnesses",
                ),
                *names("Inbox.Determinism", "sameEdge unique onlySlot"),
            ],
        )

    def test_wrong_components(self):
        original = c.read(FIXED / "shard.source")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "wrong.source"
            review = Path(tmp) / "review.json"
            args = [
                sys.executable,
                "-ISB",
                HERE.parent / "broad/component/check.py",
                path,
                FIXED / "shard.contract.json",
                FIXED / "shard.hints.json",
            ]
            for pattern, replacement in (
                (b"% 256", b"% 255"),
                (b"i < n", b"i + 1 < n"),
            ):
                with self.subTest(pattern=pattern):
                    self.assertEqual(original.count(pattern), 1)
                    path.write_bytes(original.replace(pattern, replacement))
                    entry = ["--entry", "inbox__slot"]
                    review.write_bytes(
                        subprocess.check_output(
                            [*args, *entry, "--propose"], timeout=80
                        )
                    )
                    self.refused([*args, review, *entry], b"unproved: path obligations")

    def test_history(self):
        code = audit.source(
            ("Legacy", "actor/Actors", "actor/Examples", "actor/Match"), b""
        )
        self.prove(
            code,
            [
                "StreamLine.sound",
                "StreamLine.no_grants",
                "FileWrite.sound",
                "FileWrite.no_rollback",
                "KeyValue.sound",
                "KeyValue.put_cut",
                "ActorTransfer.unique_move",
                "ActorTransfer.no_rollback",
                "ActorBatches.schedule_prefix",
                "ActorBatches.interior",
                "ActorBatches.eventual",
                "ActorBatches.Witness.interrupted_drain",
                "ActorBatches.Witness.continued",
                *names("ServiceHistory", "stream write storage retained"),
                *ACTORS,
                *EXAMPLES,
                *names("ServiceHistory.Match", "before during after"),
            ],
            audit.legacy,
        )

    def refused(self, args, why):
        res = subprocess.run(args, capture_output=True, timeout=80)
        self.assertEqual(
            (res.returncode, res.stdout, res.stderr),
            (1, b"", b"Refused: " + why + b"\n"),
        )

    def test_replay(self):
        review = subprocess.check_output([*COMMAND, "--propose"], timeout=10)
        self.assertEqual(review, c.read(FIXED / "review.json"))
        evidence = subprocess.check_output(REPLAY, timeout=80)
        self.assertIs(json.loads(evidence)["authority"], False)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "evidence"
            path.write_bytes(evidence)
            self.assertEqual(
                subprocess.check_output([*REPLAY, "--evidence", path], timeout=80),
                evidence,
            )
            path.write_bytes(evidence.replace(b"false", b"true"))
            self.refused([*REPLAY, "--evidence", path], b"stale evidence")
            path.write_bytes(review.replace(b"false", b"true"))
            self.refused([*COMMAND, path, REPLAY[-1]], b"review mismatch")
            path.write_bytes(c.read(FIXED / "read.json") + b" ")
            self.refused([*COMMAND[:3], path, *REPLAY[-2:]], b"review mismatch")

    def test_refusals(self):
        counterexamples = []
        cases = audit.source(audit.STREAM) + b"namespace ServiceRead\n"
        spec = check.script(c.read(FIXED / "read.json"))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "candidate"
            for reason in (
                "wrong chunk",
                "cursor rollback",
                "wrong ticket",
                "omitted EOF",
                "extra event",
                "false fuel",
                "false reply",
            ):
                with self.subTest(reason=reason):
                    value = c.decode(c.read(FIXED / "trace.json"))
                    events = value["events"]
                    if reason == "wrong chunk":
                        events[0][2][1][0] = 254
                        value["replies"][0][1][0] = 254
                        for _, state, _ in events:
                            state[0][0] = 254
                        value["final"][0][0] = 254
                    if reason == "cursor rollback":
                        events[1][1][0] = []
                    if reason == "wrong ticket":
                        events[1][0][4] = 0
                    if reason == "omitted EOF":
                        events.pop(3)
                        value["replies"].pop(3)
                    if reason == "extra event":
                        events.append(events[-1])
                        value["replies"].append(events[-1][2])
                    if reason == "false fuel":
                        value["final"][2] += 1
                    if reason == "false reply":
                        value["replies"][-1] = [2, []]
                    path.write_bytes(c.canonical(value))
                    self.refused([*REPLAY[:-1], path], b"Lean replay failed")
                    # An infrastructure failure or timeout cannot establish a refusal.
                    name = "negative" + str(len(counterexamples))
                    counterexamples.append("ServiceRead." + name)
                    data = check.transcript(c.read(path))
                    cases += f"theorem {name} : verifies {spec} {data} = false := by decide +kernel\n#print axioms {name}\n".encode()
        self.prove(
            cases + b"end ServiceRead\n", [*audit.REPLAY_ROOTS, *counterexamples]
        )

    def test_closed_data(self):
        for x in (True, "#eval", 0.1, -1, 2**31, [0], None):
            with self.assertRaises(c.Refused):
                check.nat(x)
        for raw in (b'{"a":0,"a":0}', b"{}", b"[" * 1200 + b"]" * 1200, b"NaN"):
            with self.assertRaises((c.Refused, RecursionError)):
                check.script(raw)
        for data in ([3, [256]], [0, [1]], [6, []], [3, [0] * 257]):
            with self.assertRaises(c.Refused):
                check.answer(data)
        with self.assertRaisesRegex(c.Refused, "proof size"):
            audit.check(b" " * (audit.derive.LIMIT + 1), ["test"])
        for code in (
            b"theorem demo : True := trivial\n#print axioms demo\n",
            b"axiom fraud : False\n#print axioms fraud\n",
        ):
            with self.assertRaisesRegex(c.Refused, "unexpected"):
                audit.check(b"import Std\n" + code, ["fraud"])


if __name__ == "__main__":
    unittest.main()
