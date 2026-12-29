"""Mutation fence for the observation gate."""

import fcntl
import hashlib
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

import admission
import approval
import companion
import endpoint as model
import equations
import model as capture
import spectec
import supervisor
import tomllib
import validation
from baseline import (
    ROOT,
    RUNTIME,
    compare,
    index_items,
    reviewed_items,
    reviewed_surfaces,
    source_items,
)
from endpoint import verify_records
from model import (
    DIAGNOSTICS,
    ENGINE,
    HOST,
    SUBJECTS,
    check_profile,
    check_tests,
)
from pilot import first_line


class SupervisionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.report = self.root / "report.json"

    def launch(self, body, seconds=5):
        code = "import os, sys, time\nfd = int(sys.argv[1])\n" + body
        with supervisor.deadline(seconds) as check:
            return supervisor.supervise(
                [sys.executable, "-I", "-S", "-c", code], check, self.root
            )

    def test_exit_deadline_and_cancellation(self):
        written = "os.write(fd, b'{}')\n"
        self.assertEqual(self.launch(written), {})
        with self.assertRaises(RuntimeError):
            self.launch(written + "sys.exit(1)")
        with self.assertRaises(RuntimeError):
            self.launch(written + "os.kill(os.getpid(), 9)")
        with self.assertRaises(TimeoutError):
            self.launch(written + "time.sleep(20)", seconds=0.2)
        for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            prior = signal.getsignal(sig)
            with supervisor.deadline(5) as check:
                signal.raise_signal(sig)
                with self.assertRaises(InterruptedError):
                    supervisor.publish(self.root, {}, check)
            self.assertEqual(signal.getsignal(sig), prior)
        self.assertFalse(self.report.exists())

    def test_private_group_cleanup(self):
        # Descendant holds a file lock and acknowledges before its leader
        # exits. Check release without relying on when orphan zombies reap.
        path = self.root / "lock"
        child = (
            "import fcntl, sys, time\n"
            "with open(sys.argv[1], 'w') as f:\n"
            " fcntl.flock(f, fcntl.LOCK_EX)\n"
            " print('locked', flush=True)\n"
            " time.sleep(20)\n"
        )
        command = [sys.executable, "-I", "-S", "-c", child, str(path)]
        code = (
            "import subprocess\n"
            f"p = subprocess.Popen({command!r}, stdout=subprocess.PIPE)\n"
            "if p.stdout.readline() != b'locked\\n': sys.exit(1)\n"
            "os.write(fd, b'{}')\n"
        )
        self.assertEqual(self.launch(code), {})
        with path.open("r") as f:
            limit = time.monotonic() + 2
            while True:
                try:
                    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    if time.monotonic() >= limit:
                        self.fail("live replay descendant")
                    time.sleep(0.01)

    def test_incomplete_and_noncanonical_results(self):
        for raw in (
            b"",
            b"{",
            b"{}{}",
            b'{"a":0,"a":0}',
            b'{"v":NaN}',
            b" " * (supervisor.MAX_RESULT + 1),
        ):
            with self.subTest(size=len(raw)), tempfile.TemporaryFile() as f:
                f.write(raw)
                f.flush()
                with self.assertRaises(ValueError):
                    supervisor.receive(f.fileno())
        with self.assertRaises(ValueError):
            self.launch("pass")
        with self.assertRaises(ValueError):
            self.launch("os.write(fd, b'{')")
        self.assertFalse(self.report.exists())

    def test_regular_bounded_evidence(self):
        name = self.root / "fixture"
        name.write_bytes(b"abc")
        self.assertEqual(supervisor.bounded(name, 3), b"abc")
        with self.assertRaises(ValueError):
            supervisor.bounded(name, 2)
        link = self.root / "link"
        link.symlink_to(name)
        with self.assertRaises(OSError):
            supervisor.bounded(link)
        fifo = self.root / "fifo"
        os.mkfifo(fifo)
        with self.assertRaises(ValueError):
            supervisor.bounded(fifo)

    def test_publication_requires_time_and_exclusive_name(self):
        with supervisor.deadline(0) as check, self.assertRaises(TimeoutError):
            supervisor.publish(self.root, {}, check)
        self.assertFalse(self.report.exists())
        with supervisor.deadline(5) as check:
            supervisor.publish(self.root, {"one": 1}, check)
            with self.assertRaises(FileExistsError):
                supervisor.publish(self.root, {"two": 2}, check)
        self.assertEqual(json.loads(self.report.read_bytes()), {"one": 1})
        with self.assertRaises(FileExistsError):
            model.main(self.root)

    def test_incomplete_replay_cannot_publish(self):
        inputs = model.proof_inputs()
        payload = {
            "artifacts": {},
            "companions": {},
            "compiler": "sha256:" + "a" * 64,
            "evidence": {},
            "input_digest": model.input_digest(inputs),
            "peak_child_rss_bytes": 1,
        }
        for i, (change, reason) in enumerate(
            [
                ({"status": "research-only"}, "worker fields"),
                ({"peak_child_rss_bytes": True}, "worker memory"),
                ({"compiler": "stale"}, "worker compiler"),
                ({"artifacts": []}, "worker inventories"),
                ({"input_digest": "stale"}, "worker input"),
            ]
        ):
            dest = self.root / str(i)
            with (
                patch.object(supervisor, "supervise", return_value=payload | change),
                self.assertRaisesRegex(ValueError, reason),
            ):
                model.main(dest)
            self.assertFalse((dest / "report.json").exists())
        with (
            patch.object(supervisor, "supervise", return_value=payload),
            self.assertRaises(FileNotFoundError),
        ):
            model.main(self.root / "missing")
        self.assertFalse((self.root / "missing/report.json").exists())

    def test_isolated_replay_requires_one_pinned_worker_and_all_cases(self):
        path = self.root / "isolation.log"
        digest = "sha256:" + "c" * 64
        row = f"isolated worker {digest} signed decisions [(688, 0), (467, 565), (467, 565)]\n"
        path.write_text(row)
        self.assertEqual(model.worker_identity(self.root), digest)
        for bad in (
            "",
            row * 2,
            row[:-4],
            row.replace("688", "0"),
            row.replace("565", "566"),
            row.replace("signed ", "durable "),
            row.replace(digest, "none"),
        ):
            path.write_text(bad)
            with self.assertRaises(ValueError):
                model.worker_identity(self.root)


class ApprovalTests(unittest.TestCase):
    def test_rebuild_canonical_published_report(self):
        result = json.loads(
            supervisor.encode(
                dict(
                    artifacts={"line": 1, "echo": 2},
                    companions={},
                    compiler="fixture",
                    input_digest="test",
                    evidence={},
                    peak_child_rss_bytes=1,
                )
            )
        )
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(model, "confirm") as confirm,
            patch.object(model, "proof_inputs", return_value={}),
            patch.object(model, "profile"),
            patch.object(model, "worker_identity", return_value="fixture"),
            patch.object(model, "profile_target", return_value="fixture"),
        ):
            root = Path(tmp)
            report = model.report_data(root, {}, result, 1.5)
            supervisor.publish(root, report, lambda: None)
            path = root / "report.json"
            pin = approval.digest(path.read_bytes())
            self.assertEqual(approval.reviewed(root, pin), report)
            confirm.assert_called_once_with(root, {}, result)
            for change in [
                {"status": "approved"},
                {"extra": True},
                {"artifacts": {"line": 1, "echo": 2}},
            ]:
                raw = json.dumps(report | change, indent=2).encode() + b"\n"
                path.write_bytes(raw)
                with self.assertRaisesRegex(ValueError, "inconsistent research"):
                    approval.reviewed(root, approval.digest(raw))

    def test_only_valid_policy_overrides(self):
        for name in approval.SOURCES:
            self.assertEqual(
                approval.header(name, 1, 4096, 2**64 - 1), companion.header(name)
            )
        self.assertEqual(len(approval.header("echo", 2, 4096, 0)), 29)
        for args in [
            ("line", 0, 1, 2),
            ("line", 2**64, 1, 2),
            ("line", 2, 4097, 5000),
            ("echo", 2, 1, -1),
            ("echo", 2, 1, 2**64),
            ("advance", 2, 0, 0),
            ("line", 2, 4096, 4096),
            ("omit", 1, 0, 1),
        ]:
            with self.assertRaises(ValueError):
                approval.header(*args)

    def test_external_pin_precedes_parsing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "report.json").write_bytes(b"invalid")
            with self.assertRaisesRegex(ValueError, "unapproved report"):
                approval.reviewed(root, b"a" * 32)
        for value in ["a" * 63, "a" * 65, "0" * 64, "A" * 64, "z" * 64]:
            with self.assertRaises(ValueError):
                approval.field(value)


class BaselineTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        (self.out / "cases.jsonl").write_bytes((ROOT / "cases.jsonl").read_bytes())
        (self.out / "coverage.tsv").write_text(reviewed_items())
        (self.out / "surfaces.sha256").write_bytes(reviewed_surfaces())

    def test_replay_and_mutations(self):
        compare(self.out)
        for name, edit in [
            ("coverage.tsv", lambda x: x + "opcode\tnew\tpending\tbackend\tfixture\n"),
            ("coverage.tsv", lambda x: x + x.splitlines()[0] + "\n"),
            ("coverage.tsv", lambda x: x.replace("pending", "proved", 1)),
            ("coverage.tsv", lambda x: x.partition("\n")[2]),
            (
                "coverage.tsv",
                lambda x: x.removesuffix((ROOT / "m4-launcher.tsv").read_text()),
            ),
            (
                "cases.jsonl",
                lambda x: x.replace(
                    '"solver_verified":true', '"solver_verified":false', 1
                ),
            ),
            ("cases.jsonl", lambda x: x.replace('"I013"', '"I014"', 1)),
            ("cases.jsonl", lambda x: x.replace('"outer":"', '"outer":"00', 1)),
            ("surfaces.sha256", lambda x: x + "new\n"),
            (
                "surfaces.sha256",
                lambda x: x.replace("pilot/catalogue.rs", "unknown.rs"),
            ),
        ]:
            path = self.out / name
            original = path.read_text()
            path.write_text(edit(original))
            with self.assertRaises(ValueError):
                compare(self.out)
            path.write_text(original)

    def test_domain(self):
        with self.assertRaises(ValueError):
            first_line(b"\n" * 4097)
        self.assertEqual(first_line(b"\xff\x00\r\n\n"), (b"\xff\x00\r\n", 4))

    def test_companion_requires_current_inputs_and_complete_evidence(self):
        # Synthetic files exercise drift detection. Only the integrated
        # replay can reproduce the real kernel results.
        out = self.out
        for filename in companion.EVIDENCE:
            (out / filename).write_text(filename)
        compiler = "sha256:" + "1" * 64
        records = {}
        for name in ("echo", "advance", "line"):
            (out / f"{name}.bundle").write_text(name)
            data = companion.expected(out, name, compiler, b"\0\0")
            self.assertEqual(len(data), 189)
            (out / f"{name}.fcp").write_bytes(data)
            records[f"{name}.fcp"] = hashlib.sha256(data).hexdigest()
        with self.assertRaises(ValueError):
            companion.check_materials(out)
        pin = out / "pins.rs"
        pin.write_bytes(companion.materials(out))
        with (
            patch.object(companion, "host_files", return_value=companion.host_files()),
            patch.object(companion, "MATERIALS", pin),
        ):
            companion.check_materials(out)
            companion.verify(out, records, compiler)
            for file in [
                *companion.EVIDENCE,
                "echo.bundle",
                "materials.rs",
                "pins.rs",
                "line.fcp",
                "advance.fcp",
            ]:
                path = out / file
                original = path.read_bytes()
                path.write_bytes(original + b"x")
                with self.assertRaises(ValueError):
                    companion.verify(out, records, compiler)
                path.write_bytes(original)
            with self.assertRaises(ValueError):
                companion.verify(out, records, "sha256:" + "2" * 64)
            with self.assertRaises(ValueError):
                companion.verify(out, {}, compiler)
            # Even recomputing the digest after a same-size substitution fails.
            (out / "line.fcp").write_bytes((out / "advance.fcp").read_bytes())
            records["line.fcp"] = records["advance.fcp"]
            with self.assertRaises(ValueError):
                companion.verify(out, records, compiler)
        self.assertEqual(first_line(b""), (b"", 1))

    def test_replay_requires_named_cases(self):
        summary = "test result: ok. 2 passed; 0 failed; 0 ignored;"
        lines = f"test recheck ... ok\ntest cache ... ok\n{summary}"
        required = ["recheck", "cache"]
        check_tests(lines, "probe", 2, required)
        for incomplete in (["cache"], ["cache", "cache"], [*required, "cache"]):
            with self.assertRaises(ValueError):
                check_tests(lines, "probe", 2, incomplete)
        for mutation in (
            lines.replace("recheck", "other"),
            lines.replace("cache", "recheck"),
            lines.replace("cache ... ok", "cache ... ignored"),
            lines.replace("0 ignored", "1 ignored"),
            lines + "\n" + summary,
            summary,
        ):
            with self.assertRaises(ValueError):
                check_tests(mutation, "probe", 2, required)

    def test_failed_replay_keeps_private_log_without_acceptance(self):
        # Even convincing stdout cannot override a nonzero exit or timeout.
        content = (
            b"test probe ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n"
        )
        for problem in (
            subprocess.CalledProcessError(1, "cargo"),
            subprocess.TimeoutExpired("cargo", 2400),
        ):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)

                def fail(args, *, stdout, check, timeout, problem=problem):
                    self.assertTrue(check)
                    self.assertEqual(timeout, 2400)
                    stdout.write(content)
                    raise problem

                with (
                    patch.object(subprocess, "run", side_effect=fail),
                    patch.object(capture, "check_tests") as validate,
                    self.assertRaises(type(problem)),
                ):
                    model.run_tests(root, "probe", "sigil", "", [], 1, ["probe"])
                validate.assert_not_called()
                self.assertEqual((root / "probe.log").read_bytes(), content)
                self.assertFalse((root / "report.json").exists())
                with self.assertRaises(FileExistsError):
                    model.run_tests(root, "probe", "sigil", "", [], 1, ["probe"])

    def test_admission_history(self):
        rows = []
        for name in admission.IMAGES:
            rows.append(f"Admission {name} checked 24 faults")
            for route in admission.ROUTES:
                rows.extend(admission.calls(name, route))
        good = "\n".join(rows)
        results = admission.check(good)
        self.assertEqual(len(results), 432)
        self.assertEqual(sum(" ok " in row for row in results), 75)
        for changed in (
            rows[1:],
            rows[:-1],
            [*rows, rows[-1]],
            list(reversed(rows)),
            [
                row.replace("stillLost assumptions_unmet", "stillLost rejected")
                for row in rows
            ],
            [
                row.replace("through ok 2 [255,10]", "through ok 2 [255]")
                for row in rows
            ],
            [row.replace("ok 0 []", "ok 1 []") for row in rows],
            [row.replace("grant8 rejected", "grant8 ok 0 []") for row in rows],
            [row.replace("grant9 rejected", "grant9 ok 0 []") for row in rows],
        ):
            with self.assertRaises(ValueError):
                admission.check("\n".join(changed))

    def test_bound_frames(self):
        payloads = {i: bytes([i]) * i for i in range(1, 14)}
        chunks = [
            bytes([i]) + len(v).to_bytes(4, "little") + v for i, v in payloads.items()
        ]
        header = b"SIGIL-FC\x01"
        raw = header + b"".join(chunks)
        self.assertEqual(model.split_record(raw), payloads)
        for bad in [
            raw[:-1],
            raw + b"x",
            raw[1:],
            raw[:9],
            raw[:11],
            header + chunks[0] + raw[9:],
        ]:
            with self.assertRaises(ValueError):
                model.split_record(bad)
        pos = len(header)
        for i, c in enumerate(chunks):
            for change in [bytes([i]) + c[1:], c[:1] + b"\xff" * 4 + c[5:]]:
                with self.assertRaises(ValueError):
                    model.split_record(raw[:pos] + change + raw[pos + len(c) :])
            pos += len(c)

    def test_raw_sources(self):
        sources = model.raw_claims.sources()
        self.assertEqual(len(set(sources)), 64)
        self.assertEqual(sources[-1].name, "RawClaimSurface.lean")
        self.assertTrue(set(sources).issubset(companion.proof_files()))
        self.assertEqual(
            model.raw_claims.checker_identity(),
            "1275f214fe3b76b10eac96cb3eda81a5a6314b2add7cad47b0d8fc3d12c61e77",
        )
        for bad in [
            b"",
            b"CSIR\x08" + b"\0" * 7,
            b"CSIR\x09" + b"\0" * 7,
            b"CSIR\x09\0\0\0\x01\0\0\0",
        ]:
            with self.assertRaises(ValueError):
                model.raw_claims.counts(bad)

    @patch.object(model, "manifest")
    def test_changed_replay_record(self, pins):
        records = {}
        for name in SUBJECTS:
            forms = (
                ["rejected"]
                if name in DIAGNOSTICS
                else ["air", "bundle", "a1", "a2", "entry", "wasm", "outer"]
            )
            for form in forms:
                key = f"{name}.{form}"
                data = b"" if form == "outer" else key.encode()
                (self.out / key).write_bytes(data)
                records[key] = hashlib.sha256(data).hexdigest()
        self.assertEqual(len(records), 44)
        with self.assertRaisesRegex(ValueError, "changed pilot images"):
            verify_records(self.out, records)
        pins.return_value = {"images": records}
        verify_records(self.out, records)
        for key in records:
            path = self.out / key
            data = path.read_bytes()
            path.write_bytes(data + b"x")
            with self.assertRaisesRegex(ValueError, "changed record"):
                verify_records(self.out, records)
            path.write_bytes(data)
        records.pop("echo.air")
        with self.assertRaisesRegex(ValueError, "incomplete replay inventory"):
            verify_records(self.out, records)

    def test_profile_edges(self):
        locked = tomllib.loads(Path("Cargo.lock").read_text())["package"]
        raw = ENGINE.read_bytes()
        host = bytes.fromhex(HOST.read_text())
        check_profile(raw, host, locked)
        with self.assertRaisesRegex(ValueError, "unreviewed engine"):
            check_profile(raw.replace(b"4096", b"4097"), host, locked)
        with self.assertRaisesRegex(ValueError, "host"):
            check_profile(raw, host + b"x", locked)
        compiler = next(p for p in locked if p["name"] == "sigil-compiler")
        deps = compiler["dependencies"]
        deps[deps.index("wasmparser 0.246.2")] = "wasmparser 0.255.0"
        with self.assertRaisesRegex(ValueError, "sigil-compiler/wasmparser"):
            check_profile(raw, host, locked)

    def test_spec_pins(self):
        manifest = spectec.pins()
        self.assertEqual(len(manifest["sha256"]), 21)
        interpreter = self.out / manifest["interpreter"]["path"]
        interpreter.parent.mkdir(parents=True)
        interpreter.write_bytes(b"modified")
        with self.assertRaisesRegex(ValueError, "numerics.ml"):
            spectec.read_numerics(self.out, manifest)
        copy = self.out / "pins.json"
        copy.write_text(spectec.MANIFEST.read_text().replace("wasm-latest", "other"))
        with (
            patch.object(spectec, "MANIFEST", copy),
            self.assertRaisesRegex(ValueError, "SpecTec pins"),
        ):
            spectec.pins()
        table = self.out / "SpecTable.lean"
        table.write_text(spectec.TABLE.read_text().replace("0x53", "0x54"))
        with (
            patch.object(spectec, "TABLE", table),
            self.assertRaisesRegex(ValueError, "SpecTec table drift"),
        ):
            spectec.pins()
        first = next(iter(manifest["sha256"]))
        (self.out / first).write_text("modified")
        with self.assertRaisesRegex(ValueError, first):
            spectec.read_sources(self.out)

    def test_active_validation_rules(self):
        current = "rule Instr_ok/local.set:\n  C |- LOCAL.SET x : t ->_(x) eps\n"
        stale = current.replace("_(x)", "")
        source = validation.active(f"(;\n{stale};)\n;; ignore this line\n{current}")

        def assignment(text):
            return validation.signature(text, "local.set", "LOCAL.SET x", {"t": "[t]"})

        self.assertEqual(assignment(source), "⟨[t], [x], []⟩")
        self.assertEqual(assignment(stale), "⟨[t], [], []⟩")
        for invalid in [
            current + stale,
            current + "  -- if false\n",
            current + "\n  -- if false\n",
            current.replace("t ->", "unknown ->"),
            current.replace("_(x)", "_(y)"),
        ]:
            with self.assertRaises(ValueError):
                assignment(invalid)
        with self.assertRaisesRegex(ValueError, "unsupported comment"):
            validation.active("(;\n" + current)

    def test_arithmetic_language(self):
        def read(source, test=False):
            return equations.Parser(source, ["N", "x", "y"]).complete(test=test)

        self.assertEqual(
            read("x + y * 2^N"), "(.add .left (.mul .right (.pow (.lit 2) .width)))"
        )
        self.assertEqual(read("x - y - 1"), "(.sub (.sub .left .right) (.lit 1))")
        self.assertEqual(
            read("x <= y < N", True), "(.both (.le .left .right) (.lt .right .width))"
        )
        self.assertEqual(read("x > y", True), read("y < x", True))
        for invalid in [
            "",
            "3.0",
            "x *",
            "y 0",
            "(y",
            "N)",
            "z",
            "$signed_(N, x)",
            "x -- if 1",
            "x + y;",
        ]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                read(invalid)
        with self.assertRaises(ValueError):
            read("x + y", True)

    def test_distinct_methods(self):
        rows = list(source_items())
        self.assertIn(
            ("runtime", "pilot/0/execute", "runtime", RUNTIME / "ephemeral/pilot.rs"),
            rows,
        )
        names = [
            key
            for kind, key in index_items(rows)
            if kind == "library"
            and key.startswith("sigil/vec.sigil/")
            and key.endswith("/fn/map")
        ]
        self.assertEqual(len(names), 5)
        with self.assertRaisesRegex(ValueError, "duplicate identity"):
            index_items([*rows, rows[0]])


if __name__ == "__main__":
    unittest.main()
