"""Disposable operator and live route tests. All signing keys expire with the directory."""

import hashlib
import json
import os
import select
import shutil
import socket
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import prepare as p  # noqa: E402

sys.path.insert(0, str(HERE.parent / "guest"))
import slices  # noqa: E402

BIN = p.BIN
CLI = BIN / "sigil-protected"
REQUIRE = "--require-functional-contract"
PROVISION = "--provision-functional-contract"
GUEST = HERE.parent / "guest/qualification"
FORGE = ["forge", "--fuel", "3", "--input-hex", "00004142", "--json"]
SERVE = ["serve", "127.0.0.1:0", "4"]


def run(*args, data=b"", env=None):
    return subprocess.run(args, env=env, input=data, capture_output=True, timeout=210)


def openssl(*args):
    return subprocess.check_output(["openssl", *args], timeout=10)


def line(value):
    return p.c.canonical(value) + b"\n"


def receive(proc):
    if not select.select([proc.stdout], [], [], 210)[0]:
        raise TimeoutError("protected response")
    return proc.stdout.readline()


class Floor:
    def __init__(self, operator, cleanup):
        tmp = tempfile.TemporaryDirectory(dir="/tmp")
        cleanup(tmp.cleanup)
        self.path = Path(tmp.name).resolve() / "floor"
        self.proc = subprocess.Popen(
            [BIN / "sigil-protected-floor", self.path, operator],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        cleanup(self.stop)
        self.key, self.domain = receive(self.proc).decode("ascii").split()
        if self.domain != p.domain(operator, self.key):
            raise ValueError("wrong witness domain")

    def stop(self):
        if self.proc.poll() is None:
            self.proc.terminate()
        self.proc.communicate(timeout=5)


def generate(directory):
    # A third implementation and statement, with no change to any checker.
    program = json.loads((GUEST / "D1.program.json").read_bytes())
    program["fold"]["stop"] = ["==", "b", 44]
    program["output"] = "prefix"
    spec = json.loads((GUEST / "D1.spec.json").read_bytes())
    spec["output"] = "prefix"
    spec["fold"]["stop"] = ["==", 44, "b"]
    source = slices.render(program)
    for suffix, raw in (
        ("program.json", line(program)),
        ("spec.json", line(spec)),
        ("source", source),
        ("review.json", line(slices.bind(spec, program, source))),
    ):
        (directory / ("comma." + suffix)).write_bytes(raw)


class Suite(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.addClassCleanup(os.umask, os.umask(0o077))
        temporary = tempfile.TemporaryDirectory(dir=p.c.ROOT / "target")
        cls.addClassCleanup(temporary.cleanup)
        cls.root = Path(temporary.name)
        cls.key = cls.root / "ephemeral.pem"
        openssl("genpkey", "-algorithm", "Ed25519", "-out", cls.key)
        pub = openssl("pkey", "-in", cls.key, "-pubout", "-outform", "DER")[-32:].hex()
        cls.pub = pub
        witness = Floor(pub, cls.addClassCleanup)
        generate(cls.root)
        cls.proposals = {}
        for name, invariant in (("D1", "count"), ("D2", "bytes"), ("comma", "count")):
            source = cls.root if name == "comma" else GUEST
            args = [
                str(source / (name + "." + ext))
                for ext in ("program.json", "spec.json", "source", "review.json")
            ]
            args.extend(
                [
                    str(cls.root / name),
                    str(cls.root),
                    "--key",
                    pub,
                    "--domain",
                    witness.domain,
                    "--floor",
                    str(witness.path),
                    "--floor-key",
                    witness.key,
                    "--invariant",
                    invariant,
                    "--generation",
                    "1",
                    "--minimum",
                    "0",
                    "--route",
                    "forge",
                    "--limit",
                    "4096",
                    "--low",
                    "0",
                    "--high",
                    "255",
                    "--budget",
                    "4097",
                ]
            )
            cls.proposals[name] = p.prepare(p.parser().parse_args(args))
            raw = (cls.root / name / "config.json").read_bytes()
            if (cls.root / name / "approval.message").read_bytes() != p.approval(
                cls.proposals[name], raw
            ):
                raise ValueError("proposal mismatch")

    def setUp(self):
        self.base = Path(tempfile.mkdtemp(dir=self.root))
        for role in ("anchor", "ledger"):
            (self.base / role).mkdir()
        self.witness = Floor(self.pub, self.addCleanup)
        self.domain = self.witness.domain

    def sign(self, path, cfg):
        path.write_bytes(line(cfg))
        message = path.parent / "approval.message"
        message.write_bytes(p.approval(cfg, path.read_bytes()))
        openssl(
            "pkeyutl",
            "-sign",
            "-inkey",
            self.key,
            "-rawin",
            "-in",
            message,
            "-out",
            path.parent / "release/approval.sig",
        )

    def deploy(self, route="forge", name="D1", provision=True, **opts):
        d = Path(tempfile.mkdtemp(dir=self.base))
        release = d / "release"
        shutil.copytree(self.root / name / "release", release)
        (d / "staging").mkdir()
        cfg = dict(
            self.proposals[name],
            domain=self.domain,
            floor=str(self.witness.path),
            floor_key=self.witness.key,
            route=route,
            release=str(release),
            staging=str(d / "staging"),
            anchor=str(self.base / "anchor/state"),
            ledger=str(self.base / "ledger/state"),
            **opts,
        )
        path = d / "config.json"
        self.sign(path, cfg)
        if provision:
            self.assertEqual(run(CLI, PROVISION, path).returncode, 0)
        return path, cfg

    def denied(self, path, *args, reason=None, env=None):
        result = run(CLI, REQUIRE, path, *args, env=env)
        self.assertEqual(result.returncode, 1, result.stdout[:96])
        obj = json.loads(result.stdout)
        self.assertEqual(set(obj), {"status", "reason"})
        self.assertEqual(obj["status"], "error")
        if reason:
            self.assertEqual(obj["reason"], reason)
        self.assertFalse(result.stderr)

    def record(self, cfg, generation, quarantined=False):
        for index, key in enumerate(("anchor", "ledger"), 1):
            data = Path(cfg[key]).read_bytes()
            self.assertEqual(len(data), 114)
            self.assertEqual(
                data[:41], b"SIGIL-G\x01" + bytes([index]) + bytes.fromhex(self.domain)
            )
            self.assertEqual(int.from_bytes(data[41:49], "big"), generation)
            if generation:
                self.assertEqual(data[49:81], hashlib.sha256(line(cfg)).digest())
            self.assertEqual(data[81], int(quarantined))
            self.assertEqual(data[82:], hashlib.sha256(data[:82]).digest())

    def start(self, path, *args):
        proc = subprocess.Popen(
            [CLI, REQUIRE, path, *args],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )

        def close():
            if proc.poll() is None:
                proc.terminate()
            proc.communicate(timeout=10)

        self.addCleanup(close)
        return proc

    def invoke(self, proc, raw, fuel):
        proc.stdin.write(line(dict(input_hex=raw.hex(), fuel=fuel)))
        return json.loads(receive(proc))

    def expect(self, reply, output, fuel):
        self.assertEqual(reply["status"], "ok")
        self.assertEqual(
            reply["data"],
            dict(output_bytes=len(output), output_hex=output.hex(), fuel_consumed=fuel),
        )

    def test_both_floors_restored(self):
        path, cfg = self.deploy()
        records = [Path(cfg[role]) for role in ("anchor", "ledger")]
        clean = [f.read_bytes() for f in records]
        self.expect(json.loads(run(CLI, REQUIRE, path, *FORGE).stdout), b"AB", 3)
        active = [f.read_bytes() for f in records]
        for f, data in zip(records, clean, strict=True):
            f.write_bytes(data)
        # Even both original, checksummed records cannot re-admit an old signature.
        self.denied(path, *FORGE, reason="assumptions_unmet")
        self.record(cfg, 0)
        for f, data in zip(records, active, strict=True):
            f.write_bytes(data)
        fresh, new = self.deploy(provision=False, minimum=1, generation=8)
        self.expect(json.loads(run(CLI, REQUIRE, fresh, *FORGE).stdout), b"AB", 3)
        self.record(new, 8)
        for f in records:
            f.unlink()
        self.assertNotEqual(run(CLI, PROVISION, path).returncode, 0)
        self.assertFalse(any(f.exists() for f in records))

    def test_lost_witness(self):
        path, cfg = self.deploy("library")
        proc = self.start(path, "library", GUEST / "D1.source")
        self.expect(self.invoke(proc, b"AB", 1), b"AB", 1)
        self.witness.stop()
        self.assertEqual(self.invoke(proc, b"AB", 1)["status"], "error")
        self.assertEqual(self.invoke(proc, b"AB", 1)["status"], "error")
        proc.stdin.close()
        self.assertEqual(proc.wait(timeout=10), 0)
        fresh, _ = self.deploy(provision=False, minimum=1, generation=2)
        self.denied(fresh, *FORGE, reason="assumptions_unmet")
        self.record(cfg, 1)
        self.witness.path.unlink()
        new = subprocess.Popen(
            [BIN / "sigil-protected-floor", self.witness.path, self.pub],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            key, domain = receive(new).decode("ascii").split()
            self.assertNotEqual(key, self.witness.key)
            self.assertNotEqual(domain, self.domain)
            self.denied(fresh, *FORGE, reason="assumptions_unmet")
        finally:
            new.terminate()
            new.communicate(timeout=5)

    def test_stale_receipt(self):
        path, cfg = self.deploy()
        endpoint = self.witness.path
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as client:
            client.bind(str(endpoint.parent / "probe"))
            client.settimeout(2)
            prior = b"\0" + bytes.fromhex(self.domain) + os.urandom(32) + bytes(146)
            client.sendto(prior, str(endpoint))
            receipt = client.recv(65)
            self.assertEqual(len(receipt), 64)
        self.witness.stop()
        endpoint.unlink()
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as peer:
            peer.bind(str(endpoint))
            peer.settimeout(3)
            proc = self.start(path, *FORGE)
            request, origin = peer.recvfrom(512)
            self.assertNotEqual(request[33:65], prior[33:65])
            peer.sendto(receipt, origin)
            self.assertEqual(json.loads(receive(proc))["reason"], "assumptions_unmet")
            self.assertEqual(proc.wait(timeout=3), 1)
        self.record(cfg, 0)

    def test_witness_retains_quarantine(self):
        path, cfg = self.deploy("library")
        proc = self.start(path, "library", GUEST / "D1.source")
        self.expect(self.invoke(proc, b"AB", 1), b"AB", 1)
        records = [Path(cfg[role]) for role in ("anchor", "ledger")]
        active = [f.read_bytes() for f in records]
        (path.parent / "release/approval.sig").write_bytes(bytes(64))
        self.assertEqual(self.invoke(proc, b"A", 1)["status"], "error")
        proc.stdin.close()
        self.assertEqual(proc.wait(timeout=10), 0)
        self.record(cfg, 1, True)
        quarantined = [f.read_bytes() for f in records]
        fresh, new = self.deploy(provision=False, minimum=1, generation=2)
        for f, data in zip(records, active, strict=True):
            f.write_bytes(data)
        self.denied(fresh, *FORGE, reason="assumptions_unmet")
        for f, data in zip(records, quarantined, strict=True):
            f.write_bytes(data)
        self.expect(json.loads(run(CLI, REQUIRE, fresh, *FORGE).stdout), b"AB", 3)
        self.record(new, 2)

    def test_signed_forge_restart_and_reviewed_rollback(self):
        path, cfg = self.deploy()
        self.denied(path, "mcp", reason="unsupported")
        self.denied(path, *FORGE, "--net", reason="unsupported")
        self.assertNotEqual(run(CLI, PROVISION, path).returncode, 0)
        self.record(cfg, 0)
        self.expect(json.loads(run(CLI, REQUIRE, path, *FORGE).stdout), b"AB", 3)
        self.record(cfg, 1)
        self.denied(path, *FORGE)
        # A different reviewed program, then a newly approved return to D1.
        second, other = self.deploy(
            name="comma", provision=False, minimum=1, generation=2
        )
        self.expect(
            json.loads(
                run(
                    CLI,
                    REQUIRE,
                    second,
                    "forge",
                    "--fuel",
                    "3",
                    "--input",
                    "xy,z",
                    "--json",
                ).stdout
            ),
            b"xy",
            3,
        )
        self.record(other, 2)
        self.denied(path, *FORGE)
        third, new = self.deploy(provision=False, minimum=2, generation=3)
        self.expect(json.loads(run(CLI, REQUIRE, third, *FORGE).stdout), b"AB", 3)
        self.record(new, 3)
        self.denied(second, *FORGE)

    def test_ordinary_forge_agrees(self):
        # Match the exact emitted subject and empty-grant host on the same
        # machine. Require the ordinary certificate gate and exact fuel cliff.
        cli = BIN.parent / "sigil"
        for i, (name, raw, expected, cost) in enumerate(
            [
                ("D1", b"\0\0AB", b"AB", 3),
                ("D2", bytes([5, 1, 2, 5]), bytes([1, 2]), 3),
                ("comma", b"xy,z", b"xy", 3),
            ]
        ):
            path, cfg = self.deploy(
                "library", name, minimum=i, generation=i + 1, provision=i == 0
            )
            src = Path(cfg["release"]) / "subject.sigil"
            cert = path.parent / "certificate.json"
            opts = [src, "--host-profile", "ephemeral", "--cert", cert, "--json"]
            checked = run(cli, "check", *opts)
            self.assertEqual(checked.returncode, 0)
            info = json.loads(checked.stdout)["data"]["certificate"]
            self.assertIs(info["capability"]["solver_verified"], True)
            self.assertEqual(info["formal"]["model_version"], 9)
            self.assertEqual(info["wasm_inner_fingerprint"]["hash"], cfg["wasm"])
            self.assertEqual(info["effects_required"], [])
            proc = self.start(path, "library", src)
            forge = [cli, "forge", *opts, "--input-hex", raw.hex(), "--fuel"]
            denied = run(*forge, str(cost - 1))
            self.assertEqual(denied.returncode, 1)
            self.assertEqual(
                json.loads(denied.stdout)["diagnostics"][0]["code"], "R801"
            )
            self.assertEqual(self.invoke(proc, raw, cost - 1)["status"], "error")
            accepted = run(*forge, str(cost))
            self.assertEqual(accepted.returncode, 0)
            data = json.loads(accepted.stdout)["data"]
            self.assertEqual(data["entry_caps"], [])
            self.assertEqual(
                (data["output_hex"], data["fuel_consumed"]), (expected.hex(), cost)
            )
            self.expect(self.invoke(proc, raw, cost), expected, cost)
            proc.stdin.close()
            self.assertEqual(proc.wait(timeout=10), 0)

    def test_feature_disabled_and_missing(self):
        path, cfg = self.deploy()
        disabled = BIN.parent / "protected-disabled/sigil-protected"
        for mode in (PROVISION, REQUIRE):
            result = run(disabled, mode, path, *FORGE)
            self.assertEqual(result.returncode, 1)
            self.assertFalse(result.stdout)
            self.assertIn(b"unsupported", result.stderr)
        self.denied(path.parent / "missing", *FORGE)
        self.assertEqual(
            run(CLI, "--require-functional-pilot", path, *FORGE).returncode, 1
        )
        self.record(cfg, 0)

    def test_real_library_handle(self):
        client = BIN / "test-client"
        path, cfg = self.deploy("library", launcher_sha256=p.fingerprint(client))
        self.denied(path, "library", GUEST / "D1.source", reason="unproved")
        result = run(client, path)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.record(cfg, 1)

    def test_library_keyed_domain_and_stale_release(self):
        path, cfg = self.deploy("library", "D2", limit=4, high=9, budget=4)
        proc = self.start(path, "library", GUEST / "D2.source")
        for data, fuel in (
            (b"", 1),
            (b"\x05\x01\x02\x05", 2),
            (b"\x05", 5),
            (bytes([5, 1, 2, 10]), 4),
            (bytes([10, 1]), 2),
            (bytes(5), 4),
            (b"\x01", 0),
        ):
            self.assertEqual(self.invoke(proc, data, fuel)["status"], "error")
        self.expect(self.invoke(proc, bytes([5, 1, 2, 5]), 3), bytes([1, 2]), 3)
        self.expect(self.invoke(proc, b"\x04", 1), b"", 1)
        self.record(cfg, 1)
        proof = Path(cfg["release"]) / "proof.json"
        saved = proof.read_bytes()
        proof.write_bytes(saved + b"\n")
        self.assertEqual(self.invoke(proc, b"\x04", 1)["status"], "error")
        proof.write_bytes(saved)
        self.assertEqual(self.invoke(proc, b"\x04", 1)["status"], "error")
        self.record(cfg, 1, True)

    def test_mcp(self):
        path, cfg = self.deploy("mcp", high=127, budget=3)
        self.denied(
            path,
            "mcp",
            env=dict(os.environ, SIGIL_MCP_GRANT_CEILING="{}"),
            reason="unsupported",
        )
        proc = self.start(path, "mcp")
        src = (GUEST / "D1.source").read_text()

        def rpc(**changes):
            args = dict(source=src, input="\0\0ab", fuel=3)
            args.update(changes)
            proc.stdin.write(
                line(
                    dict(
                        jsonrpc="2.0",
                        id=1,
                        method="tools/call",
                        params=dict(name="sigil_forge", arguments=args),
                    )
                )
            )
            return json.loads(receive(proc))

        for override in (
            dict(source=src + " "),
            dict(input="é"),
            dict(fuel=2),
            dict(fuel=4),
            dict(grants=[]),
            dict(route="forge"),
            dict(entry="other"),
        ):
            self.assertIn("error", rpc(**override))
        text = rpc()["result"]["content"][0]["text"]
        self.assertEqual(
            json.loads(text)["data"],
            dict(output_bytes=2, output_text="ab", fuel_consumed=3),
        )
        self.record(cfg, 1)

    def test_serve(self):
        path, cfg = self.deploy("serve", "D2", high=8, budget=4)
        self.denied(path, *SERVE[:-1], "3", reason="unsupported")
        proc = self.start(path, *SERVE)
        header = receive(proc).decode().strip()
        self.assertTrue(header.startswith("LISTEN 127.0.0.1:"), header)
        address = ("127.0.0.1", int(header.split(":")[1]))

        def request(data, endpoint="/contract", extra=""):
            with socket.create_connection(address, timeout=15) as sock:
                sock.sendall(
                    f"POST {endpoint} HTTP/1.1\r\nHost: localhost\r\n{extra}Content-Length: {len(data)}\r\n\r\n".encode()
                    + data
                )
                with sock.makefile("rb") as f:
                    return f.read(16384).split(b"\r\n\r\n")

        good = bytes([5, 1, 2, 5])
        for bad in (
            (b"",),
            (good, "/forge"),
            (good, "/contract", "X-Fuel: 1\r\n"),
            (bytes([5, 1, 2, 9]),),
            (bytes(5),),
        ):
            header, body = request(*bad)
            self.assertIn(b"400 Bad Request", header)
            self.assertEqual(body, b"rejected\n")
        header, body = request(good)
        self.assertIn(b"200 OK", header)
        self.assertIn(b"X-Sigil-Fuel-Consumed: 3", header)
        self.assertEqual(body, bytes([1, 2]))
        self.record(cfg, 1)

    def test_all_routes_require_the_same_evidence(self):
        for index, (route, argv) in enumerate(
            [
                ("forge", FORGE),
                ("library", ["library", GUEST / "D1.source"]),
                ("mcp", ["mcp"]),
                ("serve", SERVE),
            ]
        ):
            path, cfg = self.deploy(route, provision=index == 0, budget=4)
            for field, value, reason in [
                ("label", "Secret", "unsupported"),
                ("route", "other", "unsupported"),
                ("source", "42" * 32, "unproved"),
                ("report", "55" * 32, "unproved"),
                ("budget", 0, "rejected"),
                ("worker_sha256", "13" * 32, "unproved"),
            ]:
                with self.subTest(route=route, field=field):
                    self.sign(path, dict(cfg, **{field: value}))
                    self.denied(path, *argv, reason=reason)
            self.sign(path, cfg)
            (path.parent / "release/approval.sig").write_bytes(bytes(64))
            self.denied(path, *argv, reason="rejected")
            self.record(cfg, 0)

    def test_forge_content_and_live_budget(self):
        for i, (fuel, data) in enumerate([("3", "00ff"), ("2", "00004142")]):
            path, cfg = self.deploy(
                high=127, minimum=i, generation=i + 1, provision=i == 0
            )
            self.denied(
                path,
                "forge",
                "--fuel",
                fuel,
                "--input-hex",
                data,
                "--json",
                reason="rejected",
            )
            self.record(cfg, i + 1)

    def test_mcp_representation(self):
        path, cfg = self.deploy("mcp", "D2")
        proc = self.start(path, "mcp")

        # The first byte is a key. The one-byte payload is a continuation
        # byte, so the expected output cannot be returned as MCP text.
        def rpc(value):
            args = dict(source=(GUEST / "D2.source").read_text(), input=value, fuel=2)
            proc.stdin.write(
                line(
                    dict(
                        jsonrpc="2.0",
                        id=1,
                        method="tools/call",
                        params=dict(name="sigil_forge", arguments=args),
                    )
                )
            )
            return json.loads(receive(proc))

        self.assertIn("error", rpc("é"))
        self.assertIn("result", rpc("BA"))
        self.record(cfg, 1)

    def test_policy_identity_and_approval(self):
        path, cfg = self.deploy()
        raw = path.read_bytes()
        path.write_bytes(line(dict(cfg, limit=1)))
        self.denied(path, *FORGE, reason="rejected")
        path.write_bytes(raw)
        invalid = "12" * 32
        for key, value in [
            ("profile", "pilot"),
            ("label", "Secret"),
            ("entry", "tool__other"),
            ("target", "unknown"),
            ("host", invalid),
            ("domain", invalid),
            ("key", invalid),
            ("floor_key", invalid),
            ("floor", str(self.base / "missing" / "floor")),
            ("route", "mcp"),
            ("generation", 0),
            ("minimum", 1),
            ("limit", 4097),
            ("budget", 4098),
            ("low", 256),
            ("worker_sha256", invalid),
            ("cli_sha256", invalid),
            ("observer_sha256", invalid),
            ("lean_sha256", invalid),
            ("solver_sha256", invalid),
            ("model_sha256", invalid),
            ("python_sha256", invalid),
            ("source", invalid),
            ("review", invalid),
            ("spec", invalid),
            ("program", invalid),
            ("report", invalid),
            ("theorem", invalid),
            ("wasm", invalid),
            ("csir", invalid),
            ("checker", invalid),
            ("certificate", invalid),
            ("grant", []),
        ]:
            with self.subTest(key=key):
                self.sign(path, dict(cfg, **{key: value}))
                self.denied(path, *FORGE)
                self.record(cfg, 0)

    def test_signed_bad_proof_is_still_unproved(self):
        path, cfg = self.deploy()
        proof = Path(cfg["release"]) / "proof.json"
        data = json.loads(proof.read_bytes())
        data["payload"]["axioms"] = [[], []]
        data["sha256"] = p.c.sha(p.c.canonical(data["payload"]))
        proof.write_bytes(line(data))
        self.sign(path, dict(cfg, report=p.fingerprint(proof)))
        self.denied(path, *FORGE, reason="unproved")
        self.record(cfg, 0)

    def test_live_floor_and_limit(self):
        path, cfg = self.deploy("library")
        proc = self.start(path, "library", GUEST / "D1.source")
        self.expect(self.invoke(proc, b"", 1), b"", 1)
        self.expect(self.invoke(proc, bytes(4096), 4097), b"", 4097)
        self.expect(self.invoke(proc, b"A" * 4096, 1), b"A" * 4096, 1)
        self.assertEqual(self.invoke(proc, bytes(4097), 4097)["status"], "error")
        self.record(cfg, 1)
        ledger = Path(cfg["ledger"])
        record = ledger.read_bytes()
        ledger.write_bytes(record[:-1])
        self.assertEqual(self.invoke(proc, b"A", 1)["status"], "error")
        self.assertEqual(len(ledger.read_bytes()), 113)
        ledger.write_bytes(record)
        self.assertEqual(self.invoke(proc, b"A", 1)["status"], "error")

    def test_worker_failure_and_result_quarantine(self):
        worker = BIN / "test-worker"
        for i in range(1, 5):
            with self.subTest(fault=i):
                path, cfg = self.deploy(
                    "library",
                    generation=i,
                    minimum=i - 1,
                    provision=i == 1,
                    worker=str(worker),
                    worker_sha256=p.fingerprint(worker),
                )
                src = GUEST / "D1.source"
                proc = self.start(path, "library", src)
                # Invalid calls must not reach this faulty worker or quarantine.
                self.assertEqual(self.invoke(proc, b"\0", 1)["status"], "error")
                self.record(cfg, i)
                for arg in (i, 1):
                    reply = self.invoke(proc, bytes([arg]), 1)
                    self.assertEqual(set(reply), {"status", "reason"})
                    self.assertEqual(reply["status"], "error")
                self.record(cfg, i, True)
                proc.stdin.close()
                proc.wait(timeout=10)
                self.denied(path, "library", src)
        fresh, cfg = self.deploy(generation=5, minimum=4, provision=False)
        self.expect(json.loads(run(CLI, REQUIRE, fresh, *FORGE).stdout), b"AB", 3)
        self.record(cfg, 5)


if __name__ == "__main__":
    unittest.main()
