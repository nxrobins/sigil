"""Exercise the research routes with disposable keys and loopback fixtures."""

import argparse
import json
import os
import select
import socket
import subprocess
import tempfile
from pathlib import Path

import admission
import approval
import supervisor
from approval import digest
from baseline import require
from check_approval import openssl

BIN = (Path(os.environ.get("CARGO_TARGET_DIR", "target")) / "release").resolve()
FLAG = "--require-functional-pilot"
PREFIXES = ("sigil",)
LINE = approval.SOURCES["line"].read_text()
OMIT = Path("docs/formal/functional/fixtures/omit_lf.sigil").read_bytes()
FORGE = ["forge", "--fuel", "4", "--input-hex", "ff0a00", "--json"]
SERVE = ["--bind", "127.0.0.1:0", "--fuel", "100"]
# Ordinary overrides must have no authority on any required path.
ENV = {**os.environ, "SIGIL_ALLOW_UNVERIFIED_CERT": "1"}


def run(cmd, ok=True, data=b"", cwd=None):
    r = subprocess.run(
        cmd, input=data, capture_output=True, env=ENV, cwd=cwd, timeout=25
    )
    require(
        r.returncode == (0 if ok else 1),
        (cmd, r.returncode, r.stdout[:200], r.stderr[:200]),
    )
    if not ok:
        require(
            not r.stdout or json.loads(r.stdout)["status"] == "error",
            "unexpected output on refusal",
        )
    return r


def disabled(folder):
    for prefix in PREFIXES:
        for suffix, tail in (("", FORGE), ("-mcp", []), ("-serve", SERVE)):
            r = run([folder / (prefix + suffix), FLAG, "/missing", *tail], False)
            require(b"unsupported functional pilot" in r.stderr, "missing refusal")
    print("Three disabled binaries explicitly refused the required prefix")


def certified(work, source):
    (work / "pilot.sigil").write_bytes(source)
    run(
        [
            BIN / "sigil",
            "check",
            "pilot.sigil",
            "--host-profile",
            "ephemeral",
            "--cert",
            "bad.v9",
            "--json",
        ],
        cwd=work,
    )
    cert = json.loads((work / "bad.v9").read_bytes())
    require(
        cert["source_name"] == "pilot.sigil"
        and cert["formal"]["model_version"] == 9
        and cert["capability"]["solver_verified"],
        "negative subject",
    )
    cert["capability"].update(
        z3_rlimit_consumed=None, z3_cache_hits=0, z3_cache_misses=0
    )
    return json.dumps(cert, separators=(",", ":")).encode()


class Fixtures:
    def __init__(self, root, work):
        self.root = root
        self.pin = digest(supervisor.bounded(root / "report.json", 256 << 10))
        self.report = approval.reviewed(root, self.pin)
        self.work = work
        self.private = openssl("genpkey", "-algorithm", "Ed25519")
        self.key = openssl("pkey", "-pubout", "-outform", "DER", data=self.private)[
            -32:
        ]
        self.omit = certified(work, OMIT)
        self.unbound = LINE.encode() + b"\n"
        self.extra = certified(work, self.unbound)
        require(
            digest((root / "omit.wasm").read_bytes()).hex()
            == json.loads(self.omit)["wasm_inner_fingerprint"]["hash"],
            "wrong edit",
        )
        self.count = 0

    def fixture(self, route, problem="", name="line", previous=None, generation=7):
        self.count += 1
        d = self.work / str(self.count)
        d.mkdir(0o700)
        for sub in ("anchor", "ledger", "stage"):
            (d / sub).mkdir(0o700)
        domain = os.urandom(32)
        if previous:
            old = json.loads(previous.read_bytes())
            domain = bytes.fromhex(old["domain"])
        m, fcp = approval.prepare(
            self.root, self.pin, self.key, domain, name, generation, 64, 100
        )
        release = d / "release"
        approval.stage(self.root, release, name, m, fcp)
        cert = release / "subject.v9"
        if problem == "security":
            value = json.loads(cert.read_bytes())
            value["formal"]["csir_fingerprint"] = "0" * 64
            cert.write_bytes(json.dumps(value, separators=(",", ":")).encode())
        elif problem == "functional":
            cert.write_bytes(self.omit)
            (release / "pilot.sigil").write_bytes(OMIT)
            record = (self.root / "omit.bundle").read_bytes()
            (release / "subject.bundle").write_bytes(record)
            fcp = fcp[:29] + digest(record) + fcp[61:]
            (release / "subject.fcp").write_bytes(fcp)
        elif problem == "unbound":
            # A harmless source edit preserves the original Wasm and CSIR.
            # It still needs its own concrete theorem before use here.
            cert.write_bytes(self.extra)
            (release / "pilot.sigil").write_bytes(self.unbound)
            record = (release / "subject.bundle").read_bytes()
            original = len(LINE.encode()).to_bytes(4, "little") + LINE.encode()
            require(record.count(original) == 1, "source record")
            record = record.replace(
                original, len(self.unbound).to_bytes(4, "little") + self.unbound
            )
            (release / "subject.bundle").write_bytes(record)
            fcp = fcp[:29] + digest(record) + fcp[61:]
            (release / "subject.fcp").write_bytes(fcp)
        elif problem:
            raise ValueError(problem)
        if problem:
            # The negative fixtures receive valid signatures too.
            m = (
                m[:208]
                + digest((release / "pilot.sigil").read_bytes())
                + digest(cert.read_bytes())
                + fcp
            )
            (release / "approval.msg").write_bytes(m)
        sig = openssl(
            "pkeyutl",
            "-sign",
            "-inkey",
            "/dev/stdin",
            "-rawin",
            "-in",
            str(release / "approval.msg"),
            data=self.private,
        )
        require(len(sig) == 64 and len(m) == 461, "fixture signature")
        (release / "approval.sig").write_bytes(sig)
        if problem == "unbound":
            # The lower-level signed interface still verifies and runs
            # the edited program using its own fresh observation.
            result = run(
                [BIN / "examples/functional_approval", "unbound"],
                data=self.key + domain + self.pin + m[112:144] + fcp + sig,
            )
            require(result.stdout == b"approved test fixture unbound\n", "control")
        fields = dict(
            profile="signed-public-wasm-v1",
            label="Public",
            host="ephemeral",
            target=self.report["isolated_target"],
            route=route,
            contract="echo" if name == "echo" else "first-line",
            generation=str(generation),
            limit="64",
            budget="100",
            minimum="0",
            domain=domain.hex(),
            key=self.key.hex(),
            report_sha256=self.pin.hex(),
            worker_sha256=m[112:144].hex(),
            companion_sha256=digest(fcp).hex(),
            ledger=str(d / "ledger" / "state"),
            anchor=str(d / "anchor" / "state"),
            worker=str(BIN / "sigil-functional-worker"),
            staging=str(d / "stage"),
            release=str(release),
        )
        if previous:
            fields.update(
                ledger=old["ledger"], anchor=old["anchor"], minimum=old["generation"]
            )
        config = d / "operator.json"
        config.write_bytes(supervisor.encode(fields))
        config.chmod(0o600)
        if not previous:
            run([BIN / "sigil", "--provision-functional-pilot", config])
        return config


def check_ledger(config, expected):
    fields = json.loads(config.read_bytes())
    for i, role in enumerate(("anchor", "ledger"), 3):
        raw = Path(fields[role]).read_bytes()
        require(
            len(raw) == 81
            and raw[8] == i
            and int.from_bytes(raw[41:49], "big") == expected,
            "wrong reservation",
        )


def call(prefix, args):
    return {
        "jsonrpc": "2.0",
        "id": 1,
        "method": "tools/call",
        "params": {"name": prefix + "_forge", "arguments": args},
    }


def mcp(cmd, prefix):
    args = {"source": LINE, "input": "a\nb", "fuel": 4}
    good = call(prefix, args)
    rows = [{"id": 1, "method": "tools/list"}, good]
    bad = [
        args | {k: v}
        for k, v in [
            ("source", LINE + " "),
            ("grants", {}),
            ("host_profile", "ephemeral"),
            ("fuel", 3),
            ("fuel", 101),
            ("input", "x" * 65),
            ("key", "wrong"),
        ]
    ]
    rows.extend(call(prefix, b) for b in bad)
    rows.extend(
        [
            call("unrecognized", args),
            call(prefix, list(args.values())),
            good | {"params": [prefix + "_forge", args]},
            good | {"params": [prefix + "_forge", list(args.values())]},
        ]
    )
    encoded = [supervisor.encode(row) for row in rows]
    encoded.extend(
        [
            encoded[1].replace(b'"fuel":4', b'"fuel":1,"fuel":4'),
            b"x" * (1 << 20),
            supervisor.encode(call(prefix, args | {"input": "", "fuel": 1})),
            b'{"method":"shutdown","id":2}',
            encoded[1],
        ]
    )
    replies = [
        json.loads(row)
        for row in run(cmd, data=b"\n".join(encoded) + b"\n").stdout.splitlines()
    ]
    require(len(replies) == len(encoded) - 1, "unexpected frame count")
    require(
        [t["name"] for t in replies[0]["result"]["tools"]] == [prefix + "_forge"],
        "MCP namespace",
    )
    for i, out, cost in [(1, "a\n", 2), (-2, "", 1)]:
        data = json.loads(replies[i]["result"]["content"][0]["text"])["data"]
        require(
            data == dict(output_text=out, output_bytes=len(out), fuel_consumed=cost),
            "MCP output",
        )
    require(
        all("error" in r and "result" not in r for r in replies[2:-2]),
        "MCP accepted bad frame",
    )
    require(replies[-1]["id"] == 2 and replies[-1]["result"] is None, "MCP shutdown")


def http(cmd):
    p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, env=ENV)
    try:
        require(select.select([p.stdout], [], [], 20)[0], "HTTP startup")
        line = p.stdout.readline().decode()
        require(line.startswith("[serve] http listening on 127.0.0.1:"), line)
        port = int(line.split(":")[-1])

        def request(raw, status, expected=None):
            with socket.create_connection(("127.0.0.1", port), timeout=15) as s:
                s.sendall(raw)
                reply = s.makefile("rb").read(10000)
            head, sep, body = reply.partition(b"\r\n\r\n")
            require(sep and head.startswith(f"HTTP/1.1 {status} ".encode()), reply)
            if expected is not None:
                require(body == expected, body)

        header = b"POST /pilot HTTP/1.1\r\nHost: localhost\r\nContent-Length: "
        request(header + b"3\r\n\r\n\xff\nb", 200, b"\xff\n")
        for raw in [
            header + b"0\r\nContent-Length: 0",
            header + b"0\r\nTransfer-Encoding: chunked",
            header.replace(b"POST", b"GET") + b"0",
            header.replace(b"/pilot", b"/pilot?x") + b"0",
            header + b"4097",
            header + b"0\r\nAuthorization: ignored",
            header + b"0\r\nContent-Length : 0",
        ]:
            request(raw + b"\r\n\r\n", 400)
        request(header + b"65\r\n\r\n" + b"a" * 65, 500, b"rejected\n")
        request(header + b"0\r\n\r\n", 200, b"")
    finally:
        p.terminate()
        p.wait(timeout=15)
        p.stdout.close()


def integration(f):
    for prefix in PREFIXES:
        for suffix, route, tail in (
            ("", "forge", FORGE),
            ("-mcp", "mcp", []),
            ("-serve", "serve", SERVE),
        ):
            binary = BIN / (prefix + suffix)
            for problem in ("security", "functional", ""):
                config = f.fixture(route, problem=problem)
                cmd = [binary, FLAG, config, *tail]
                if problem:
                    run(cmd, False)
                elif route == "forge":
                    data = json.loads(run(cmd).stdout)["data"]
                    require(
                        data
                        == dict(output_hex="ff0a", output_bytes=2, fuel_consumed=2),
                        "forge output",
                    )
                elif route == "mcp":
                    mcp(cmd, prefix)
                else:
                    http(cmd)
                check_ledger(config, 7)
                run(cmd, False)
            print(
                binary.name,
                "passed signed execution, both independent refusals and stale generation",
                flush=True,
            )
    for problem in ("security", "functional", ""):
        config = f.fixture("library", problem=problem)
        cmd = [BIN / "examples/functional_approval", "--library", config]
        r = run(cmd, not problem)
        if not problem:
            require(r.stdout == b"required library fixture\n", "library response")
        check_ledger(config, 7)
        run(cmd, False)
    print(
        "Required library passed signed execution, both refusals and stale generation",
        flush=True,
    )
    configs = [f.fixture("serve")]
    for generation in [8, 9]:
        configs.append(f.fixture("serve", previous=configs[-1], generation=generation))
    r = run([BIN / "examples/functional_shutdown", *configs])
    require(r.stdout == b"retired both pending HTTP requests\n", "shutdown")
    check_ledger(configs[0], 9)
    print(
        "Explicit shutdown and drop both closed pending connections to the old tool",
        flush=True,
    )


def compare_calls(f):
    expected = admission.check(supervisor.bounded(f.root / "subjects.log").decode())
    actual = []
    for name in admission.IMAGES:
        for route in admission.ROUTES:
            cfg = f.fixture(route, name=name)
            command = [BIN / "examples/functional_approval", "--admission", cfg, name]
            result = run(command)
            require(not result.stderr, "unexpected admission diagnostic")
            rows = result.stdout.decode().splitlines()
            require(
                rows == admission.calls(name, route),
                f"admission mismatch for {name} via {route}",
            )
            actual.extend(rows)
            # Only the disposable private ledger inside the example was used.
            check_ledger(cfg, 0)
    require(actual == expected, "Lean and required calls differ")
    successes = sum(" ok " in row for row in expected)
    print(
        f"All {len(actual)} required calls matched Lean, {successes} successes",
        flush=True,
    )


def controls(f):
    other = f.fixture("forge", problem="unbound")
    r = run([BIN / "sigil", FLAG, other, *FORGE], False)
    require(json.loads(r.stdout)["reason"] == "unproved", "unbound edit")
    check_ledger(other, 7)
    print(
        "Required mode refused a freshly certified and signed unbound edit", flush=True
    )
    config = f.fixture("forge")
    start = [BIN / "sigil", FLAG, config]
    for tail in [
        ["run"],
        ["run", "--serve"],
        ["forge", "--template", "1"],
        ["forge", "--patch", "x=y"],
        ["check", "--package", "."],
        ["translate"],
        [*FORGE, "--cert", "missing"],
        [*FORGE, "--fs", "/"],
        [*FORGE, FLAG, "other"],
    ]:
        run([*start, *tail], False)
    for prefix in PREFIXES:
        run([BIN / (prefix + "-mcp"), FLAG, config], False)
        run([BIN / (prefix + "-mcp"), "ignored", FLAG, config], False)
        run([BIN / (prefix + "-serve"), FLAG, config, *SERVE], False)
    raw = config.read_bytes()
    fields = json.loads(raw)
    for change in (
        {"label": "SecretCT"},
        {"profile": "native"},
        {"host": "legacy"},
        {"target": "wrong"},
        {"key": "0" * 64},
        {"generation": "0"},
        {"budget": "64"},
        {"limit": "4097"},
        {"route": "serve"},
        {"minimum": "7"},
        {"unknown": "extra"},
    ):
        config.write_bytes(supervisor.encode(fields | change))
        run([*start, *FORGE], False)
    for bad in (raw + b"\n", b'{"label":"Public",' + raw[1:], b"x" * 16385):
        config.write_bytes(bad)
        run([*start, *FORGE], False)
    config.write_bytes(raw)
    config.chmod(0o644)
    run([*start, *FORGE], False)
    config.chmod(0o600)
    check_ledger(config, 0)
    run([*start, *FORGE])
    check_ledger(config, 7)
    for entry in [
        "approval.sig",
        "subject.v9",
        "subject.fcp",
        "subject.bundle",
        "pilot.sigil",
    ]:
        config = f.fixture("forge")
        path = config.parent / "release" / entry
        backup = path.with_suffix(".old")
        path.rename(backup)
        path.symlink_to(backup)
        cmd = [BIN / "sigil", FLAG, config, *FORGE]
        run(cmd, False)
        check_ledger(config, 7)
        backup.replace(path)
        run(cmd, False)
    for name in ("echo", "advance"):
        config = f.fixture("forge", name=name)
        data = json.loads(run([BIN / "sigil", FLAG, config, *FORGE]).stdout)["data"]
        require(data["output_hex"] == ("ff0a00" if name == "echo" else "ff0a"), name)
    print(
        "Required startup, policy, role, symlink, alternate layout and echo controls passed",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--disabled", action="store_true")
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    if args.disabled:
        disabled(args.path)
    else:
        with tempfile.TemporaryDirectory() as d:
            fixtures = Fixtures(args.path, Path(d).resolve())
            integration(fixtures)
            controls(fixtures)
            compare_calls(fixtures)
