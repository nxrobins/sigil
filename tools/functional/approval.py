"""Reconstruct an unsigned operator message from one trusted pilot replay."""

import argparse
import hashlib
import json
import re
import struct
from pathlib import Path

import companion
import endpoint as model
import supervisor
from baseline import require

NAME = b"pilot.sigil"
SOURCES = {
    "echo": Path("tools/task001_echo.sigil"),
    "line": Path("docs/formal/functional/fixtures/first_line.sigil"),
    "advance": Path("docs/formal/functional/pilot/advance_first.sigil"),
}


def digest(data):
    return hashlib.sha256(data).digest()


def field(value):
    require(
        re.fullmatch("[0-9a-f]{64}", value) and value != "0" * 64,
        "expected nonzero 32-byte hex",
    )
    return bytes.fromhex(value)


def reviewed(root, pin):
    """Recheck a private supervisor directory selected through a trusted channel."""
    raw = supervisor.bounded(root / "report.json", 256 << 10)
    require(digest(raw) == pin, "unapproved report")
    report = json.loads(raw)
    inputs = model.proof_inputs()
    model.profile()
    result = {
        k: report[k]
        for k in (
            "artifacts",
            "companions",
            "compiler",
            "input_digest",
            "evidence",
            "peak_child_rss_bytes",
        )
    }
    # Match supervisor.receive, including nested object order, before
    # repeating the exact publication step below.
    result = json.loads(supervisor.encode(result))
    model.confirm(root, inputs, result)
    seconds = report["wall_seconds"]
    require(
        type(seconds) is float and 0 < seconds < supervisor.WALL_SECONDS,
        "replay deadline",
    )
    rebuilt = model.report_data(root, inputs, result, seconds)
    require(
        json.dumps(rebuilt, allow_nan=False, indent=2).encode() + b"\n" == raw,
        "inconsistent research report",
    )
    return rebuilt


def header(name, generation, limit, budget):
    require(name in SOURCES, "unsupported subject")
    require(0 < generation < 2**64 and 0 <= limit <= 4096, "generation or length")
    need = 0 if name == "echo" else limit + 1
    require(need <= budget < 2**64, "insufficient completion ceiling")
    return companion.header(name)[:11] + struct.pack(">QHQ", generation, limit, budget)


def prepare(root, pin, key, domain, name, generation, limit, budget):
    new = header(name, generation, limit, budget)
    require(all(len(x) == 32 and any(x) for x in (pin, key, domain)), "approval field")
    report = reviewed(root, pin)

    def load(path, expected, cap):
        data = supervisor.bounded(path, cap)
        require(digest(data).hex() == expected, "changed approval input")
        return data

    source = load(SOURCES[name], report["proof_inputs"][str(SOURCES[name])], 65536)
    host = bytes.fromhex(
        load(model.HOST, report["proof_inputs"][str(model.HOST)], 1 << 20).decode()
    )
    record = load(
        root / f"{name}.bundle", report["artifacts"][f"{name}.bundle"], 4 << 20
    )
    expected = b"SIGIL-FC\x01" + b"".join(
        struct.pack("<BI", tag, len(data)) + data
        for tag, data in enumerate([NAME, source, host], 1)
    )
    require(record.startswith(expected), "wrong source or provider")
    fcp = load(root / f"{name}.fcp", report["companions"][f"{name}.fcp"], 189)
    require(
        fcp[:29] == companion.header(name) and fcp[29:61] == digest(record),
        "wrong companion",
    )
    updated = new + fcp[29:]
    cert = load(root / f"{name}.v9", report["evidence"][f"{name}.v9"], 65536)
    tag = {"darwin-arm64-external": 1, "linux-x86_64-address-space": 2}[
        report["isolated_target"]
    ]
    worker = field(report["isolated_worker"].removeprefix("sha256:"))
    message = b"".join(
        (
            b"SIGIL-APPROVAL\x01",
            bytes([tag]),
            key,
            domain,
            pin,
            worker,
            digest(host),
            digest(NAME),
            digest(source),
            digest(cert),
            updated,
        )
    )
    require(len(message) == 461, "wrong approval length")
    return message, updated


def stage(root, output, name, message, fcp):
    """Copy the exact release bytes that the operator is about to review."""
    require(len(message) == 461 and message[272:] == fcp, "approval message")
    entries = [
        ("pilot.sigil", SOURCES[name], 65536, message[208:240]),
        ("subject.v9", root / f"{name}.v9", 65536, message[240:272]),
        ("subject.bundle", root / f"{name}.bundle", 4 << 20, fcp[29:61]),
    ]
    files = {"approval.msg": message, "subject.fcp": fcp}
    for target, path, cap, expected in entries:
        data = supervisor.bounded(path, cap)
        require(digest(data) == expected, "changed release input")
        files[target] = data
    output.mkdir(mode=0o700, exist_ok=False)
    for target, data in files.items():
        with (output / target).open("xb") as f:
            f.write(data)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("replay", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("subject", choices=SOURCES)
    for flag in ("report-sha256", "key", "domain"):
        p.add_argument("--" + flag, required=True, type=field)
    for flag in ("generation", "limit", "budget"):
        p.add_argument("--" + flag, required=True, type=int)
    args = p.parse_args()
    message, fcp = prepare(
        args.replay,
        args.report_sha256,
        args.key,
        args.domain,
        args.subject,
        args.generation,
        args.limit,
        args.budget,
    )
    stage(args.replay, args.output, args.subject, message, fcp)
    print("Unsigned research message", digest(message).hex())
    print("Companion SHA-256", digest(fcp).hex())


if __name__ == "__main__":
    main()
