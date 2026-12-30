"""Fail-closed collection and verification of functional research evidence."""

import json
import os
import stat
import sys
import tempfile
from pathlib import Path

import approval
import supervisor
from baseline import require
from supervisor import bounded, encode

from functional_evidence import record, service
from functional_evidence.audit import sha

MANIFEST = "manifest.json"


def directory(path):
    require(stat.S_ISDIR(path.lstat().st_mode), "expected physical directory")


def read_logs(root, complete):
    directory(root)
    names = set(service.OUTPUTS)
    if complete:
        names.add(MANIFEST)
    with os.scandir(root) as entries:
        for item in entries:
            require(item.name in names, "unexpected output")
            names.remove(item.name)
    require(not names, "missing output")
    return {name: bounded(root / name, size) for name, size in service.OUTPUTS.items()}


def certificate(data):
    raw = encode(data) + b"\n"
    require(len(raw) <= record.MAX_MANIFEST, "manifest limit")
    return raw


def compare(raw, pin, binding, logs):
    require(approval.digest(raw) == pin, "wrong manifest digest")
    # The only values taken from the file are historical measurements.
    # Every statement, file, subject, result, assumption and status field
    # is regenerated. Exact bytes also reject aliases such as True for 1.
    metrics = json.loads(raw)["measurements"]
    expected = certificate(record.manifest(binding, logs, metrics))
    require(raw == expected, "manifest not reproduced")


def inspect(root, pin, binding):
    directory(root)
    raw = bounded(root / MANIFEST, record.MAX_MANIFEST)
    require(approval.digest(raw) == pin, "wrong manifest digest")
    logs = read_logs(root, True)
    compare(raw, pin, binding, logs)
    return logs


def publish(root, raw, check):
    # The final link is the commit point. Never replace an earlier record.
    with tempfile.NamedTemporaryFile(dir=root) as out:
        require(out.write(raw) == len(raw), "short manifest write")
        out.flush()
        os.fsync(out.fileno())
        check()
        os.link(out.name, root / MANIFEST)


def fresh(pilot, pin, root, check):
    cmd = [
        sys.executable,
        "-I",
        "-S",
        "-B",
        str(service.HERE / "child.py"),
        str(pilot),
        pin.hex(),
        str(root),
    ]
    result = supervisor.supervise(cmd, check, root)
    require(type(result) is dict and "logs" in result, "invalid child response")
    logged = result.pop("logs")
    metrics = record.measurements(result)
    logs = read_logs(root, False)
    require(logged == {k: sha(v) for k, v in logs.items()}, "child output changed")
    check()
    return logs, metrics


def run(mode, pilot, pin, worker, root, evidence_pin):
    directory(pilot)
    with supervisor.deadline(service.LIMITS["wall_seconds"]) as check:
        binding = record.bind(pilot, pin, worker)
        check()
        if mode == "collect":
            root.mkdir(mode=0o700)
            logs, metrics = fresh(pilot, pin, root, check)
            raw = certificate(record.manifest(binding, logs, metrics))
            require(record.bind(pilot, pin, worker) == binding, "changed inputs")
            require(read_logs(root, False) == logs, "changed outputs")
            publish(root, raw, check)
            return sha(raw)

        require(
            mode in ("inspect", "verify", "challenge") and evidence_pin is not None,
            "mode",
        )
        saved = inspect(root, evidence_pin, binding)
        check()
        if mode == "challenge":
            from functional_evidence import self_test

            self_test.challenge(binding, saved)
        if mode == "verify":
            # The new directory starts empty. No object, path, script or
            # verdict from the submitted manifest enters the fresh build.
            with tempfile.TemporaryDirectory() as work:
                actual, _ = fresh(pilot, pin, Path(work).resolve(), check)
                require(
                    actual == saved, "fresh replay disagrees with retained evidence"
                )
        require(record.bind(pilot, pin, worker) == binding, "changed inputs")
        require(inspect(root, evidence_pin, binding) == saved, "changed evidence")
        check()
        return evidence_pin.hex()
