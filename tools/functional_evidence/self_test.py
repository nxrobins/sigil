"""Deterministic refusal controls. Never modify the supplied evidence."""

import copy
import json
import os
import tempfile
from pathlib import Path

import admission
from baseline import require
from supervisor import encode

from functional_evidence import audit, record, service, supervise


def refuse(label, action, exceptions=(ValueError,)):
    try:
        action()
    except exceptions:
        return
    raise RuntimeError("unexpected acceptance of " + label)


def fixture_controls():
    # The canonical issuer is comparison data. All other bytes remain pinned.
    live = {key: bytes([i]) * 189 for i, key in enumerate(audit.SUBJECTS, 1)}
    canonical = service.reference(live)
    require(
        service.reference(canonical) == canonical
        and record.invocation(live) != record.invocation(canonical),
        "reference isolation",
    )
    for key, raw in live.items():
        for i in (0, 28, 29, 60, 61, 92, 93, 124, 125, 156, 157, 188):
            changed = raw[:i] + bytes([raw[i] ^ 1]) + raw[i + 1 :]
            values = {**live, key: changed}
            require(
                (service.reference(values) == canonical) == (61 <= i < 93)
                and record.invocation(values) != record.invocation(live),
                "issuer boundary",
            )
    refuse("missing subject", lambda: service.reference({}))
    refuse("truncated companion", lambda: service.reference({**live, "echo": b""}))


def run():
    fixture_controls()
    # Keep the independent service totals in sync with all route probes.
    calls = [
        row
        for image in admission.IMAGES
        for route in admission.ROUTES
        for row in admission.calls(image, route)
    ]
    record.decision_counts(calls)
    without_caps = [row for row in calls if " grant9 " not in row]
    refuse(
        "missing entry capability refusals",
        lambda: record.decision_counts(without_caps),
    )
    for target, expected in record.RUNTIME.items():
        record.check_runtime(target, expected, expected)
        for wrong in record.RUNTIME.values():
            if wrong != expected:
                refuse(
                    "cross-target dependencies",
                    lambda t=target, w=wrong: record.check_runtime(t, w, w),
                )
                refuse(
                    "edited dependency inventory",
                    lambda t=target, w=wrong, e=expected: record.check_runtime(t, e, w),
                )
    refuse("unknown target", lambda: record.check_runtime("other", "x", "x"))
    metrics = {"wall_ns": 5, "largest_child_rss_bytes": 16}
    require(record.measurements(metrics) == metrics, "healthy measurements")
    for key, limit in [
        ("wall_ns", 10**9 * service.LIMITS["wall_seconds"]),
        ("largest_child_rss_bytes", 2**63),
    ]:
        for value in (0, -1, 1.0, True, "1", None, limit):
            refuse(
                key,
                lambda key=key, value=value: record.measurements(
                    {**metrics, key: value}
                ),
            )
    refuse("extra measurement", lambda: record.measurements({**metrics, "pass": True}))
    refuse("missing measurement", lambda: record.measurements({}))
    rust = (
        b"\nrunning 1 test\ntest only ... ok\n\n"
        b"test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 10 filtered out; finished in 0.00s\n\n"
    )
    require(record.check_log("pipeline", rust) == ["only"], "positive log")
    for changed in (
        b"",
        rust + rust,
        b"running 0 tests\n" + rust,
        rust.replace(b"10 filtered", b"0 filtered"),
        rust.replace(b"0.00s", b"nan"),
        rust.replace(b"1 passed", b"0 passed"),
        rust.replace(b"0 ignored", b"1 ignored"),
        rust.replace(b"... ok", b"... ignored"),
        rust + b"test other ... ignored\n",
    ):
        refuse(
            "broken test log",
            lambda changed=changed: record.check_log("pipeline", changed),
        )

    graph = {"root": ["a", "b"], "a": ["b"], "b": ["a"]}
    require(audit.closure(graph, "root") == graph.keys(), "cyclic closure")
    refuse("missing declaration", lambda: audit.closure({"a": ["b"]}, "a"))
    statement = (
        "Eq.{1} (Functional.Wasm.Binding.verify record_echo) Bool.true → "
        "WorkerStream.AtService endpoint_echo record_echo ephemeralHost"
    )
    reached = audit.REQUIRED | {
        n + "_echo"
        for n in ("service", "child", "binding", "record", "bundle", "endpoint")
    }
    audit.check_service("echo", statement, reached)
    refuse(
        "wrong premise",
        lambda: audit.check_service(
            "echo", statement.replace("true", "false"), reached
        ),
    )
    refuse(
        "cross-subject",
        lambda: audit.check_service("echo", statement, reached | {"bundle_line"}),
    )
    for item in reached:
        refuse(
            "lost proof dependency",
            lambda item=item: audit.check_service("echo", statement, reached - {item}),
        )

    def late():
        raise TimeoutError

    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        manifest = root / supervise.MANIFEST
        refuse(
            "publication after deadline",
            lambda: supervise.publish(root, b"partial", late),
            (TimeoutError,),
        )
        require(not manifest.exists(), "incomplete publication")
        for name in service.OUTPUTS:
            (root / name).write_bytes(b"fixture")
        supervise.read_logs(root, False)
        refuse("missing final file", lambda: supervise.read_logs(root, True))
        supervise.publish(root, b"complete", lambda: None)
        refuse(
            "replacement",
            lambda: supervise.publish(root, b"changed", lambda: None),
            (FileExistsError,),
        )
        require(manifest.read_bytes() == b"complete", "changed prior output")
        logs = supervise.read_logs(root, True)
        refuse(
            "failed output check",
            lambda: record.check_outputs(logs, {"service_fixtures": {}}),
        )
        refuse("bad pin", lambda: supervise.inspect(root, b"\0" * 32, {}))
        extra = root / "extra"
        extra.touch()
        refuse("unknown file", lambda: supervise.read_logs(root, True))
        extra.unlink()
        target = root / "audit.log"
        target.unlink()
        refuse("missing log", lambda: supervise.read_logs(root, True))
        target.symlink_to(manifest)
        refuse("linked log", lambda: supervise.read_logs(root, True), (OSError,))
        refuse("linked worker", lambda: record.image_hash(target), (OSError,))
        target.unlink()
        os.mkfifo(target)
        refuse("pipe", lambda: supervise.read_logs(root, True))
        target.unlink()
        target.write_bytes(b"X" * (service.OUTPUTS[target.name] + 1))
        refuse("oversize", lambda: supervise.read_logs(root, True))
    print(
        "Synthetic checks passed for meters, test inventories, dependencies, bounded files and publication."
    )


def challenge(binding, logs):
    # Build the reference and every challenge in memory. Supply a newly
    # computed outer pin even for damaged data, so its inner gate must fire.
    baseline = record.manifest(
        binding, logs, {"wall_ns": 1, "largest_child_rss_bytes": 1}
    )

    def submit(raw, files):
        supervise.compare(raw, bytes.fromhex(audit.sha(raw)), binding, files)

    good = supervise.certificate(baseline)
    submit(good, logs)
    changes = [
        ("schema", "legacy"),
        ("scope", "native"),
        ("authorizes_execution", True),
        ("release_eligible", True),
        ("status", "approved"),
        ("pending", []),
        ("assumptions", []),
        ("binding.commit", "0" * 40),
        ("binding.report_sha256", "0" * 64),
        ("binding.platform", "other"),
        ("binding.worker", "other"),
        ("binding.compiler_identity", "sha256:" + "0" * 64),
        ("binding.service_fixtures", {}),
        ("binding.toolchain", {}),
        ("binding.entry.ring", "outer"),
        ("binding.pilot_tests", {}),
        ("binding.retained_pilot_results", {}),
        ("binding.proof_and_validator_inputs", {}),
        ("checked.modules", 0),
        ("checked.call_decisions", 419),
        ("checked.stream_faults", 0),
        ("checked.invalid_proof_refusals", 0),
        ("checked.roots", {}),
        ("measurements.wall_ns", True),
        ("limits.cpu_seconds_per_process", 0),
    ]
    for key in audit.SUBJECTS:
        row = "binding.subjects." + key + "."
        changes.extend(
            [
                (row + "record_sha256", "0" * 64),
                (row + "companion_sha256", "0" * 64),
                (row + "stable_v9_sha256", "0" * 64),
                (row + "theorem", "other"),
                (row + "generation", 0),
                (row + "grants", ["FsIO"]),
                (row + "minimum_fuel", "unbounded"),
                (row + "sections.outer.bytes", 1),
            ]
        )
    for path, value in changes:
        doc = copy.deepcopy(baseline)
        parts = path.split(".")
        dest = doc
        for part in parts[:-1]:
            dest = dest[part]
        require(
            dest[parts[-1]] != value or type(dest[parts[-1]]) is not type(value),
            "ineffective change",
        )
        dest[parts[-1]] = value
        refuse(path, lambda doc=doc: submit(supervise.certificate(doc), logs))

    for raw in (
        good + b"\n",
        b'{"status":"research-only",' + good[1:],
        encode({**json.loads(good), "unknown": False}) + b"\n",
    ):
        refuse("noncanonical record", lambda raw=raw: submit(raw, logs))
    for name, data in logs.items():
        changed = {**logs, name: data + b"\n"}
        doc = copy.deepcopy(baseline)
        doc["retained"][name] = {
            "bytes": len(changed[name]),
            "sha256": audit.sha(changed[name]),
        }
        refuse(
            "changed " + name,
            lambda doc=doc, changed=changed: submit(
                supervise.certificate(doc), changed
            ),
        )
    submit(good, logs)
    print(
        f"Refused {len(changes)} field changes, 3 encoding changes and {len(logs)} altered outputs."
    )
