"""Run the SIGIL side of the Rattle comparison against synthetic data."""

import itertools
import json
import subprocess
import tempfile
from pathlib import Path
from statistics import median
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / "target/release/sigil"
CSV = ROOT / "tools/task036_csv_header.sigil"
HEAD = """module tool;

pub fn tool_main(p: i64, n: i64) -> i64 {
    let mut i = 0;
    while i < n {
        if load8(p + i) == 10 {
            return p * 4294967296 + i + 1;
        }
        i += 1;
    }
    return p * 4294967296 + n;
}
"""


def cli(*args, expect="ok"):
    run = subprocess.run(
        [CLI, *args, "--json"], cwd=ROOT, text=True, capture_output=True, timeout=30
    )
    reply = json.loads(run.stdout)
    codes = [item["code"] for item in reply.get("diagnostics", [])]
    if expect == "ok":
        passed = run.returncode == 0 and reply["status"] == "ok"
    else:
        passed = run.returncode == 1 and reply["status"] == "error" and expect in codes
    if not passed:
        raise RuntimeError(f"Expected {expect}, got {run.stdout} {run.stderr}")
    return reply.get("data", {})


def certify(source, cert):
    cli("check", source, "--cert", cert)
    record = json.loads(cert.read_text())
    if (
        not record["capability"]["solver_verified"]
        or record["formal"]["model_version"] != 9
    ):
        raise RuntimeError("Requires a solver-enabled model 9 build")
    return record["effects_required"]


def first_line(root):
    # Exhaust all lengths 0 through 4 over NUL, LF, CR and a non-UTF-8 byte.
    cases = [
        bytes(x)
        for n in range(5)
        for x in itertools.product([0, 10, 13, 255], repeat=n)
    ]
    source, cert = root / "head.sigil", root / "head.json"
    for name, body in [("through LF", HEAD), ("omit LF", HEAD.replace("i + 1;", "i;"))]:
        source.write_text(body)
        effects = certify(source, cert)
        mismatches = []
        for data in cases:
            prefix, lf, _ = data.partition(b"\n")
            result = cli("forge", source, "--cert", cert, "--input-hex", data.hex())
            if bytes.fromhex(result["output_hex"]) != prefix + lf:
                mismatches.append(data)
        print(f"{name}: {len(mismatches)}/{len(cases)} mismatches, effects {effects}")
        expected = [] if name == "through LF" else [x for x in cases if b"\n" in x]
        if effects or mismatches != expected:
            raise RuntimeError(f"Unexpected first-line result for {name}")


def csv_example(root):
    inbox = root / "inbox"
    inbox.mkdir()
    data = inbox / "sample.csv"
    data.write_bytes(b"id,name,qty\n1,apple,3\n")
    grant = ["--input", data, "--fs", inbox]
    cert, changed = root / "old.json", root / "changed.sigil"
    effects = certify(CSV, cert)
    original = cli("forge", CSV, "--cert", cert, *grant)
    cli("forge", CSV, "--cert", cert, *grant, "--fuel", "1", expect="R801")
    changed.write_text(CSV.read_text().replace("if b == 10", "if b == 44"))
    cli("forge", changed, "--cert", cert, *grant, expect="R819")
    fresh = root / "fresh.json"
    new_effects = certify(changed, fresh)
    edited = cli("forge", changed, "--cert", fresh, *grant)
    outputs = original["output_text"], edited["output_text"]
    if outputs != ("id,name,qty", "id") or effects != new_effects:
        raise RuntimeError(
            f"Unexpected CSV results {outputs}, {effects}, {new_effects}"
        )
    print(f"CSV: {outputs}, same effects {effects}, stale cert R819, low fuel R801")
    for command in [
        ("check", CSV, "--cert", cert),
        ("forge", CSV, "--cert", cert, *grant),
    ]:
        timings = []
        for _ in range(35):
            start = perf_counter()
            result = cli(*command)
            timings.append((perf_counter() - start) * 1000)
            if command[0] == "forge" and result["output_text"] != outputs[0]:
                raise RuntimeError("CSV output changed during timing")
        print(f"CSV {command[0]} median after 5 warmups: {median(timings[5:]):.2f} ms")


def policy_checks(root):
    source = root / "example.sigil"
    checks = [
        (
            "module ex; fn f(x: i64 @Secret) -> i64 @LABEL { return x; }",
            "LABEL",
            [("Secret", "ok"), ("Public", "T001")],
        ),
        (
            "module ex; fn f(x: bool @LABEL) -> i64 @SecretCT { if x { return 1; } else { return 0; } }",
            "LABEL",
            [("Public", "ok"), ("SecretCT", "T020")],
        ),
        (
            "module ex; fn need(x:i64) where x > 0 -> i64 { return x; } fn test() -> i64 { return need(ARG); }",
            "ARG",
            [("1", "ok"), ("0", "T224")],
        ),
        (
            "PREFIX fn f() -> i64 ! { Alloc } { return alloc(8); } fn g() -> i64 ! {} { return f(); }",
            "PREFIX",
            [
                ("#[ring(outer)] module ex; effect Alloc;", "E001"),
                ("#[ring(outer)] module ex;", "ok"),
                ("#[ring(inner)] module ex; effect Alloc;", "ok"),
            ],
        ),
    ]
    for template, key, choices in checks:
        for value, expected in choices:
            source.write_text(template.replace(key, value) + "\n")
            cli("check", source, expect=expected)
            print(f"{value}: {expected}")
    cli("check", "tests/reject/use_after_move.sigil", expect="O001")
    print("Double use of fuel: O001")


if __name__ == "__main__":
    print(cli("--version"))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        csv_example(work)
        policy_checks(work)
        first_line(work)
