"""Reconcile existing manifests, never grant authority or update an expected pin."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tools/functional"))
import baseline  # noqa: E402

FROZEN = Path("docs/formal/functional")
SOLVER = Path("crates/sigil-compiler/tests/z3_corpus")
MANIFEST = Path("tests/parity/manifest.tsv")
LANES = {
    "parity_manifest": (
        "--no-default-features",
        (
            "parity_manifest_matches_the_committed_rows",
            "parity_regenerator_stays_ignored_and_env_armed",
            "parity_comparator_detects_each_drift_kind",
            "parity_row_computation_is_deterministic",
        ),
        ("regenerate_parity_manifest",),
    ),
    "solver_off_refinement_contracts": (
        "--no-default-features",
        (
            "dbc1_solver_off_decides_z3_corpus_refinements",
            "anti_stub_a_violating_fixture_whose_violation_is_deleted_fails_the_comparison",
        ),
        (),
    ),
    "z3_corpus": (
        "--features solver",
        (
            "z3_corpus_passes_in_both_orders",
            "every_solver_check_has_theory_comment",
            "observed_fragment_matches_the_inventory_manifest",
            "production_solver_check_count_matches_inventory",
        ),
        (),
    ),
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def column(kind, witness):
    if kind == "enum":
        return {"ast.rs": "source", "air.rs": "air"}.get(Path(witness).name, "abi")
    return {
        "tool": "source",
        "library": "source",
        "abi-import": "abi",
        "emitter": "wasm",
        "opcode": "wasm",
        "entry": "wasm",
        "import": "wasm",
        "host": "runtime",
        "runtime": "runtime",
    }[kind]


def inventory():
    # The frozen catalogue is a coverage denominator. No item becomes proved
    # merely because a related feature passes a contract or a test.
    seen = set()
    for line in baseline.reviewed_items().splitlines():
        kind, key, status, owner, witness = line.split("\t")
        check(
            (kind, key) not in seen and status == "pending" and owner and witness, line
        )
        seen.add((kind, key))
        yield column(kind, witness), kind, key, owner, witness, "inventory-only"


# Review links for the initial core, not compiler correspondence evidence.
# These are names from the production inventory, not derived from the examples.
# A missing link stays visible in the ledger, even when a local theorem passes.
ROUTES = {
    # source variant, AIR variant, emitter, observed WAT instruction
    "add": ("BinaryOp::Add", "AirValue::Binary", "I64Add", "i64.add"),
    "subtract": ("BinaryOp::Sub", "AirValue::Binary", "I64Sub", "i64.sub"),
    "multiply": ("BinaryOp::Mul", "AirValue::Binary", "I64Mul", "i64.mul"),
    "less": ("BinaryOp::Lt", "AirValue::Binary", "I64LtS", "i64.lt_s"),
    "equal": ("BinaryOp::Eq", "AirValue::Binary", "I64Eq", "i64.eq"),
    "call": ("Expr::Call", "AirStmt::Call", "Call", "call"),
    "load8": ("Expr::Call", "AirStmt::IntrinsicLoad8", "I32Load8U", "i32.load8_u"),
    "branch": ("Stmt::If", "AirTerminator::Branch", "If", "if"),
    "loop": ("Stmt::While", "AirTerminator::Loop", "Loop", "loop"),
    "debit": ("Stmt::While", "AirStmt::FuelDecrement", "Call", "call"),
    "return": ("Stmt::Return", "AirTerminator::Return", "Return", "return"),
}


def review_links(items):
    index = {(layer, kind, key): [] for layer, kind, key, *_ in items}
    for route, (src, air, emit, opcode) in ROUTES.items():
        keys = [
            ("source", "enum", src),
            ("air", "enum", air),
            ("wasm", "emitter", emit),
            ("wasm", "opcode", opcode),
            ("runtime", "runtime", "ephemeral/3/execute_ephemeral_with_budgets"),
        ]
        if route == "debit":
            keys.extend(
                [
                    ("abi", "abi-import", "fuel_decrement"),
                    ("wasm", "import", "sigil.fuel_decrement"),
                ]
            )
        for key in keys:
            check(key in index, f"missing {route} inventory item {key}")
            index[key].append(route)
    return index


def solver_rows():
    fixtures = {}
    for path in sorted(SOLVER.glob("*.sigil")):
        data = path.read_bytes()
        header = re.search(rb"(?m)^// expect-(ok|error|shape)\b", data)
        check(header is not None, str(path))
        fixtures[path.as_posix()] = (header[1].decode(), digest(data))
    return fixtures


def partition(rows, solver):
    old, added = [], {}
    for line in rows:
        if line.startswith("#"):
            continue
        path, verdict, src, _inner, _outer, _diagnostics, _meta = line.split("\t")
        check(src == digest(Path(path).read_bytes()), path)
        if path not in solver:
            old.append(line)
            continue
        kind, expected = solver[path]
        check(path not in added and src == expected, path)
        check(verdict == ("reject" if kind == "error" else "ok"), path)
        added[path] = line
    check(added.keys() == solver.keys(), "missing solver fixture in parity")
    return old, added


def snapshot():
    solver = solver_rows()
    lines = MANIFEST.read_text().splitlines()
    old, added = partition(lines, solver)
    items = list(inventory())
    review_links(items)
    cases = [
        json.loads(line) for line in (FROZEN / "cases.jsonl").read_text().splitlines()
    ]
    for case in cases:
        check(
            digest(Path(case["case"].split("/", 1)[1]).read_bytes()) == case["source"],
            case["case"],
        )
    surfaces = baseline.reviewed_surfaces()
    for line in surfaces.decode().splitlines():
        expected, name = line.split("  ")
        check(digest(Path(name).read_bytes()) == expected, name)
    suites = json.loads((FROZEN / "security.json").read_bytes())
    pins = (
        [Path("tests/parity/release-diagnostics.tsv")]
        + [
            FROZEN / name
            for name in (
                "security.json",
                "cases.jsonl",
                "coverage.tsv",
                "m4-launcher.tsv",
                "surfaces.sha256",
                "m4-launcher.sha256",
            )
        ]
        + [
            Path("proofs/lean") / name
            for name in (
                "m3-replay.json",
                "m4-replay.json",
                "m5-parser-replay.json",
                "worker-replay.json",
                "m6-hosts.json",
                "m7-actors.json",
            )
        ]
    )
    return {
        "legacy": {
            "rows": len(old),
            "sha256": digest(("\n".join(old) + "\n").encode()),
        },
        "solver": {
            "headers": dict(Counter(k for k, _ in solver.values())),
            "rows": len(added),
            "sha256": digest("\n".join(added.values()).encode()),
        },
        "observations": dict(Counter(c["case"].split("/")[0] for c in cases)),
        "inventory": dict(Counter(x[0] for x in items)),
        "surfaces": len(surfaces.splitlines()),
        "security": {
            key: dict(Counter(status for _, status in rows))
            for key, rows in suites.items()
        },
        "inputs": {str(path): digest(path.read_bytes()) for path in pins},
    }


def validate_log(log, required, ignored=()):
    found = re.findall(r"^test (\S+) \.\.\. (ok|ignored|FAILED)\b", log, re.M)
    expected = [(name, "ok") for name in required] + [
        (name, "ignored") for name in ignored
    ]
    summary = re.findall(
        r"^test result: ok\. (\d+) passed; 0 failed; (\d+) ignored;", log, re.M
    )
    check(
        sorted(found) == sorted(expected)
        and summary == [(str(len(required)), str(len(ignored)))],
        "missing test or incomplete output",
    )
    return len(required)


def run_lanes():
    for index, name in enumerate(("parity_manifest", *LANES)):
        flags, required, ignored = LANES[name]
        debug = index == 0
        started = time.monotonic()
        cmd = [
            "cargo",
            "test",
            "--locked",
            *([] if debug else ["--release"]),
            "-p",
            "sigil-compiler",
            *flags.split(),
            "--test",
            name,
            "--",
            "--format=pretty",
        ]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, text=True, timeout=2400)
        print(proc.stdout, end="")
        proc.check_returncode()
        count = validate_log(proc.stdout, required, ignored)
        print(f"{name} passed {count} in {time.monotonic() - started:.2f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--candidate", action="store_true", help="print proposed pins for review"
    )
    parser.add_argument("--ledger", action="store_true", help="print inventory as TSV")
    parser.add_argument(
        "--test", action="store_true", help="also execute three Rust lanes"
    )
    args = parser.parse_args()
    check(Path.cwd() == ROOT, "run from workspace root")
    result = snapshot()
    if args.candidate:
        check(not args.test and not args.ledger, "candidate mode is observational only")
        print(json.dumps(result, sort_keys=True, indent=2))
        return
    check(
        result == json.loads((HERE / "baseline.json").read_bytes()), "changed baseline"
    )
    if args.ledger:
        items = list(inventory())
        links = review_links(items)
        print("layer\tkind\tname\towner\twitness\tstatus\treview_links")
        for row in items:
            print(*row, ",".join(links[row[:3]]) or "unmapped", sep="\t")
    else:
        print("baseline matched", result["inventory"])
    if args.test:
        run_lanes()


if __name__ == "__main__":
    main()
