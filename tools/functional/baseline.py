"""Compare observations with the reviewed M0 records. Never updates a checked-in pin."""

import argparse
import hashlib
import json
import re
import resource
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path("docs/formal/functional")
FIXTURES = ROOT / "fixtures"
COMPILER = Path("crates/sigil-compiler/src")
RUNTIME = Path("crates/sigil-runtime/src")
ABI = Path("crates/sigil-abi/src/lib.rs")


def require(value, reason):
    if not value:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def json_line(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n"


def source_items():
    # Read the production Rust declarations, not matches on the lowering side.
    for path in [
        COMPILER / "air.rs",
        COMPILER / "ast.rs",
        ABI,
        ABI.parent / "host_contract.rs",
    ]:
        text = path.read_text()
        for name, body in re.findall(
            r"^pub enum (\w+)[^{]*\{(.*?)^\}", text, re.S | re.M
        ):
            body = re.sub(r"//.*", "", body)
            variants = re.findall(r"^    ([A-Z]\w*)\b", body, re.M)
            require(variants, name)
            for variant in variants:
                yield "enum", f"{name}::{variant}", "language", path
    # This revision declares the fixed host operations as ABI constants.
    # Keep the namespace separate from the individual import names.
    for name in re.findall(
        r'^pub const RUNTIME_IMPORT_(\w+): &str = "(\w+)";', ABI.read_text(), re.M
    ):
        suffix, wire = name
        if suffix != "MODULE":
            yield "abi-import", wire, "language", ABI
    wasm = COMPILER / "wasm.rs"
    text = wasm.read_text().split("#[cfg(test)]")[0]
    for op in set(re.findall(r"\bInstruction::(\w+)", text)):
        yield "emitter", op, "backend", wasm
    for path in sorted(RUNTIME.rglob("*.rs")):
        # A separate "mod tests;" declaration at the top of a module
        # must not hide the production functions which follow it.
        text = re.split(
            r"(?m)^#\[cfg\(test\)\]\nmod tests\s*\{", path.read_text(), maxsplit=1
        )[0]
        for i, name in enumerate(
            re.findall(r"^\s*pub (?:async )?fn (\w+)", text, re.M)
        ):
            yield "runtime", f"{path.stem}/{i}/{name}", "runtime", path
    host = RUNTIME / "ephemeral_profile.rs"
    for name, arity in re.findall(r'\("(\w+)", (\d+)\)', host.read_text()):
        yield "host", f"{name}/{arity}", "runtime", host
    for path in sorted(Path("stdlib").rglob("*.sigil")):
        for ordinal, (kind, name) in enumerate(
            re.findall(
                r"^\s*(?:pub\s+)?(?:extern .+? )?(fn|enum|record|effect|trait|impl|type|actor|cap type)\s+(\w+)",
                path.read_text(),
                re.M,
            )
        ):
            yield (
                "library",
                f"{path.relative_to('stdlib')}/{ordinal}/{kind}/{name}",
                "library",
                path,
            )
    for path in sorted(Path("tools").glob("*.sigil")):
        yield "tool", path.stem, "tools", path


def wat_items(wat):
    for line in wat.splitlines():
        line = line.strip()
        if match := re.match(r'\(import "([^"]+)" "([^"]+)"', line):
            yield "import", ".".join(match.groups())
        elif match := re.match(r'\(export "([^"]+)" \(func (\d+)\)', line):
            yield "entry", match[1]
        elif match := re.match(r"([a-z][a-z0-9_.]*)\b", line):
            yield "opcode", match[1]
        elif line.startswith(("(global ", "(elem ", "(data ")):
            for op in re.findall(r"\b(?:i32|i64)\.const\b", line.split('"')[0]):
                yield "opcode", op


def observe(cli, src, profile, out, inventory):
    args = [cli, "check", src, "--wat", "--json"]
    if profile == "ephemeral":
        args.extend(["--host-profile", profile])
    proc = subprocess.run(args, capture_output=True, timeout=60)
    key = f"{profile}/{src}"
    require(proc.returncode in (0, 1), (key, proc.stderr))
    reply = json.loads(proc.stdout)
    raw = out / "raw" / (key + ".json")
    raw.parent.mkdir(parents=True, exist_ok=True)
    raw.write_bytes(proc.stdout)
    row = {"case": key, "source": digest(src.read_bytes())}
    if proc.returncode:
        require(reply["status"] == "error" and reply["diagnostics"], key)
        row["errors"] = [
            [
                d["code"],
                (d.get("location") or {}).get("span"),
                d["message"] if d["code"] == "I013" else None,
            ]
            for d in reply["diagnostics"]
        ]
        return row
    require(reply["status"] == "ok", key)
    data = reply["data"]
    cert = data["certificate"]
    require(
        data["solver_verified"] is True
        and cert["capability"]["solver_verified"] is True
        and cert["schema_version"] == 9
        and cert["formal"]["model_version"] == 9,
        key,
    )
    # Exclude solver work counters and timings. Both depend on platform and cache state.
    row.update(
        formal=digest(json_line(cert["formal"]).encode()),
        effects=cert["effects_required"],
        entry_caps=data["entry_caps"],
        ownership=cert["ownership"],
        fuel=data["fuel_budget"],
        capability={
            k: v for k, v in cert["capability"].items() if not k.startswith("z3_")
        },
    )
    for ring in ("inner", "outer"):
        fp = cert[f"wasm_{ring}_fingerprint"]
        wat = data["wat"].get(ring)
        require(bool(fp) == bool(wat) and (fp or ring == "outer"), key)
        row[ring] = fp["hash"] if fp else None
        if wat:
            require(
                ('(@custom "sigil.host-profile"' in wat) == (profile == "ephemeral"),
                key,
            )
            for kind, item in wat_items(wat):
                inventory.setdefault((kind, item), ("backend", f"{key}#{ring}"))
    return row


def index_items(declarations):
    inventory = {}
    for kind, item, owner, path in declarations:
        require((kind, item) not in inventory, f"duplicate identity {kind}/{item}")
        inventory[kind, item] = (owner, str(path))
    return inventory


def launcher_inputs():
    root = RUNTIME.parent
    return [
        root / "Cargo.toml",
        root / "examples/functional_review.rs",
        root / "examples/functional_approval.rs",
        root / "tests/functional_worker.rs",
        root / "tests/support/functional_subject.rs",
        Path("crates/sigil-serve/examples/functional_shutdown.rs"),
        *(
            path
            for component in ("sigil-cli", "sigil-mcp", "sigil-serve")
            for crate in [Path("crates") / component]
            for path in [crate / "Cargo.toml", *(crate / "src").rglob("*.rs")]
        ),
        root / "examples/functional_invocation.rs",
        root / "tests/support/functional_inputs.rs",
        root / "tests/support/functional_grants.rs",
    ]


def collect(cli, out):
    # The inventory is lexical. Require review even when a new syntactic
    # form would be invisible to an existing extractor (e.g. a macro).
    sources = [COMPILER / name for name in ("air.rs", "ast.rs", "wasm.rs")]
    sources.extend(ABI.parent.rglob("*.rs"))
    sources.extend(RUNTIME.rglob("*.rs"))
    sources.extend(launcher_inputs())
    sources.extend(Path("stdlib").rglob("*.sigil"))
    (out / "surfaces.sha256").write_text(
        "".join(f"{digest(path.read_bytes())}  {path}\n" for path in sorted(sources))
    )
    inventory = index_items(source_items())
    cases = []
    for folder in ["tools", "tests/compile", "tests/reject", "tests/attack", FIXTURES]:
        for src in sorted(Path(folder).glob("*.sigil")):
            for profile in ("ephemeral", "legacy"):
                row = observe(cli, src, profile, out, inventory)
                cases.append(row)
                if src.parent == FIXTURES or folder == "tests/compile":
                    require("errors" not in row, row)
                if folder == "tests/reject" or "expect-error:" in src.read_text():
                    require("errors" in row, row)
    counts = Counter(kind for kind, _ in inventory)
    require(
        all(
            counts[k]
            for k in [
                "enum",
                "abi-import",
                "library",
                "runtime",
                "host",
                "import",
                "opcode",
                "entry",
                "emitter",
                "tool",
            ]
        ),
        counts,
    )
    print(dict(counts))
    print(Counter((r["case"].split("/")[0], "errors" in r) for r in cases))
    (out / "cases.jsonl").write_text("".join(map(json_line, cases)))
    # Candidate rows are always pending. Review and assign a status explicitly in the repository.
    (out / "coverage.tsv").write_text(
        "".join(
            f"{kind}\t{item}\tpending\t{owner}\t{witness}\n"
            for (kind, item), (owner, witness) in sorted(inventory.items())
        )
    )


def reviewed_surfaces():
    """Retain the frozen M0 list. Permit only the reviewed pilot additions."""
    module = RUNTIME / "ephemeral.rs"
    declaration = b'#[cfg(feature = "functional-pilot")]\npub mod pilot;\n\n'
    actual = module.read_bytes()
    require(actual.count(declaration) == 1, "missing opt-in runtime boundary")
    pins = {}
    for manifest in ["surfaces.sha256", "m4-launcher.sha256"]:
        for line in (ROOT / manifest).read_text().splitlines():
            hashed, name = line.split("  ")
            path = Path(name)
            if path == module and manifest == "m4-launcher.sha256":
                require(
                    digest(actual.replace(declaration, b"")) == pins[path],
                    "ordinary ephemeral runtime changed since M0",
                )
            else:
                require(path not in pins, f"duplicate reviewed surface {path}")
            pins[path] = hashed
    return "".join(f"{pins[p]}  {p}\n" for p in sorted(pins)).encode()


def reviewed_items():
    return (ROOT / "coverage.tsv").read_text() + (ROOT / "m4-launcher.tsv").read_text()


def compare(out):
    require(
        reviewed_surfaces() == (out / "surfaces.sha256").read_bytes(),
        "review the changed language, emitter, ABI, runtime or stdlib surface",
    )
    wanted = (ROOT / "cases.jsonl").read_text().splitlines()
    got = (out / "cases.jsonl").read_text().splitlines()
    if wanted != got:
        changed = [json.loads(line)["case"] for line in set(wanted) ^ set(got)]
        raise ValueError(f"changed observations: {sorted(set(changed))[:15]}")
    expected = {}
    for line in reviewed_items().splitlines():
        kind, name, status, owner, witness = line.split("\t")
        require(
            status == "pending" and owner and witness,
            line,
        )
        require((kind, name) not in expected, line)
        expected[kind, name] = (owner, witness)
    observed = {}
    for line in (out / "coverage.tsv").read_text().splitlines():
        kind, name, status, owner, witness = line.split("\t")
        require(status == "pending" and (kind, name) not in observed, line)
        observed[kind, name] = (owner, witness)
    require(
        expected and observed == expected,
        f"unclassified or stale coverage: {list(set(expected.items()) ^ set(observed.items()))[:8]}",
    )
    print(f"matched {len(got)} observations and {len(expected)} coverage items")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cli", type=Path, default=Path("target/release/sigil"))
    parser.add_argument(
        "--candidate", action="store_true", help="emit observations only for review"
    )
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    collect(args.cli, args.out)
    (args.out / "metrics.json").write_text(
        json_line(
            {
                "cli_sha256": digest(args.cli.read_bytes()),
                "wall_seconds": time.monotonic() - start,
                "max_child_rss_bytes": resource.getrusage(
                    resource.RUSAGE_CHILDREN
                ).ru_maxrss
                * (1 if sys.platform == "darwin" else 1024),
            }
        )
    )
    if not args.candidate:
        compare(args.out)


if __name__ == "__main__":
    main()
