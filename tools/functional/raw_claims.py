"""Rebuild the production raw claims used by the functional binding."""

import hashlib
import json
import os
import re
import struct
import subprocess
from collections import Counter
from pathlib import Path

import tomllib
from baseline import require

LEAN = Path("proofs/lean")


def sources():
    """Topologically ordered checkout modules, excluding all cached project objects."""
    seen = set()
    order = []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        path = LEAN / f"LambdaSigil/{name}.lean"
        for dep in re.findall(
            r"^import LambdaSigil\.(\w+)\s*$", path.read_text(), re.M
        ):
            visit(dep)
        order.append(path)

    visit("RawClaimSurface")
    require(len(order) == 64, "production dependency inventory")
    return order


def packages():
    """Only Lake's pinned external libraries and the Lean sysroot may supply imports."""
    manifest = json.loads((LEAN / "lake-manifest.json").read_bytes())
    lib = LEAN / ".lake/packages"
    paths = []
    for item in manifest["packages"]:
        name = item["name"]
        require(
            re.fullmatch(r"[a-zA-Z0-9_-]+", name)
            and item["type"] == "git"
            and re.fullmatch(r"[a-f0-9]{40}", item["rev"]),
            "unpinned Lean dependency",
        )
        paths.append(lib / name / ".lake/build/lib/lean")
    require(
        (lib / "mathlib/.lake/build/lib/lean/Mathlib/Data/List/Nodup.olean").is_file(),
        "run lake exe cache get inside proofs/lean before replay",
    )
    return [str(path.absolute()) for path in paths]


def rebuild(obj):
    path = os.pathsep.join([str(obj), *packages()])
    (obj / "LambdaSigil").mkdir()
    for source in sources():
        name = source.relative_to(LEAN)
        output = obj / name.with_suffix(".olean")
        subprocess.run(
            ["lean", "-o", str(output), str(name)],
            cwd=LEAN,
            env={**os.environ, "LEAN_PATH": path},
            check=True,
            timeout=300,
        )
        require(output.is_file(), "missing raw claim dependency")
    print("Rebuilt 64 production modules for both raw claims.", flush=True)


def checker_identity():
    """Recompute the length-framed source pin carried by the formal report."""
    src = Path("crates/sigil-compiler/src/formal.rs")
    table = src.read_text().split("const CHECKER_EVIDENCE_SOURCES:")[1]
    table = table.split("= [", 1)[1].split("];", 1)[0]
    aliases = dict(
        re.findall(
            r'const (\w+): &\[u8\] =\s*include_bytes!\("([^"]+)"\)', src.read_text()
        )
    )
    digest = hashlib.sha256()
    entries = [line.strip().removesuffix(",") for line in table.strip().splitlines()]
    require(len(entries) == len(set(entries)) == 73, "checker inputs")
    for row in entries:
        require(row in aliases, "unrecognized checker source")
        path = (src.parent / aliases[row]).resolve()
        require(
            path.is_relative_to((LEAN / "LambdaSigil").resolve())
            or path == (src.parent / "formal_projection.rs").resolve()
            or path
            in {
                Path("crates/sigil-formal-bridge", file).resolve()
                for file in ["build.rs", "native/bridge.c", "src/lib.rs"]
            },
            "unexpected checker source",
        )
        data = path.read_bytes()
        digest.update(struct.pack("<Q", len(data)))
        digest.update(data)
    return digest.hexdigest()


def counts(wire):
    """Recount the fixed pilot nodes using the production v9 tag numbers."""
    require(wire[:8] == b"CSIR\x09\0\0\0" and len(wire) >= 12, "CSIR header")
    total = int.from_bytes(wire[8:12], "little")
    require(len(wire) == 12 + total * 32, "CSIR count")
    rows = list(struct.iter_unpack("<B19xI8x", wire[12:]))
    tags = Counter(tag for tag, _ in rows)
    ops = Counter(op for tag, op in rows if tag == 37)
    require(
        tags[34] == tags[44] == tags[48] == 1
        and not (set(ops) - {0, 2, 3, 4, 5, 17, 28}),
        "unexpected pilot instructions",
    )
    return (
        tags[34],
        total,
        sum(tags[tag] for tag in [1, 2, 7, *range(13, 30), 32, 40, 42, 43]),
        sum(tags[tag] for tag in (0, 4, 9, 10, 39, 41)),
        sum(tags[tag] for tag in (2, 12, 18)),
        sum(tags[tag] for tag in (3, 5, 11, 41)) + sum(ops[op] for op in (3, 5, 17)),
    ), tags[36]


def certificate(parts, engine):
    """Independent byte reconstruction for these three grantless single-file tools."""

    def fingerprint(data):
        return dict(
            algorithm="sha2-256", bytes=len(data), hash=hashlib.sha256(data).hexdigest()
        )

    def sized(data):
        return struct.pack("<I", len(data)) + data

    wire = parts[9]
    metrics, blocks = counts(wire)
    pin = checker_identity()
    lean = (LEAN / "lean-toolchain").read_text().strip()
    csir = hashlib.sha256(wire).hexdigest()
    info = parts[10]
    require(
        info
        and info[0] in (0, 1, 2)
        and metrics[4] == 0
        and info[-8:] == struct.pack("<Q", 128 if blocks == 1 else 136)
        and info[1:-8]
        == sized(engine)
        + sized(lean.encode())
        + sized(pin.encode())
        + sized(csir.encode())
        + struct.pack("<6Q", *metrics),
        "security section disagrees with CSIR",
    )
    require(parts[1] == b"pilot.sigil" and parts[12] and not parts[13], "pilot entry")
    fields = (
        "functions",
        "nodes",
        "capabilities",
        "flows",
        "releases",
        "ct_operations",
    )
    version = tomllib.loads(Path("crates/sigil-compiler/Cargo.toml").read_text())[
        "package"
    ]["version"]
    record = dict(
        schema_version=9,
        compiler_version=version,
        source_name="pilot.sigil",
        source_fingerprint=fingerprint(b"\0" + parts[1] + b"\0" + parts[2]),
        wasm_inner_fingerprint=fingerprint(parts[12]),
        wasm_outer_fingerprint=None,
        primary_module="tool",
        module_names=["tool"],
        capability=dict(
            verified_functions=1,
            checked_blocks=blocks,
            checked_sites=0,
            z3_rlimit_consumed=None,
            z3_cache_hits=0,
            z3_cache_misses=0,
            solver_verified=True,
        ),
        ownership=dict(verified_functions=1, move_sites=0, linear_values_checked=0),
        formal=dict(
            model_version=9,
            lean_toolchain=lean,
            checker_source_fingerprint=pin,
            csir_fingerprint=csir,
            **{"checked_" + k: v for k, v in zip(fields, metrics, strict=True)},
        ),
        effects_required=["Alloc"] if info[0] == 2 else [],
    )
    return json.dumps(record, separators=(",", ":")).encode()
