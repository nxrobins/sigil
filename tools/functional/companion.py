"""Reconstruct the pilot's immutable build inputs and Public companion v1."""

import hashlib
import re
import struct
from pathlib import Path

import raw_claims
from baseline import require
from supervisor import bounded

PILOT = Path("crates/sigil-runtime/src/ephemeral/pilot")
MATERIALS = PILOT / "materials.rs"
EVIDENCE = ("Subjects.lean", "axioms.log", "dependencies.json", "subjects.log")


def proof_files():
    lean = Path("proofs/lean")
    return sorted(
        [
            *(lean / "Functional").rglob("*.lean"),
            *raw_claims.sources(),
            lean / "lean-toolchain",
            lean / "lakefile.toml",
            lean / "lake-manifest.json",
            Path("docs/formal/functional/spectec.json"),
            Path("docs/formal/functional/host-v1.hex"),
            Path("crates/sigil-compiler/src/functional/engine-v1.toml"),
            PILOT / "catalogue.rs",
            *(
                p
                for p in Path("tools/functional").glob("*.py")
                if p.name != "freeze.py"
            ),
        ]
    )


def host_files():
    crates = Path("crates")
    runtime = crates / "sigil-runtime"
    bridge = crates / "sigil-formal-bridge"
    return sorted(
        [
            Path("Cargo.lock"),
            Path("Cargo.toml"),
            runtime / "Cargo.toml",
            *(p for p in (runtime / "src").rglob("*.rs") if p != MATERIALS),
            *(
                path
                for name in ("sigil-cli", "sigil-mcp", "sigil-serve")
                for path in [
                    crates / name / "Cargo.toml",
                    *(crates / name / "src").rglob("*.rs"),
                ]
            ),
            bridge / "Cargo.toml",
            bridge / "build.rs",
            bridge / "native/bridge.c",
            *(bridge / "src").rglob("*.rs"),
            *Path("stdlib").rglob("*.sigil"),
        ]
    )


def tree(kind, paths, root=Path()):
    digest = hashlib.sha256(f"SIGIL-FCP/{kind}/v1\0".encode())
    require(paths and list(paths) == sorted(set(paths)), "noncanonical inputs")
    for path in paths:
        label = str(path).encode("ascii")
        require(re.fullmatch(rb"[a-zA-Z0-9_./-]+", label), "bad input label")
        digest.update(struct.pack(">I", len(label)))
        digest.update(label)
        data = bounded(root / path) if kind == "kernel" else (root / path).read_bytes()
        digest.update(hashlib.sha256(data).digest())
    return digest.digest()


def materials(out):
    """Only a successful clean replay can validate the checked-in pins."""
    proof = proof_files()
    lines = [
        "//! Generated proof inputs and record pins checked by endpoint.py.",
        "//! Changes require a fresh independent replay and review.",
        "",
        "use super::{Files, Hash};",
    ]
    for name, paths in [("PROOF_FILES", proof), ("HOST_FILES", host_files())]:
        lines.extend(
            ["", "#[rustfmt::skip]", f"pub(super) const {name}: Files = sources!("]
        )
        lines.extend(f'    "{path}",' for path in paths)
        lines.append(");")
    for name, digest in [
        ("EXPECTED_PROOF", tree("proof", proof)),
        ("KERNEL_EVIDENCE", tree("kernel", EVIDENCE, out)),
    ]:
        encoded = "".join(f"\\x{byte:02x}" for byte in digest)
        lines.extend(
            ["", "#[rustfmt::skip]", f'pub(super) const {name}: Hash = *b"{encoded}";']
        )
    lines.extend(
        [
            "",
            '#[cfg(any(target_os = "linux", target_os = "macos"))]',
            "#[rustfmt::skip]",
            "pub(super) const BOUND_RECORDS: [Hash; 3] = [",
        ]
    )
    for name in ("echo", "line", "advance"):
        digest = hashlib.sha256(bounded(out / f"{name}.bundle", 4 << 20)).digest()
        encoded = "".join(f"\\x{byte:02x}" for byte in digest)
        lines.append(f'    *b"{encoded}",')
    lines.append("];")
    return ("\n".join(lines) + "\n").encode()


def check_materials(out):
    generated = materials(out)
    (out / "materials.rs").write_bytes(generated)
    require(generated == MATERIALS.read_bytes(), "unreviewed pilot proof materials")


def header(name):
    # Replay uses a fixed operator generation, both contract choices, the
    # entire Public input domain and all sufficient budgets up to u64::MAX.
    require(name in ("echo", "line", "advance"), "unknown pilot contract")
    contract = 1 if name == "echo" else 2
    return b"SIGIL-FCP\x01" + struct.pack(">BQHQ", contract, 1, 4096, 2**64 - 1)


def expected(out, name, compiler, runtime_flags):
    require(re.fullmatch(r"sha256:[0-9a-f]{64}", compiler), "compiler identity")
    require(runtime_flags == b"\0\0", "unexpected runtime options")
    return b"".join(
        [
            header(name),
            hashlib.sha256(bounded(out / f"{name}.bundle", 4 << 20)).digest(),
            hashlib.sha256(
                b"SIGIL-FCP/compiler/v1\0default-options\0" + compiler.encode()
            ).digest(),
            hashlib.sha256(
                b"SIGIL-FCP/runtime/v1\0" + runtime_flags + tree("host", host_files())
            ).digest(),
            tree("proof", proof_files()),
            tree("kernel", EVIDENCE, out),
        ]
    )


def verify(out, records, compiler):
    require(
        bounded(out / "materials.rs") == materials(out) == MATERIALS.read_bytes(),
        "changed proof witness or inputs",
    )
    names = ("echo", "line", "advance")
    require(records.keys() == {f"{n}.fcp" for n in names}, "companion inventory")
    for name in names:
        path = out / f"{name}.fcp"
        data = bounded(path, 189)
        require(len(data) == 189, "companion size")
        require(
            data == expected(out, name, compiler, b"\0\0")
            and hashlib.sha256(data).hexdigest() == records[path.name],
            "changed companion",
        )
