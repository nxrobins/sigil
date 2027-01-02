"""Bind a closed local SIGIL package to the guest proved in the offline checker.

No path, compiler option or certificate supplied by a document is evaluated.
A selection is copied privately, locked by SIGIL, checked as a package and
cross-checked as a project. The guest capture must agree on CSIR and Wasm.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import binary
import contract as c

CLI = c.ROOT / "target/release/sigil"
LOCK = "sigil-package.lock.json"
MANIFEST = "sigil-package.json"
PROFILE = "ephemeral"
ENTRY = "tool__tool_main"
OBSERVER = c.ROOT / "target/release/sigil-broad-capture"
FAILURES = (
    KeyError,
    IndexError,
    TypeError,
    AttributeError,
    OSError,
    ValueError,
    subprocess.SubprocessError,
    OverflowError,
    RecursionError,
)


def decode(raw):
    # The core contracts exclude booleans and long strings. Package documents
    # contain compiler manifests and source strings, so use a separate grammar.
    def unique(pairs):
        result = dict(pairs)
        c.need(len(result) == len(pairs), "duplicate package key")
        return result

    def visit(obj, depth, count):
        count[0] -= 1
        c.need(depth <= 24 and count[0] >= 0, "package structure limit")
        if type(obj) is dict:
            for key, item in obj.items():
                visit(key, depth + 1, count)
                visit(item, depth + 1, count)
        elif type(obj) is list:
            for item in obj:
                visit(item, depth + 1, count)
        elif type(obj) is str:
            c.need(obj.isascii() and "\0" not in obj, "package character set")
        else:
            c.need(type(obj) in (bool, int), "package JSON value")

    c.need(0 < len(raw) <= c.LIMIT, "package file size")
    try:
        doc = json.loads(raw.decode("ascii"), object_pairs_hook=unique)
    except (ValueError, RecursionError) as exc:
        raise c.Refused("malformed package") from exc
    visit(doc, 0, [4096])
    return doc


def load(path):
    return decode(c.read(path))


def tag(raw):
    return "sha256:" + c.sha(raw)


def frames(*values):
    out = bytearray()
    for value in values:
        raw = value.encode("ascii") if isinstance(value, str) else value
        out.extend(len(raw).to_bytes(8, "big"))
        out.extend(raw)
    return bytes(out)


def identity(m):
    ns, name = m["namespace"], m["name"]
    for part in (ns, name):
        c.need(
            type(part) is str and re.fullmatch("[a-z][a-z0-9_-]{1,63}", part),
            "package identity",
        )
    return ns + "/" + name


def content(node):
    """The compiler's V1 content framing on canonical source files."""
    m = node["manifest"]
    data = b"SIGIL-PACKAGE-CONTENT\0V1\0" + frames(
        identity(m), m["version"], c.canonical(m)
    )
    for module, src in sorted(node["sources"].items()):
        data += frames(module, f"src/{module}.sigil", src)
    return tag(data)


def selections(doc):
    c.need(type(doc["version"]) is int and doc["version"] == 1, "package format")
    rows = doc["nodes"]
    c.need(type(rows) is list and 1 <= len(rows) <= 8, "package count")
    selected = {}
    modules = set()
    for row in rows:
        c.exact(row, ("manifest", "sources"))
        m, files = row["manifest"], row["sources"]
        c.need(type(m) is dict and type(files) is dict, "package fields")
        ident = identity(m)
        c.need(ident not in selected, "duplicate dependency")
        c.need(m["modules"] == sorted(files) and files, "package modules")
        declared = m["declared"]
        c.need(
            declared["rings"] == ["inner"]
            and declared["effects"] in ([], ["Alloc"])
            and declared["trusted_surface"]
            == declared["host_imports"]
            == declared["grant_categories"]
            == [],
            "package declarations",
        )
        c.need(
            m["features"] == {"available": {}, "default": []}
            and m["compiler"].get("features", []) == [],
            "package features",
        )
        for dep in m["dependencies"]:
            c.need(
                dep["source"] == "workspace"
                and dep["optional"] is False
                and dep["features"] == []
                and dep["default_features"] is False,
                "dependency profile",
            )
        for module, src in files.items():
            c.need(
                re.fullmatch("[a-z_][a-z_0-9]{0,62}", module) and module not in modules,
                "package module identity",
            )
            c.need(
                type(src) is str
                and src.endswith("\n")
                and "\r" not in src
                and not re.search(r"[ \t]\n", src),
                "canonical package source",
            )
            c.need(
                not re.search(r"\b(SecretCT|Secret|Internal|declassify)\b", src),
                "non-public module",
            )
            modules.add(module)
        selected[ident] = row
    c.need(
        len(modules) <= 16 and "tool" in selected[doc["root"]]["sources"],
        "root tool required",
    )
    return selected


def command(folder, op, *args):
    with tempfile.TemporaryFile() as out:
        proc = subprocess.run(
            [CLI, op, *args, "--json"],
            cwd=folder,
            env={**os.environ, "SIGIL_Z3_CACHE_VERIFY": "always"},
            stdin=subprocess.DEVNULL,
            stdout=out,
            stderr=subprocess.DEVNULL,
            timeout=45,
        )
        out.seek(0)
        raw = out.read(c.LIMIT + 1)
    c.need(
        proc.returncode == 0 and 0 < len(raw) <= c.LIMIT,
        "ordinary package refusal at " + op,
    )
    result = json.loads(raw)
    c.need(
        result["status"] == "ok"
        and result["command"] == op
        and result["schema_version"] == 2,
        "package envelope",
    )
    return result["data"]


def snapshot(folder):
    image = {}
    for path in folder.rglob("*"):
        c.need(not path.is_symlink(), "unexpected package link")
        if not path.is_dir():
            image[path.relative_to(folder)] = c.sha(c.read(path))
    return image


def stage(folder, doc):
    selected = selections(doc)
    locations, dependencies = {}, []
    for index, (ident, row) in enumerate(selected.items()):
        name = "app" if ident == doc["root"] else f"{index:02}-dep"
        locations[ident] = name
        if name != "app":
            dependencies.extend(["--dependency", f"{ident}={name}"])
        base = folder / name
        (base / "src").mkdir(parents=True)
        manifest = base / MANIFEST
        manifest.write_bytes(c.canonical(row["manifest"]))
        manifest.chmod(0o400)
        for module, src in row["sources"].items():
            path = base / "src" / f"{module}.sigil"
            path.write_bytes(src.encode("ascii"))
            path.chmod(0o400)
    command(folder, "package-lock", "--root", "app", *dependencies)
    lock = load(folder / "app" / LOCK)
    c.need(
        lock["root"] == doc["root"]
        and lock["resolver"] == {"contract": "sigil-resolver-v1", "offline": True},
        "package resolver",
    )
    order = [node["package"] for node in lock["nodes"]]
    c.need(
        order == list(selected),
        "unused or missing dependency",
    )
    paths, texts, rows = [], [], []
    for entry in lock["nodes"]:
        ident = entry["package"]
        row = selected[ident]
        m = row["manifest"]
        c.need(
            entry["content_hash"] == content(row)
            and entry["manifest_hash"] == tag(c.canonical(m))
            and entry["modules"] == m["modules"]
            and entry["features"] == []
            and entry["version"] == m["version"],
            "package node identity",
        )
        for module, src in sorted(row["sources"].items()):
            rel = f"src/{module}.sigil"
            paths.append(locations[ident] + "/" + rel)
            texts.append(src)
            rows.append(frames(ident, module, ident + "/" + rel, src))
    return (
        lock,
        paths,
        "".join(texts).encode("ascii"),
        b"SIGIL-PACKAGE-SOURCES\0V1\0" + b"".join(rows),
    )


def lock(doc):
    """Prepare an explicit proposal. Verification never accepts an unlocked input."""
    try:
        doc = decode(c.canonical(doc))
        c.exact(doc, ("version", "root", "nodes"))
        with tempfile.TemporaryDirectory() as tmp:
            fresh, *_ = stage(Path(tmp), doc)
        return decode(c.canonical(dict(doc, lock=fresh)))
    except c.Refused:
        raise
    except FAILURES as exc:
        raise c.Refused("cannot lock package") from exc


def graph(nodes):
    return b"SIGIL-PACKAGE-GRAPH\0V1\0" + b"".join(
        frames(
            n["package"],
            n["version"],
            n["source"]["kind"],
            n["source"]["locator"],
            n["manifest_hash"],
            n["content_hash"],
            c.canonical(n["features"]),
            c.canonical(n["modules"]),
            c.canonical(n["dependencies"]),
        )
        for n in nodes
    )


def verify_files(folder, cert, source_set, wasm):
    evidence = folder / "evidence"
    manifest = json.loads(c.read(evidence / "evidence-manifest.json"))
    c.need(
        manifest["admission"] == "not_evaluated"
        and manifest["proof_tier"] == "solver_verified"
        and manifest["schema_version"] == "sigil-package-evidence-v1",
        "package evidence profile",
    )
    # Reconstruct the exact lock, source set, public interface and artifact.
    hashes = {
        LOCK: "lockfile_hash",
        "source-set.preimage": "composed_source_framing_hash",
        "public-api.preimage": "public_api_hash",
        "compiler-artifact.preimage": "artifact_identity_hash",
        "package-graph.preimage": "package_graph_hash",
    }
    c.exact(manifest["files"], [*hashes, "inner.wasm", "certificate.json"])
    files = {k: c.read(evidence / k) for k in manifest["files"]}
    for name, raw in files.items():
        c.need(
            manifest["files"][name] == {"bytes": len(raw), "sha256": tag(raw)},
            "package evidence digest",
        )
        if name in hashes:
            c.need(tag(raw) == cert[hashes[name]], "package certificate digest")
    c.need(
        c.canonical(json.loads(files["certificate.json"])) == c.canonical(cert)
        and files["inner.wasm"] == wasm
        and files[LOCK] == c.read(folder / "app" / LOCK)
        and files["package-graph.preimage"] == graph(cert["packages"])
        and files["source-set.preimage"] == source_set
        and files["public-api.preimage"]
        == b"SIGIL-PACKAGE-PUBLIC-API\0V1\0" + frames(c.canonical(cert["public_api"]))
        and files["compiler-artifact.preimage"]
        == b"SIGIL-PACKAGE-ARTIFACT\0V1\0"
        + frames(
            cert["package_graph_hash"],
            cert["composed_source_framing_hash"],
            cert["compiler_identity_hash"],
            cert["proof_tier"],
            cert["public_api_hash"],
            cert["runtime_version"],
            wasm,
            b"outer-absent",
        ),
        "package evidence mismatch",
    )
    return c.sha(c.canonical(manifest))


def stamp(folder, doc):
    c.exact(doc, ("version", "root", "nodes", "lock"))
    fresh, paths, src, source_set = stage(folder, doc)
    c.need(c.canonical(doc["lock"]) == c.canonical(fresh), "stale package lock")
    before = snapshot(folder)
    for path in before:
        (folder / path).chmod(0o400)
    pkg = command(
        folder,
        "check",
        "--package",
        "app",
        "--host-profile",
        PROFILE,
        "--emit-wasm",
        "pkg.wasm",
    )
    command(
        folder,
        "package-evidence",
        "--root",
        "app",
        "--output-dir",
        "evidence",
        "--host-profile",
        PROFILE,
    )
    project = command(
        folder,
        "check",
        *paths,
        "--entry",
        "tool",
        "--host-profile",
        PROFILE,
        "--emit-wasm",
        "project.wasm",
    )
    after = snapshot(folder)
    staged = {k.parts[0] for k in before}
    c.need(
        before == {k: v for k, v in after.items() if k.parts[0] in staged},
        "staged source changed",
    )
    wasm = c.read(folder / "pkg.wasm")
    cert = pkg["certificate"]
    base = cert["base_certificate"]
    ordinary = project["certificate"]
    formal = base["formal"]
    c.need(
        cert["schema_version"] == "2"
        and pkg["package_root"] == "app"
        and pkg["root_package"] == cert["root_package"]
        and pkg["source_framing_hash"] == cert["composed_source_framing_hash"]
        and pkg["package_graph_hash"] == cert["package_graph_hash"]
        and cert["extension"] == "package-graph-v1"
        and cert["resolver_contract"] == "sigil-resolver-v1"
        and cert["package_protocol"] == "sigil-package-v1"
        and cert["solver_verified"] is True
        and cert["proof_tier"] == "solver_verified"
        and cert["authentication"]
        == {"status": "unsigned_local", "subject": None, "envelope_ref": None}
        and cert["root_package"] == doc["root"]
        and cert["package_graph_hash"] == fresh["graph_hash"]
        and cert["stdlib_hash"] == fresh["stdlib_hash"]
        and cert["root_manifest_hash"] == fresh["root_manifest_hash"]
        and not cert["ambient_stdlib"]["modules"],
        "package solver profile",
    )
    c.need(len(cert["packages"]) == len(fresh["nodes"]), "package closure length")
    for node, pin in zip(cert["packages"], fresh["nodes"], strict=True):
        facts = node["derived"]
        c.need(
            {k: v for k, v in node.items() if k != "derived"}
            == {k: v for k, v in pin.items() if k != "yanked_observed"}
            and pin["yanked_observed"] is False
            and facts["host_imports"]
            == facts["grant_categories"]
            == facts["trusted_surface"]
            == facts["ambient_imports"]
            == []
            and facts["rings"] == ["inner"]
            and facts["effects"] in ([], ["Alloc"])
            and set(facts["package_imports"]) == set(pin["dependencies"]),
            "package closure or authority",
        )
    c.need(
        project["solver_verified"] is True
        and project["entry_caps"] == []
        and project["source_name"] == ordinary["source_name"] == "app/src/tool.sigil"
        and pkg["wasm_outer_bytes"] is project["wasm_outer_bytes"] is None
        and pkg["wasm_inner_bytes"] == project["wasm_inner_bytes"] == len(wasm)
        and cert["compiler_version"]
        == base["compiler_version"]
        == ordinary["compiler_version"]
        and base["capability"]["solver_verified"]
        is ordinary["capability"]["solver_verified"]
        is True
        and base["schema_version"]
        == ordinary["schema_version"]
        == formal["model_version"]
        == 9
        and formal["checked_releases"] == 0
        and ordinary["formal"] == formal
        and ordinary["module_names"] == base["module_names"] == cert["modules"]
        and ordinary["ownership"] == base["ownership"]
        and ordinary["effects_required"] == base["effects_required"]
        and base["effects_required"] in ([], ["Alloc"])
        and ordinary["wasm_outer_fingerprint"] is base["wasm_outer_fingerprint"] is None
        and ordinary["wasm_inner_fingerprint"]
        == base["wasm_inner_fingerprint"]
        == {"algorithm": "sha2-256", "hash": c.sha(wasm), "bytes": len(wasm)}
        and c.read(folder / "project.wasm") == wasm,
        "project and package disagree",
    )
    entries = [
        a
        for a in cert["public_api"]
        if a["module"] == "tool" and a["name"] == "tool_main"
    ]
    c.need(
        len(entries) == 1
        and entries[0]["kind"] == "function"
        and entries[0]["wasm_export"] == ENTRY
        and re.fullmatch(
            r"fn tool_main\([a-zA-Z_0-9]+:i64@Public,[a-zA-Z_0-9]+:i64@Public\)->i64@Public!\{(?:Alloc)?\}",
            entries[0]["signature"],
        ),
        "package entry ABI",
    )
    return src, dict(
        format="local-package-v1",
        authority=False,
        document=c.sha(c.canonical(doc)),
        source=c.sha(src),
        root=doc["root"],
        entry=ENTRY,
        modules=cert["modules"],
        edges=[
            [node["package"], node["modules"], node["derived"]["package_imports"]]
            for node in cert["packages"]
        ],
        exports=sorted(a["wasm_export"] for a in cert["public_api"]),
        effects=base["effects_required"],
        artifact=cert["artifact_identity_hash"],
        graph=cert["package_graph_hash"],
        lock=cert["lockfile_hash"],
        compiler=cert["compiler_identity_hash"],
        stdlib=cert["stdlib_hash"],
        api=cert["public_api_hash"],
        sources=cert["composed_source_framing_hash"],
        security=formal["checker_source_fingerprint"],
        csir=formal["csir_fingerprint"],
        lean=formal["lean_toolchain"],
        inner=c.sha(wasm),
        fuel_budget=project["fuel_budget"],
        evidence=verify_files(folder, cert, source_set, wasm),
    )


def check(document):
    # Always derive a private working tree from the complete reviewed input.
    try:
        with tempfile.TemporaryDirectory() as tmp:
            return stamp(Path(tmp), decode(c.canonical(document)))
    except c.Refused:
        raise
    except FAILURES as exc:
        raise c.Refused("incomplete package or unavailable checker") from exc


def imports(binding, interfaces):
    # The package compiler derives owners by final path component. This
    # profile also requires every qualified namespace to match the owner.
    edges = binding["edges"]
    owners = {m: name for name, modules, _ in edges for m in modules}
    actual = {name: set() for name, _, _ in edges}
    c.need(
        sorted(owners) == sorted(i["name"] for i in interfaces)
        and owners["tool"] == binding["root"],
        "package module owners",
    )
    for interface in interfaces:
        owner = owners[interface["name"]]
        for path, _ in interface["uses"]:
            target = path.split("::")[-1]
            name = owners[target]
            c.need(
                path == name.split("/")[0] + "::" + target, "package import namespace"
            )
            if name != owner:
                actual[owner].add(name)
    c.need(
        all(sorted(actual[name]) == deps for name, _, deps in edges), "package imports"
    )


def compare(binding, capture):
    imports(binding, capture["interfaces"])
    w = capture["wasm"]
    idx = binary.check(capture, ENTRY)
    func = w["functions"][idx - len(w["imports"])]
    c.need(
        binding["authority"] is False
        and capture["outer"] is None
        and binding["entry"] == ENTRY
        and capture["source"] == binding["source"]
        and capture["modules"] == binding["modules"]
        and capture["effects"] == binding["effects"]
        and c.sha(bytes.fromhex(capture["csir"])) == binding["csir"]
        and capture["checker"] == binding["security"]
        and capture["lean"] == binding["lean"]
        and c.sha(bytes.fromhex(capture["inner"])) == binding["inner"]
        and capture["fuel_budget"] == binding["fuel_budget"]
        and w["types"][func["type"]] == [["i64", "i64"], ["i64"]]
        and sorted(name for name, kind, _ in w["exports"] if kind == "func")
        == binding["exports"],
        "package and guest disagree",
    )


def match(binding, capture):
    """Require agreement with the independently captured subject before proof."""
    try:
        compare(binding, capture)
    except c.Refused:
        raise
    except FAILURES as exc:
        raise c.Refused("incomplete package capture") from exc


def observe(source):
    with tempfile.TemporaryFile() as out:
        subprocess.run(
            [OBSERVER],
            cwd=c.ROOT,
            env={**os.environ, "SIGIL_Z3_CACHE_VERIFY": "always"},
            input=source,
            stdout=out,
            stderr=subprocess.DEVNULL,
            check=True,
            timeout=45,
        )
        out.seek(0)
        data = out.read(8 * 1024 * 1024 + 1)
    c.need(len(data) <= 8 * 1024 * 1024, "oversized package capture")
    return json.loads(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("lock", "check"))
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    doc = load(args.input)
    if args.action == "lock":
        value = lock(doc)
    else:
        source, value = check(doc)
        match(value, observe(source))
    print(c.canonical(value).decode())


if __name__ == "__main__":
    try:
        main()
    except c.Refused as exc:
        raise SystemExit(str(exc)) from None
    except FAILURES:
        raise SystemExit("package not verified") from None
