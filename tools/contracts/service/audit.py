"""Lean replay for fixed developer tests. Never load a proof path from CLI input."""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "broad"))
from prove import c, derive  # noqa: E402

LEAN = c.ROOT / "proofs/lean"
FLAGS = ["-t0", "-j1", "-M1536", "-DmaxHeartbeats=800000", "-DwarningAsError=true"]
PINS = {
    "m6-hosts": "419aeee36abf9ea08bed79b96084f7897986748c7a0b8380bc7b7e40d2053e45",
    "m7-actors": "081b353d4df6d09a86cb48c8d3292878dd856b74d44c791d69ad971ed8e8ad36",
}
STREAM = ("Core", "Read", "Replay")
ACTORS = ("Core", "actor/Actors", "actor/Bridge", "actor/Examples", "actor/Controls")
STORE = ("storage/Storage",)
EXAMPLE = ("Core", "Read", *STORE, "example/Shard", "example/Copy")


def names(namespace, symbols):
    return [namespace + "." + s for s in symbols.split()]


CORE_ROOTS = names(
    "Service",
    "append split unique substitute prefixes compose decompose implements progress replay_iff combine_refines product_safe script_trace safe_bind",
)
READ_ROOTS = names(
    "ServiceRead",
    "checked refines safety denial retained complete progress resumed drain_stop eventual",
)
REPLAY_ROOTS = CORE_ROOTS + READ_ROOTS + names("ServiceRead", "verifies_iff integrity")


def lean(args, data=b"", cwd=LEAN):
    env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ}
    if cwd != LEAN:
        env["LEAN_PATH"] = str(cwd)
    with tempfile.TemporaryFile() as out:
        result = subprocess.run(
            ["lean", *args],
            cwd=cwd,
            env=env,
            input=data,
            stdout=out,
            stderr=subprocess.STDOUT,
            timeout=45,
        )
        out.seek(0)
        raw = out.read(c.LIMIT + 1)
    c.need(result.returncode == 0 and len(raw) <= c.LIMIT, "Lean replay failed")
    return raw.decode()


def revision(cwd):
    c.need(lean(["--githash"], cwd=cwd).strip() == derive.REVISION, "Lean revision")


def source(files, before=b"import Std\n"):
    return (
        before
        + b"\n"
        + b"\n".join(
            c.read(HERE / (name + ".lean.in")).removeprefix(b"import Std\n")
            for name in files
        )
        + b"\n"
    )


def check(statement, expected, cwd=LEAN):
    c.need(0 < len(statement) <= derive.LIMIT, "proof size")
    revision(cwd)
    lines = lean(["--stdin", *FLAGS], statement, cwd).splitlines()
    c.need(
        len(lines) == len(expected) > 0 and len(set(expected)) == len(expected),
        "proof roots",
    )
    roots = {}
    for name, line in zip(expected, lines, strict=False):
        report = re.fullmatch(
            r"'([a-zA-Z_0-9.]+)' (?:does not depend on any axioms|depends on axioms: \[([a-zA-Z., ]+)\])",
            line,
        )
        c.need(report and report[1] == name, "unexpected Lean output")
        used = report[2].split(", ") if report[2] else []
        c.need(
            set(used) <= {"propext", "Classical.choice", "Quot.sound"},
            "unexpected axiom",
        )
        roots[name] = used
    return dict(sha256=c.sha(statement), size=len(statement), roots=roots)


def component(folder, stem, entry):
    """Regenerate the reviewed guest and require the identical checked statement."""
    args = [
        sys.executable,
        "-ISB",
        HERE.parent / "broad/component/check.py",
        *(
            folder / (stem + "." + suffix)
            for suffix in ("source", "contract.json", "hints.json", "review.json")
        ),
        "--entry",
        entry,
    ]

    def output(mode):
        return subprocess.check_output([*args, mode], cwd=c.ROOT, timeout=180)

    proof = json.loads(output("--emit"))["payload"]
    statement = output("--statement")
    c.need(
        proof["authority"] is False and proof["proof"] == c.sha(statement),
        "guest mismatch",
    )
    return statement


def legacy(statement, expected):
    """Rebuild just the imported M6/M7 closure, using the two original inventories."""
    sources = {}
    for manifest, digest in PINS.items():
        raw = (LEAN / (manifest + ".json")).read_bytes()
        c.need(c.sha(raw) == digest, "inventory")
        for name, pin in json.loads(raw)["inputs"].items():
            if manifest == "m6-hosts" and not name.startswith("proofs/lean/"):
                continue
            rel = name.removeprefix("proofs/lean/")
            c.need(sources.setdefault(rel, pin) == pin, "inconsistent module")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)

        def copy(name):
            data = (LEAN / name).read_bytes()
            c.need(c.sha(data) == sources[name], "module")
            (work / name).parent.mkdir(exist_ok=True, parents=True)
            (work / name).write_bytes(data)
            return data

        copy("lean-toolchain")
        revision(work)
        built = set()

        def build(data):
            for module in re.findall(rb"^import ([A-Za-z0-9_.]+)$", data, re.M):
                if module in built or module in (b"Std", b"Lean", b"Init"):
                    continue
                name = module.decode().replace(".", "/") + ".lean"
                build(copy(name))
                c.need(
                    lean(
                        [
                            *FLAGS,
                            "-s65536",
                            "-o",
                            Path(name).with_suffix(".olean"),
                            name,
                        ],
                        cwd=work,
                    )
                    == "",
                    "module output",
                )
                built.add(module)

        build(statement)
        return check(statement, expected, work)
