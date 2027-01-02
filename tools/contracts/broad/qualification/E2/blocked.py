"""Exercise retained limitations, ordinary controls and the rotation lemma offline."""

import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
BROAD = HERE.parent
ROOT = BROAD.parents[2]
CLI = ROOT / "target/release/sigil"
sys.path.insert(0, str(ROOT / "tools/functional"))
from pilot import invoke  # noqa: E402

sys.path.insert(0, str(BROAD))
import binary  # noqa: E402
import logic  # noqa: E402
import machine  # noqa: E402
import packages  # noqa: E402
import prove  # noqa: E402
import reference  # noqa: E402

ENTRY = "tool__tool_main"
FROZEN = json.loads((HERE / "freeze.json").read_bytes())


def check(cond, message):
    if not cond:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def packet(label):
    raw = (HERE / (label + ".json")).read_bytes()
    pins = (BROAD.parent / "qualification.sha256").read_bytes()
    check(sha(pins) == FROZEN["manifest"], "commitment changed")
    check(
        pins.decode().splitlines().count(f"{sha(raw)}  {label}.json") == 1,
        "task changed",
    )
    check(set(prove.FILES) == set(FROZEN["files"]), "checker file set")
    for name, digest in FROZEN["files"].items():
        check(sha((BROAD.parent / name).read_bytes()) == digest, "checker changed")
    # Only the data examples are consumed. Never evaluate the embedded text.
    doc = json.loads(raw)
    check(doc["id"] == label, "challenge identity")
    return doc["examples"]


class Trials:
    def __init__(self, label, scratch):
        self.folder = HERE / label
        self.scratch = scratch
        self.subjects = {}
        self.pairs = 0
        self.outcomes = {}

    def prepare(self, stem):
        src = self.folder / (stem + ".source")
        if stem not in self.subjects:
            cert = self.scratch / (src.stem + ".json")
            report = invoke(CLI, "check", src, cert)
            identity = report["certificate"]
            check(report["solver_verified"] is True, "solver")
            check(identity["capability"]["solver_verified"] is True, "capabilities")
            check(identity["formal"]["model_version"] == 9, "security model")
            check(identity["formal"]["checked_releases"] == 0, "releases")
            check(report["entry_caps"] in (None, []), "entry grants")
            check(identity["effects_required"] in ([], ["Alloc"]), "extra effects")
            obs = packages.observe(src.read_bytes())
            raw = bytes.fromhex(obs["inner"])
            check(identity["wasm_inner_fingerprint"]["hash"] == sha(raw), "guest")
            check(
                identity["formal"]["csir_fingerprint"]
                == sha(bytes.fromhex(obs["csir"])),
                "v9 identity",
            )
            self.subjects[stem] = (src, cert, obs, binary.check(obs, ENTRY))
        return self.subjects[stem]

    def run(self, stem, raw, expected, fuel=None):
        src, cert, _, _ = self.prepare(stem)
        cmd = (CLI, "forge", src, cert, "--input-hex", raw.hex(), "--fuel")
        result = invoke(*cmd, str(fuel if fuel is not None else 100000))
        check(result["entry_caps"] == [], "grants")
        check(
            result["output_hex"] == expected.hex(),
            (stem, raw[:20].hex(), result["output_hex"][:40]),
        )
        used = result["fuel_consumed"]
        check(used > 0 and (fuel is None or used == fuel), (stem, fuel, used))
        invoke(*cmd, str(used - 1), error="R801")
        self.pairs += 1

    def refusal(self, stem, spec, reason, domain=None):
        src, _, _, _ = self.prepare(stem)
        path = self.folder / (spec + ".contract.json")
        if domain is not None:
            check(
                json.loads(path.read_bytes())["params"] == [["n", *domain]],
                "domain change",
            )
        cmd = [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            src,
            path,
            self.folder / (stem + ".hints.json"),
        ]
        opts = ["--entry", ENTRY]
        review = self.scratch / (src.stem + ".review.json")
        review.write_bytes(
            subprocess.check_output([*cmd, *opts, "--propose"], timeout=120)
        )
        if domain is None:
            # This refusal must occur in the proof, after successful elaboration.
            script = subprocess.check_output(
                [*cmd, review, *opts, "--statement"], timeout=120
            )
            check(b"theorem subject" in script, "missing statement")
        r = subprocess.run(
            [*cmd, review, *opts, "--emit"], capture_output=True, timeout=120
        )
        check(
            r.returncode == 1
            and not r.stdout
            and r.stderr.strip() == b"Refused: " + reason,
            r.stderr[:150],
        )
        self.outcomes[stem] = reason.decode()


def flatten(xs):
    return bytes(b for row in xs for b in row)


def sorting(trial, samples):
    seen = []
    for name in ("bucket", "insertion"):
        # Empty input is common to both domains. The complete paths have no
        # symbolic operands, unknown memory reads or residual obligations.
        _, _, obs, entry = trial.prepare(name)
        w = obs["wasm"]
        proof = logic.Theory()
        engine = machine.Machine(w, entry, proof, {}, {})
        world = machine.World(proof, w["globals"][0][2], 0)
        (end,) = engine.call(world, entry, [world.origin, 0], ())
        check(not proof.rules and end.label is None, "incomplete path")
        check(end.value == world.origin * (1 << 32), "empty output")
        seen.append(end.world.changes)
        for case in samples:
            (xs,) = case["arguments"]
            check(sorted(xs, key=lambda pair: pair[0]) == case["expected"], "reference")
            trial.run(name, flatten(xs), flatten(case["expected"]))
        for rows in (
            [(7, j) for j in range(256)],
            [(7 - (j % 8), j) for j in range(256)],
        ):
            trial.run(name, flatten(rows), flatten(sorted(rows, key=lambda x: x[0])))
    check(
        len(seen[0]) > 1
        and len(seen[1]) == 1
        and seen[0][1][0:3] == ("alloc", 1025, 68),
        "trace shape",
    )
    comparison = machine.World(logic.Theory(), 1024, 0)
    reference.compare(comparison, *seen, "different scratch effects")
    check(False in comparison.proof.rules[()], "scratch effects did not disagree")
    trial.outcomes["original_pair"] = "different ordered scratch effects at n=0"
    trial.run("wrong", bytes([2, 7, 1, 1, 2, 2]), bytes([1, 1, 2, 2, 2, 7]))
    trial.run("boundary", bytes(4), bytes(2))


def audit(script, frame, names):
    lean = subprocess.run(
        [
            "lean",
            "--stdin",
            "-t0",
            "-j1",
            "-M1536",
            "-DmaxHeartbeats=800000",
            "-DwarningAsError=true",
        ],
        input=script + frame,
        capture_output=True,
        timeout=45,
        cwd=ROOT / "proofs/lean",
    )
    check(lean.returncode == 0, lean.stdout[:250])
    for name, line in zip(names, lean.stdout.decode().splitlines(), strict=True):
        match = re.fullmatch(
            r"'" + re.escape(name) + r"' depends on axioms: \[([A-Za-z., ]+)\]", line
        )
        check(
            match
            and set(match[1].split(", "))
            <= {"propext", "Quot.sound", "Classical.choice"},
            "axioms",
        )


def bounded(trial):
    # Deliberately separate component regression. The last 4096-element
    # input remains outside this check and must still refuse above.
    folder = trial.folder
    spec = folder / "bounded.contract.json"
    full = json.loads((folder / "upper.contract.json").read_bytes())
    check(
        json.loads(spec.read_bytes()) == dict(full, params=[["n", 1, 4096]]),
        "bounded regression changed",
    )
    opts = ["--entry", ENTRY]
    for name in ("iterative", "wrong", "boundary", "recursive"):
        stem = "recursive" if name == "recursive" else "iterative"
        cmd = [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            folder / (name + ".source"),
            spec,
            folder / (stem + ".hints.json"),
        ]
        review = folder / "bounded.review.json"
        if name != "iterative":
            review = trial.scratch / (name + ".bounded.json")
            review.write_bytes(
                subprocess.check_output([*cmd, *opts, "--propose"], timeout=120)
            )
            result = subprocess.run(
                [*cmd, review, *opts, "--emit"], capture_output=True, timeout=120
            )
            reason = (
                b"unsupported: missing loop binding"
                if name == "recursive"
                else b"unproved: path obligations"
            )
            check(
                result.returncode == 1
                and result.stderr.strip() == b"Refused: " + reason,
                result.stderr[:160],
            )
            trial.outcomes["bounded_" + name] = reason.decode()
            continue
        _, _, obs, _ = trial.prepare(name)
        wasm = trial.scratch / "bounded.wasm"
        wasm.write_bytes(bytes.fromhex(obs["inner"]))
        joined = [*cmd, review, *opts, "--wasm", wasm]
        evidence = trial.scratch / "bounded.evidence.json"
        evidence.write_bytes(subprocess.check_output([*joined, "--emit"], timeout=120))
        report = json.loads(
            subprocess.check_output([*joined, "--evidence", evidence], timeout=120)
        )
        script = subprocess.check_output([*joined, "--statement"], timeout=120)
        check(
            report["authority"] is False
            and report["scope"] == "conditional-guest-paths",
            "bounded scope",
        )
        check(
            sha(script)
            == report["proof"]
            == "d6b4678f2a5f0d6c0172a5cc480935c8b8f7c57f2a1d15291f87a26e4cd52f48",
            "bounded proof",
        )
        lemma = (folder / "upper.lean.in").read_bytes()
        check(
            sha(lemma)
            == "35284a6d7aea6ea0820c5118eb9972e178f7a9cd5a071a125b19c03f92b441ec",
            "interval lemma",
        )
        audit(script, lemma, ["Broad.subject", "Upper.shrinks", "Upper.upper_bound"])
        trial.outcomes["bounded_iterative"] = "component only, up to 4095 data bytes"


def search(trial, samples):
    for name in ("iterative", "recursive"):
        trial.refusal(name, "upper", b"unsupported: input size", (1, 4097))
        vectors = [
            (bytes(c["arguments"][0]), c["arguments"][1], c["expected"])
            for c in samples
        ]
        vectors.extend([(bytes(4096), 0, 4096), (bytes([255]) * 4096, 254, 0)])
        for xs, key, expected in vectors:
            check(sum(x <= key for x in xs) == expected, "upper bound")
            lo, hi, count = 0, len(xs), 0
            while lo < hi:
                previous = hi - lo
                mid = (lo + hi) // 2
                if xs[mid] <= key:
                    lo = mid + 1
                else:
                    hi = mid
                check(0 <= lo <= hi <= len(xs) and hi - lo < previous, "interval rank")
                count += 1
            check(lo == expected, "index")
            trial.run(name, bytes([key]) + xs, xs[:expected], 1 + 2 * count)
    trial.run("wrong", bytes([1, 1, 1, 2, 2]), b"")
    src, cert, _, _ = trial.prepare("boundary")
    # The one-element interval repeats forever. Exhaustion is the expected refusal.
    invoke(CLI, "forge", src, cert, "--input-hex", "0000", "--fuel", "64", error="R801")
    # Independently inspect the memory requirement of the recursive component.
    # The public summary checker always enters this path with a pure world.
    _, _, obs, entry = trial.prepare("recursive")
    w = obs["wasm"]
    check(entry == 10 and ["call", 9] in w["functions"][2]["code"], "target")
    proof = logic.Theory()
    engine = machine.Machine(w, entry, proof, {}, {})
    world = machine.World(proof, w["globals"][0][2], 0, pure=True)
    try:
        list(engine.call(world, 9, [world.origin + 1, 0, 0, 1], ()))
    except logic.c.Refused as error:
        check(str(error) == "memory-dependent summary", str(error))
        trial.outcomes["recursive_helper"] = str(error)
    else:
        raise ValueError("memory-dependent recursion treated as pure")
    bounded(trial)


def expression(trial, samples):
    trial.refusal("stack", "stack", b"unsupported: input size", (2, 196607))

    def encode(tree):
        if isinstance(tree, int):
            return bytes([0, tree]), tree, 1
        left, a, nl = encode(tree[0])
        right, b, nr = encode(tree[1])
        return left + right + b"\x01", max(0, a - b), nl + nr + 1

    for case in samples:
        data, value, tokens = encode(case["arguments"][0])
        check(value == case["expected"], "subtraction")
        trial.run("stack", data, bytes([value]), tokens + 3)
    tree = 0
    for _ in range(16):
        tree = [255, tree]
    data, value, tokens = encode(tree)
    trial.run("stack", data, bytes([value]), tokens + 3)
    # A full 12-level tree already exceeds the proof ABI.
    data = b"\0\x07"
    for _ in range(12):
        data = data + data + b"\x01"
    trial.run("stack", data, b"\0", 8191 + 3)
    trial.run("wrong", encode([9, 3])[0], bytes([0]))
    trial.run("boundary", encode([5, [1, 7]])[0], bytes([11]))


def rotation(trial, samples):
    trial.refusal("direct/direct", "direct/direct", b"unproved: path obligations")

    def encode(xs, lo, hi):
        return lo.to_bytes(2, "little") + hi.to_bytes(2, "little") + bytes(xs)

    vectors = [c["arguments"] for c in samples]
    vectors.extend(
        [
            (list(range(256)), a, b)
            for a, b in [(0, 256), (256, 256), (255, 256), (23, 184)]
        ]
    )
    for index, (xs, lo, hi) in enumerate(vectors):
        expected = xs[:lo] + xs[lo + 1 : hi] + xs[lo : min(hi, lo + 1)] + xs[hi:]
        if index < len(samples):
            check(expected == samples[index]["expected"], "rotation")
        data = encode(xs, lo, hi)
        trial.run("driver", data, bytes(expected), len(xs) + 1 + hi - lo)
        if lo < hi:
            trial.run("direct/direct", data, bytes(expected), hi - lo)
    xs = [8, 1, 2, 3, 9]
    trial.run("wrong", encode(xs, 1, 4), bytes([8, 3, 1, 2, 9]))
    trial.run("boundary", encode(xs, 1, 4), bytes([8, 2, 3, 1, 1]))
    script = subprocess.check_output(
        [
            sys.executable,
            "-ISB",
            BROAD / "prove.py",
            trial.folder / "driver.source",
            trial.folder / "rotation.contract.json",
            trial.folder / "driver.hints.json",
            trial.folder / "driver.review.json",
            "--entry",
            ENTRY,
            "--statement",
        ],
        timeout=120,
    )
    check(sha(script) == FROZEN["E6"]["driver"]["theorem"], "driver statement")
    frame = (trial.folder / "frame.lean.in").read_bytes()
    check(
        sha(frame)
        == "7df3beec3e09c47cbcda264139fb5e1dfa38b6bec23b5cc6a716ca0bc1d9896e",
        "frame lemma",
    )
    audit(
        script,
        frame,
        ["Broad.subject", "Rotation.rotate_frame", "Rotation.driver_frame"],
    )
    trial.outcomes["driver"] = "independent reference and frame checked"


def main(label):
    start = time.monotonic()
    cases = packet(label)
    with tempfile.TemporaryDirectory() as folder:
        t = Trials(label, Path(folder))
        {"E2": sorting, "E4": search, "E5": expression, "E6": rotation}[label](t, cases)
        print(
            json.dumps(
                dict(
                    label=label,
                    controls=t.outcomes,
                    funded_and_short_pairs=t.pairs,
                    guest_bytes={
                        k: len(v[2]["inner"]) // 2 for k, v in t.subjects.items()
                    },
                    seconds=round(time.monotonic() - start, 3),
                    authority=False,
                ),
                sort_keys=True,
            )
        )


if __name__ == "__main__":
    main(sys.argv[1])
