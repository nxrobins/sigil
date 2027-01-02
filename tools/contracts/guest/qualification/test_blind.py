"""Check the two core guests, retained failure and independently sealed replacement."""

import hashlib
import itertools
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
GUEST = HERE.parent
CONTRACTS = GUEST.parent
ROOT = CONTRACTS.parents[1]
CLI = ROOT / "target/release/sigil"
sys.path.insert(0, str(CONTRACTS.parent / "functional"))
from pilot import invoke  # noqa: E402

sys.path.insert(0, str(GUEST))
import prove  # noqa: E402

PINS = {
    "sources": {
        "Kernel.lean": "d7e2fd8838d6482c86a7df4dcf3ff4c4604423c0790ac2065345914f9b38dc49",
        "contract.py": "48cf60276f4368dbd9c33ec017d6bfbc0cea28bebfdbce66b9c878cf23ad31e9",
        "guest/Guest.lean.in": "398e8337ec1f25ae503bb67e56658a2fdb85cb44ec6cc1018a5e542bf3a54790",
        "guest/build.py": "4bc55a2793396719dfbe7c4fb73246265bb06aabd306f6ffcf0750befa0d22c0",
        "guest/capture.rs": "067a9c85947a54e6fd9fc287aa8459dc7d102d905d06ba6ed762c0b559b224dd",
        "guest/front.py": "2a356982eb00ea60769a5ace48e9e07f4003dff9606d965dff07a5570528b650",
        "guest/proof.py": "39f383ed1c37691026c58558d7a6ee682e66c4d154550911e45fd7cc3456582f",
        "guest/prove.py": "f68d1f39ee92f37478fa7a2eda5e9be6abfe57c301a3d4d889ac58bd5843d11c",
        "guest/slices.py": "2e49d2f2f8e1d1f918d6b59a091b8f9e6ccc42f9c0786377bc3d7f6e2fea56b5",
        "guest/wire.py": "70ed7a2444250d90880a65ad43a5ea2bace43bd7ba12c98087912a090366489f",
        "verify.py": "7e8299043ab299cb290b143dd7d68d630ac1d24e0767186654e43c80576156ec",
    },
    "C1": {
        "theorem": "1991349040bda972ab037e9c0fedc0d4ba4ab2311eb01af8e539bcbcd1d7844e",
        "oracle": "level_reference",
        "combined": "all_budget_level",
        "invariant": "count",
    },
    "C2": {
        "theorem": "57d1d4f39874ae8b65db203e3ef6e5ce152b9572967d2364af4b4fc20f6678be",
        "oracle": "prefix_reference",
        "combined": "all_budget_prefix",
        "invariant": "count",
    },
    "D1": {
        "packet": "7d19466c0d4a16d08bad03b1f25db31601fda44fd33968185b876cd2357cfc9a",
        "theorem": "e9250dff1b557db2ea7e73f3318dcc626d4696af484cff419e772e19cb3b33bf",
        "oracle": "suffix_reference",
        "combined": "all_budget_suffix",
        "invariant": "count",
    },
    "D2": {
        "packet": "a9f378f3628d81ed8353d6d0eb1415890a0b240663adb2e1f3f855ff8e112435",
        "theorem": "e574ea2b5494568b1479617b39b6942836c2e51da4518328e0f46b2c75f89a67",
        "oracle": "allowance_reference",
        "combined": "all_budget_maximality",
        "invariant": "bytes",
    },
}

CONTROLS = {
    "C1": ["edge", "wrong"],
    "C2": ["edge", "wrong"],
    "D1": ["edge", "count"],
    "D2": ["edge", "wrong"],
}


def fixtures(label):
    return CONTRACTS / "qualification" if label in ("C1", "C2") else HERE


def oracle(label, raw):
    if label == "D1":
        return raw.lstrip(b"\0")
    sums = itertools.accumulate(raw[1:])
    return raw[1 : 1 + sum(amount <= raw[0] for amount in sums)]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(name):
    return json.loads((HERE / name).read_bytes())


def determine(challenge, variant, *args):
    base = fixtures(challenge)
    return subprocess.run(
        [
            sys.executable,
            "-ISB",
            GUEST / "prove.py",
            base / f"{variant}.program.json",
            base / f"{challenge}.spec.json",
            base / f"{variant}.source",
            base / f"{variant}.review.json",
            "--invariant",
            PINS[challenge]["invariant"],
            *args,
        ],
        capture_output=True,
        cwd=ROOT,
        timeout=120,
    )


class Blind(unittest.TestCase):
    def test_challenges(self):
        for label, commitment in [
            ("D1", CONTRACTS / "qualification.sha256"),
            ("D2", HERE / "replacement.sha256"),
        ]:
            digest = sha((HERE / f"{label}.json").read_bytes())
            self.assertEqual(digest, PINS[label]["packet"])
            self.assertEqual(
                commitment.read_text().splitlines().count(f"{digest}  {label}.json"), 1
            )
            # Sealed JSON reference text is inert. Test the frozen vectors independently.
            for case in load(f"{label}.json")["examples"]:
                (arg,) = case["arguments"]
                self.assertEqual(list(oracle(label, bytes(arg))), case["expected"])

    def test_freeze(self):
        self.assertEqual(set(prove.FILES), set(PINS["sources"]))
        for name, digest in PINS["sources"].items():
            self.assertEqual(sha((CONTRACTS / name).read_bytes()), digest, name)

    def test_positive(self):
        for label in CONTROLS:
            with self.subTest(label=label), tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "record.json"
                built = determine(label, label, "--emit")
                self.assertEqual(built.returncode, 0, built.stderr)
                path.write_bytes(built.stdout)
                bundle = json.loads(built.stdout)
                body = bundle["payload"]
                self.assertEqual(body["header"]["checker"]["sources"], PINS["sources"])
                self.assertIs(body["header"]["authority"], False)
                replay = determine(label, label, "--evidence", path)
                self.assertEqual(replay.returncode, 0, replay.stderr)
                report = json.loads(replay.stdout)
                self.assertEqual(report["theorem"], PINS[label]["theorem"])
                self.assertEqual(report["evidence"], bundle["sha256"])
                self.assertEqual(report["scope"], "modeled-wasm")
                self.assertEqual(report["cooperative_fuel"], "all budgets")
                self.assertIs(report["authority"], False)
                inspect = determine(label, label, "--statement")
                self.assertEqual(inspect.returncode, 0, inspect.stderr)
                statement = json.loads(inspect.stdout)["script"].encode()
                self.assertEqual(sha(statement), PINS[label]["theorem"])
                # These reviewed local tests never enter the guest evidence path.
                proof = subprocess.run(
                    [
                        "lean",
                        "--stdin",
                        "-t0",
                        "-j1",
                        "-M1536",
                        "-DmaxHeartbeats=800000",
                        "-DwarningAsError=true",
                    ],
                    input=statement
                    + (fixtures(label) / f"{label}.lean.in").read_bytes()
                    + (HERE / f"{label}.guest.lean.in").read_bytes(),
                    cwd=ROOT / "proofs/lean",
                    capture_output=True,
                    timeout=45,
                )
                self.assertEqual(proof.returncode, 0, proof.stdout[-2000:])
                lines = proof.stdout.decode().splitlines()
                self.assertEqual(len(lines), 4)
                for theorem, trace in zip(
                    (
                        "Contracts.subject",
                        "Contracts.Guest.guest",
                        "Contracts." + PINS[label]["oracle"],
                        "Contracts.Guest." + PINS[label]["combined"],
                    ),
                    lines,
                    strict=True,
                ):
                    prefix = f"'{theorem}' depends on axioms: ["
                    self.assertTrue(
                        trace.startswith(prefix) and trace.endswith("]"), trace
                    )
                    self.assertLessEqual(
                        set(trace[len(prefix) : -1].split(", ")),
                        {"propext", "Classical.choice", "Quot.sound"},
                    )

    def test_refusals(self):
        for label, mutants in CONTROLS.items():
            for fault in mutants:
                name = label + "-" + fault
                with self.subTest(variant=name):
                    original = json.loads(
                        (fixtures(label) / (label + ".review.json")).read_bytes()
                    )
                    revised = json.loads(
                        (fixtures(label) / (name + ".review.json")).read_bytes()
                    )
                    self.assertEqual(original["spec"], revised["spec"])
                    self.assertNotEqual(original["program"], revised["program"])
                    self.assertNotEqual(original["source"], revised["source"])
                    inspection = determine(label, name, "--statement")
                    self.assertEqual(inspection.returncode, 0, inspection.stderr)
                    self.assertEqual(
                        json.loads(inspection.stdout)["scope"], "inspection-only"
                    )
                    refused = determine(label, name, "--emit")
                    self.assertEqual(refused.returncode, 1)
                    self.assertEqual(
                        refused.stderr.strip(), b"guest proof not established"
                    )

    def runtime(self, relative, vectors, predict):
        with tempfile.TemporaryDirectory() as folder:
            src = HERE / (relative + ".source")
            cert = Path(folder) / "cert.json"
            info = invoke(CLI, "check", src, cert)["certificate"]
            self.assertIs(info["capability"]["solver_verified"], True)
            self.assertEqual(info["formal"]["model_version"], 9)
            self.assertEqual(
                info["effects_required"],
                ["Alloc"] if relative == "original/D1-wrong" else [],
            )
            for raw in vectors:
                expected, cost = predict(raw)
                cmd = [CLI, "forge", src, cert, "--input-hex", raw.hex(), "--fuel"]
                result = invoke(*cmd, str(cost))
                self.assertEqual(result["output_hex"], expected.hex())
                self.assertEqual(result["fuel_consumed"], cost)
                self.assertEqual(result["entry_caps"], [])
                invoke(*cmd, str(cost - 1), error="R801")

    def test_d1(self):
        samples = [
            bytes(xs)
            for n in range(4)
            for xs in itertools.product((0, 1, 255), repeat=n)
        ]
        samples.extend(
            bytes(case["arguments"][0]) for case in load("D1.json")["examples"]
        )
        samples.extend([bytes(4096), bytes([255]) * 4096])
        self.assertEqual(len(samples), 46)
        for name in ["original/D1", "D1"]:
            self.runtime(
                name,
                samples,
                lambda x: (oracle("D1", x), len(x) - len(oracle("D1", x)) + 1),
            )
        for name in ["original/D1-edge", "D1-edge"]:
            self.runtime(
                name,
                samples,
                lambda x: (oracle("D1", x)[1:], len(x) - len(oracle("D1", x)) + 1),
            )
        self.runtime("D1-count", samples, lambda x: (x[x.count(0) :], len(x) + 1))
        self.runtime(
            "original/D1-wrong",
            samples,
            lambda x: (bytes(v for v in x if v), len(x) + 1),
        )
        self.assertEqual(
            sum(oracle("D1", x) != bytes(v for v in x if v) for x in samples), 15
        )
        self.assertEqual(
            sum(oracle("D1", x) != oracle("D1", x)[1:] for x in samples), 39
        )

    def test_original_boundary(self):
        # No change to the original core ABI. Both original suffix
        # proposals must still be refused by the frozen Stage C binder.
        for name in ["D1", "D1-edge"]:
            args = [
                sys.executable,
                "-ISB",
                CONTRACTS / "contract.py",
                "render",
                HERE / "original" / f"{name}.program.json",
            ]
            failed = subprocess.run(args, cwd=ROOT, capture_output=True, timeout=10)
            self.assertEqual(failed.returncode, 1)
            self.assertEqual(failed.stderr.strip(), b"slice interface")
            bindings = load(f"original/{name}.review.json")
            self.assertEqual(
                sha((HERE / "original" / f"{name}.source").read_bytes()),
                bindings["source"],
            )
            for key, file in [
                ("spec", "D1.spec.json"),
                ("program", f"{name}.program.json"),
            ]:
                stage = json.dumps(
                    load("original/" + file), sort_keys=True, separators=(",", ":")
                ).encode()
                self.assertEqual(sha(stage), bindings[key])

    def test_d2(self):
        samples = [
            bytes((k, *xs))
            for k in (0, 3, 255)
            for n in range(4)
            for xs in itertools.product((0, 1, 3, 255), repeat=n)
        ]
        samples.extend(
            bytes(case["arguments"][0]) for case in load("D2.json")["examples"]
        )
        samples.extend([b"\xff" + bytes(4094) + b"\xff", b"\xff" + bytes([255]) * 4095])
        self.assertEqual(len(samples), 264)
        self.runtime(
            "D2", samples, lambda raw: (oracle("D2", raw), len(oracle("D2", raw)) + 1)
        )
        # Observe both bad answers with just enough fuel, under their own fresh certificates.
        self.runtime("D2-edge", [b"\x03\x01\x02"], lambda _: (b"\x01", 2))
        self.runtime("D2-wrong", [b"\x03\x02\x02"], lambda _: (b"\x02\x02", 3))


if __name__ == "__main__":
    unittest.main()
