"""Independent checks for the offline compiler observer, using the solver-on CLI."""

import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
RELEASE = HERE.parents[2] / "target" / "release"
PROBE = RELEASE / "sigil-broad-capture"
CLI = RELEASE / "sigil"

EXAMPLES = {
    "buffer": "tool__tool_main",
    "closure": "sample__add",
    "enum": "sample__smaller",
    "handler": "sample__add",
    "loop": "sample__add",
    "propagate": "sample__smaller",
    "records": "sample__smaller",
    "recursive": "sample__count_up",
    "region": "sample__add",
}


def example(name):
    return (HERE / "examples" / (name + ".source")).read_bytes()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def run_capture(src, *args):
    return subprocess.run([PROBE, *args], input=src, capture_output=True, timeout=45)


def ordinary(src):
    # Relative spelling is significant for the ordering of ambient source files.
    with tempfile.TemporaryDirectory() as folder:
        (Path(folder) / "subject.sigil").write_bytes(src)
        out = subprocess.check_output(
            [CLI, "check", "subject.sigil", "--host-profile", "ephemeral", "--json"],
            cwd=folder,
            timeout=45,
        )
    return json.loads(out)["data"]


def capture(src):
    proc = run_capture(src)
    if proc.returncode:
        raise AssertionError(proc.stderr[:100])
    return json.loads(proc.stdout)


def code(obs):
    return [op for f in obs["wasm"]["functions"] for op in f["code"]]


class CaptureTests(unittest.TestCase):
    def test_ordinary_compiler_correspondence(self):
        for name, export in EXAMPLES.items():
            with self.subTest(name=name):
                src = example(name)
                obs = capture(src)
                self.assertEqual(obs, capture(src))
                cli = ordinary(src)
                cert = cli["certificate"]
                formal = cert["formal"]
                self.assertEqual(cert["schema_version"], 9)
                self.assertEqual(formal["model_version"], 9)
                self.assertEqual(formal["checked_releases"], 0)
                self.assertIs(cli["solver_verified"], True)
                self.assertIs(cert["capability"]["solver_verified"], True)
                self.assertIn(cli["entry_caps"], [None, []])
                self.assertIsNone(cert["wasm_outer_fingerprint"])
                self.assertIsNone(obs["outer"])
                self.assertEqual(obs["source"], sha(src))
                frame = b"\x00subject.sigil\x00" + src
                self.assertEqual(cert["source_fingerprint"]["hash"], sha(frame))
                self.assertEqual(cert["module_names"], obs["modules"])
                self.assertEqual(cert["effects_required"], obs["effects"])
                self.assertEqual(cli["fuel_budget"], obs["fuel_budget"])
                self.assertEqual(formal["checker_source_fingerprint"], obs["checker"])
                self.assertEqual(formal["lean_toolchain"], obs["lean"])
                self.assertEqual(
                    formal["csir_fingerprint"], sha(bytes.fromhex(obs["csir"]))
                )
                raw = bytes.fromhex(obs["inner"])
                self.assertEqual(cert["wasm_inner_fingerprint"]["hash"], sha(raw))
                self.assertEqual(cli["wasm_inner_bytes"], len(raw))
                self.assertTrue(raw.startswith(b"\0asm\1\0\0\0"))
                wasm = obs["wasm"]
                self.assertTrue(
                    raw.endswith(
                        b"\0\x37\x12sigil.host-profile" + bytes.fromhex(wasm["profile"])
                    )
                )
                self.assertEqual(wasm["memory"], [1, None])
                n = len(wasm["functions"])
                self.assertEqual(wasm["table"], [n, n])
                self.assertEqual(wasm["elements"], list(range(8, 8 + n)))
                self.assertIn(export, [s for s, k, _ in wasm["exports"] if k == "func"])
                self.assertTrue(
                    all(f["code"][-1] == ["end"] for f in wasm["functions"])
                )
                self.assertFalse(
                    any(
                        op[0] == "call" and op[1] in {1, 2, 3, 5, 6, 7}
                        for op in code(obs)
                    )
                )
                for key in ["typed", "desugared", "a0", "a1", "a2"]:
                    self.assertRegex(obs[key], r"^[0-9a-f]{64}$")

    def test_real_transitions_and_calls(self):
        for name in [
            "closure",
            "handler",
            "region",
            "loop",
            "enum",
            "propagate",
            "records",
        ]:
            with self.subTest(name=name):
                obs = capture(example(name))
                self.assertNotEqual(obs["a0"], obs["a1"])
                self.assertIn(["call", 4], code(obs))
                self.assertEqual(obs["typed"] != obs["desugared"], name == "handler")
                if name in ("closure", "handler"):
                    self.assertTrue(
                        any(o[0] == "call_indirect" and o[2] == 0 for o in code(obs))
                    )
                if name == "loop":
                    self.assertIn(["loop"], code(obs))
                    self.assertNotEqual(obs["a1"], obs["a2"])
                    self.assertIn(["call", 0], code(obs))
        self.assertEqual(capture(example("handler"))["effects"], ["LocalOffset"])
        self.assertEqual(capture(example("propagate"))["modules"], ["result", "sample"])
        self.assertEqual(
            capture(example("buffer"))["interfaces"],
            [
                {"name": "helper", "public": False, "uses": [], "exports": ["limit"]},
                {
                    "name": "tool",
                    "public": False,
                    "uses": [["trial::helper", False]],
                    "exports": ["tool_main"],
                },
            ],
        )

    def test_live_projection(self):
        src = example("recursive")
        original = capture(src)
        changed = capture(src.replace(b" + 1;", b" + 2;"))
        for key in ("source", "typed", "desugared", "a0", "a1", "a2", "inner", "wasm"):
            self.assertNotEqual(original[key], changed[key], key)
        marked = src + b"\n// private-test-path-for-omission\n"
        raw = run_capture(marked).stdout
        self.assertNotIn(b"private-test-path-for-omission", raw)
        self.assertEqual(json.loads(raw)["source"], sha(marked))

    def test_data(self):
        obs = capture(
            b'module sample; pub fn letter() -> i64 { return "abc".byte_at(0); }'
        )
        self.assertEqual(obs["wasm"]["data"], [[1024, "616263"]])
        self.assertEqual(obs["wasm"]["globals"], [["i32", True, 1032]])

    def test_fail_closed(self):
        identity = b"pub fn f(x:i64)->i64{return x;}"
        good = b"module m; " + identity
        self.assertEqual(capture(good)["modules"], ["m"])
        for reason, src in [
            ("source size", b""),
            ("source size", b"x" * 65537),
            ("source bytes", b"\xff"),
            ("ordinary check", b"module malformed; fn broken("),
            ("authority declaration", b"module m; cap type Fuel {} " + identity),
            ("security profile", b"#[ring(outer)] " + good),
            # P031 is only an ambiguity warning for the ordinary compiler.
            (
                "security profile",
                b"module m; pub fn make() -> Fn(i64) -> i64 ! { Alloc } { return make(); }",
            ),
            ("ordinary check", b"#[trusted] " + good),
            (
                "effect row",
                b"module m; effect Io; pub fn f(x:i64)->i64 ! { Io } {return x;}",
            ),
            (
                "effect row",
                b"module m; effect LocalIdle{fn idle()->i64;} pub fn f(x:i64)->i64 ! { LocalIdle } {return x;}",
            ),
            (
                "source count",
                b"module m; pub fn f(x:i64)->Option<i64>{return Some(x);}",
            ),
            (
                "ordinary check",
                example("handler").replace(b"resume value", b"resume x"),
            ),
            (
                "ordinary check",
                example("region").replace(
                    b"out[0] = p.first + p.second;", b"return p.first;"
                ),
            ),
            ("ordinary check", example("buffer").replace(b"pub fn limit", b"fn limit")),
            *(
                ("annotation", good.replace(b"x:i64", b"x:i64 @" + label))
                for label in (b"Secret", b"SecretCT", b"Internal", b"Flow")
            ),
        ]:
            with self.subTest(reason=reason, src=src[:50]):
                p = run_capture(src)
                self.assertNotEqual(p.returncode, 0)
                self.assertEqual(p.stdout, b"")
                self.assertEqual(p.stderr.strip(), f'Error: "{reason}"'.encode())
        p = run_capture(good, "--skip-checks")
        self.assertNotEqual(p.returncode, 0)
        self.assertEqual(p.stdout, b"")


if __name__ == "__main__":
    unittest.main()
