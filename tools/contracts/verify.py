"""Generate and locally check a closed theorem over Public core terms."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import contract as c

ROOT = c.ROOT
KERNEL = c.HERE / "Kernel.lean"
PROOF_LIMIT = 256 * 1024

# No names, strings or tactics from either input are emitted as Lean tokens.
# The only leaves are canonical decimal integers or trusted local variables.
OPS = {
    "+": "plus",
    "-": "minus",
    "*": "times",
    "<": "lt",
    "==": "eq",
    "&&": "both",
    "||": "either",
}


def translate(e, env, functions):
    if type(e) is int:
        return f"(num ({e}))"
    if type(e) is str:
        return env[e]
    head, *args = e
    if head == "call":
        f = functions[args[0]]
        actuals = [translate(arg, env, functions) for arg in args[1:]]
        local = dict(zip(f["params"], actuals, strict=True))
        body = translate(f["body"], local, functions)
        pre = translate(f["requires"], local, {})
        result = f"(check {pre} {body})"
        for actual in reversed(actuals):
            result = f"(arg {actual} {result})"
        return result
    x = translate(args[0], env, functions)
    if head == "!":
        return f"(bin .eq {x} (num 0))"
    y = translate(args[1], env, functions)
    if head == "if":
        return f"(choose {x} {y} {translate(args[2], env, functions)})"
    if head in (">", "<="):
        x, y = y, x
    if head in ("<=", ">=", "!="):
        op = "eq" if head == "!=" else "lt"
        return f"(bin .eq (bin .{op} {x} {y}) (num 0))"
    op = "lt" if head == ">" else OPS[head]
    return f"(bin .{op} {x} {y})"


def scalar(spec, p, funcs):
    params = [f"x{i}" for i in range(len(p["params"]))]
    env = {key: f"(num {x})" for key, x in zip(p["params"], params, strict=True)}
    body = translate(p["body"], env, funcs)
    pre = translate(spec["requires"], env, {})
    post = translate(spec["ensures"], {**env, "result": "(num r)"}, {})
    bounds = " → ".join("Fits " + x for x in params)
    return f"""
theorem subject ({" ".join(params)} : Int) :
    {bounds} → value {pre} = 1 →
    Correct {body} (fun r => {post}) := by
  intros
  apply sound
  simp at *
  all_goals omega
"""


def fold(f, funcs):
    env = {x: f"(num _{x})" for x in ("n", "k", "i", "a", "b")}
    env["key"] = env.pop("k")
    fields = []
    for name in ("stop", "hit", "next", "finish"):
        params = "_n _k _i _a" if name == "finish" else "_n _k _i _a _b"
        fields.append(f"  {name} := fun {params} => {translate(f[name], env, funcs)}")
    return "{\n" + ",\n".join(fields) + "\n}"


def scan(spec, p, funcs, inv):
    c.need(inv in ("count", "bytes", "sum", "signedSum"), "unknown invariant")
    pair = "true" if p["width"] == 2 else "false"
    pack = "true" if p["output"] == "prefix" else "false"
    keyed = "true" if p["input"] == "keyed" else "false"
    abi = (
        f"theorem subject : PackedCorrect impl reference {pair} {keyed} := packed_sound verified {keyed}"
        if pack == "true"
        else f"theorem subject : ScanCorrect impl reference {pack} {pair} := verified"
    )
    return f"""
def impl : Fold := {fold(p["fold"], funcs)}
def reference : Fold := {fold(spec["fold"], {})}

attribute [local simp] impl reference
theorem obligations : ScanVC impl reference .{inv} {pack} := by
  constructor
  · intros
    simp at *
    all_goals omega
  · intros
    simp at *
    all_goals omega

theorem verified : ScanCorrect impl reference {pack} {pair} :=
  scan_sound obligations {pair}
{abi}
"""


def statement(s, p, inv):
    # Revalidate even when called in isolation. Never accept raw Lean from a caller.
    c.bind(s, p, c.render(p))
    funcs = {f["name"]: f for f in p["helpers"]}
    if s["kind"] == "scalar":
        c.need(inv == "count", "scalar claims have no loop invariant")
        goal = scalar(s, p, funcs)
    else:
        goal = scan(s, p, funcs, inv)
    data = (
        "\nnamespace Contracts\nopen Expr\nattribute [local simp] VC Inv Output Agrees safe value applyOp Fits\n"
        + goal
        + "\n#print axioms subject\nend Contracts\n"
    ).encode()
    c.need(len(data) <= PROOF_LIMIT, "proof input limit")
    return data


def check_axioms(log):
    match = re.fullmatch(
        r"'Contracts.subject' depends on axioms: \[([a-zA-Z. ,\n]*)\]", log.strip()
    )
    c.need(
        match is not None
        or log.strip() == "'Contracts.subject' does not depend on any axioms",
        "missing proof audit",
    )
    if match:
        used = set(x.strip() for x in match[1].split(","))
        c.need(
            used <= {"propext", "Quot.sound", "Classical.choice"}, "unreviewed axioms"
        )
        return sorted(used)
    return []


def obligations(s, p, inv):
    pending = [
        "argument ranges",
        "all reached intermediate ranges",
        "preconditions at each call",
    ]
    if s["kind"] == "scan":
        pending.extend(
            [
                "decreasing remaining length",
                "stop predicate",
                "hit output",
                "miss update and accumulator invariant",
                "final output",
                "every debit prefix",
            ]
        )
        if s["output"] == "prefix":
            pending.extend(["read-only slice and key address", "packing and inverse"])
    else:
        pending.append("postcondition on every selected branch")
    program = statement(s, p, inv)
    return {
        "scope": "obligations-only",
        "statement": program.decode("utf-8"),
        "authority": False,
        "entry": s["entry"],
        "obligations": pending,
        "theorem": c.sha(program),
    }


def prove(args):
    spec, p, evidence = c.load_files(args)
    program = statement(spec, p, args.invariant)
    core = c.read(KERNEL)
    # Single controlled input module. No search paths or importing local proof caches.
    env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ}
    toolchain = (
        subprocess.check_output(
            ["lean", "--githash"], cwd=ROOT / "proofs/lean", env=env, timeout=15
        )
        .decode("ascii")
        .strip()
    )
    c.need(
        toolchain == "b4812ae53eea93439ad5dce5a5c26591c31cb697", "wrong Lean revision"
    )
    command = [
        "lean",
        "--stdin",
        "-j1",
        "-t0",
        "-M1536",
        "-DwarningAsError=true",
        "-DmaxHeartbeats=800000",
    ]
    with tempfile.TemporaryFile() as log:
        proc = subprocess.run(
            command,
            cwd=ROOT / "proofs/lean",
            env=env,
            input=core + program,
            stdout=log,
            stderr=subprocess.STDOUT,
            timeout=45,
        )
        log.seek(0)
        output = log.read(c.LIMIT + 1).decode("utf-8", errors="replace")
        c.need(
            proc.returncode == 0 and len(output) <= c.LIMIT,
            "proof not established (check ranges, call preconditions, invariant and result)",
        )
        axioms = check_axioms(output)
    return {
        "authority": False,
        "scope": "offline-typed-core",
        "entry": p["entry"],
        "claim": "scalar" if p["kind"] == "scalar" else "scan-all-budgets",
        "axioms": axioms,
        "kernel": c.sha(core),
        "lean": toolchain,
        "generator": c.sha(c.read(Path(__file__).resolve())),
        "binder": c.sha(c.read(c.HERE / "contract.py")),
        "theorem": c.sha(program),
        "evidence": evidence,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("program", "spec", "source", "review"):
        parser.add_argument(name, type=Path)
    parser.add_argument(
        "--obligations",
        action="store_true",
        help="inspect required conditions without claiming a proof",
    )
    parser.add_argument("--cli", type=Path, default=ROOT / "target/release/sigil")
    parser.add_argument(
        "--invariant", choices=("count", "bytes", "sum", "signedSum"), default="count"
    )
    args = parser.parse_args()
    try:
        if args.obligations:
            s, p, _ = c.load_files(args)
            answer = obligations(s, p, args.invariant)
        else:
            answer = prove(args)
        print(c.canonical(answer).decode())
    except c.Refused as exc:
        raise SystemExit(str(exc)) from None
    except (
        TypeError,
        KeyError,
        OSError,
        ValueError,
        RecursionError,
        subprocess.SubprocessError,
    ):
        raise SystemExit(
            "unverified (invalid evidence, unavailable checker or exhausted resource)"
        ) from None


if __name__ == "__main__":
    main()
