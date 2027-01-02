"""Observation lemma support for fixed repository tests. No proof-input CLI."""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BROAD = HERE.parent
ROOT = BROAD.parents[2]
sys.path.insert(0, str(BROAD))
import prove  # noqa: E402
from prove import c  # noqa: E402
from reference import instantiate  # noqa: E402


def term(e, env, heap):
    if type(e) is int:
        return f"({e} : Int)"
    if type(e) is str:
        return env[e]
    op, *args = e
    a = [term(x, env, heap) for x in args]
    if op == "byte":
        return f"({heap} (1024 + {a[0]}))"
    if op == "load":
        return f"({heap} {a[0]})"
    if op == "if":
        return f"(if {a[0]} then {a[1]} else {a[2]})"
    if op == "not":
        return f"(¬ {a[0]})"
    if op in ("min", "max"):
        return f"({op} {a[0]} {a[1]})"
    symbol = {"==": "=", "!=": "≠", "and": "∧", "or": "\u2228"}.get(op, op)
    c.need(
        symbol
        in ("=", "≠", "<", "<=", ">", ">=", "∧", "\u2228", "+", "-", "*", "/", "%"),
        "observation expression",
    )
    return "(" + f" {symbol} ".join(a) + ")"


def generate(spec, hints):
    """Render an already verified tool reference, retaining read-after-write."""
    c.need(spec["abi"] == "tool", "observation ABI")
    states = {}
    decls = [
        "namespace Machine",
        "inductive State",
        "  | start",
        "  | done : Int → Int → State",
    ]
    for i, head in enumerate(hints["heads"]):
        c.need(head["steps"] == 1, "one step per head")
        name = head["state"]
        states[name] = f"s{i}"
        arity = len(spec["states"][name]["params"])
        decls.append(f"  | s{i} : " + "Int → " * arity + "State")

    def block(body, env, stores=(), costs=()):
        op, *args = body
        idx = len(stores)
        heap = f"_h{idx}"

        def expr(e):
            return term(e, env, heap)

        if op == "let":
            key, value, rest = args
            label = f"_v{len(env)}"
            cont = block(rest, {**env, key: label}, stores, costs)
            return f"(let {label} := {expr(value)}; {cont})"
        if op == "if":
            guard, yes, no = args
            return f"(if {expr(guard)} then {block(yes, env, stores, costs)} else {block(no, env, stores, costs)})"
        if op == "charge":
            c.need(not stores, "all charges must precede stores within a segment")
            return block(args[1], env, stores, (*costs, expr(args[0])))
        if op == "store":
            addr, value, rest = args
            w = f"_w{idx}"
            cont = block(rest, env, (*stores, w), costs)
            return f"(let {w} := ({expr(addr)},{expr(value)}); let _h{idx + 1} := Obs.write {heap} {w}.1 {w}.2; {cont})"
        if op == "next":
            target = " ".join([f".{states[args[0]]}", *map(expr, args[1])])
        else:
            c.need(op == "slice", "unsupported observation statement")
            target = f".done {expr(args[0])} {expr(args[1])}"
        debit = " + ".join(costs) or "0"
        return f"some ⟨{target}, Int.toNat ({debit}), [{','.join(stores)}]⟩"

    def priced(body):
        return instantiate(body, hints.get("fees", {}), set())

    base = {"p": "(1024 : Int)", "n": "n"}
    start_env = dict(base)
    start = priced(spec["body"])
    # Preserve the contiguous arena boundary. Allocation has no byte effects.
    bump = "(1024 + n)"
    lets = ""
    while start[0] == "alloc":
        _, key, size, start = start
        amount = term(size, start_env, "_h0")
        c.need("_h0" not in amount, "static allocation sizes")
        var = f"_a{len(start_env)}"
        lets += f"let {var} := {bump}; "
        start_env[key] = var
        bump = f"({var} + {amount})"
    low, high = spec["params"][0][1:]
    decls.extend(
        [
            f"def domain (n : Int) := {low} ≤ n ∧ n ≤ {high}",
            f"def limit (n : Int) : Int := {lets}{bump}",
            "def step (n : Int) : Obs.Machine State",
            "  | .done _ _, _ => none",
            f"  | .start, _h0 => {lets}{block(start, start_env)}",
        ]
    )
    for name, state in states.items():
        row = spec["states"][name]
        local = {k: f"_x{i}" for i, k in enumerate(row["params"])}
        code = block(priced(row["body"]), {**base, **local})
        decls.append(f"  | .{state} {' '.join(local.values())}, _h0 => {code}")
    decls.extend(
        [
            "abbrev Path (n : Int) := Obs.Reach (step n) (1024+n) (limit n)",
            "def Output (n : Int) (h : Obs.Heap) (p : Int) (xs : List Int) (cost : Nat) : Prop :=",
            "  domain n ∧ Obs.Bytes h ∧ Obs.Output (step n) .start State.done (1024+n) (limit n) h p xs cost",
            "end Machine",
        ]
    )
    return ("\n".join(decls) + "\n").encode()


def checked_machine(directory, name):
    def path(end):
        return directory / f"{name}.{end}"

    def run(flag):
        return subprocess.check_output(
            [
                sys.executable,
                "-ISB",
                BROAD / "prove.py",
                path("source"),
                path("contract.json"),
                path("hints.json"),
                path("review.json"),
                "--entry",
                "tool__tool_main",
                flag,
            ],
            cwd=ROOT,
            timeout=180,
        )

    evidence = json.loads(run("--emit"))["payload"]
    statement = run("--statement")
    c.need(
        not evidence["authority"] and evidence["proof"] == c.sha(statement),
        "observation binding",
    )
    c.need(evidence["capture"]["wasm"]["globals"][0][2] == 1024, "input origin")

    def bound(field):
        value = c.decode(c.read(path(field + ".json")))
        c.need(
            c.sha(c.canonical(value)) == evidence["review"][field],
            "changed observation input",
        )
        return value

    return statement, generate(bound("contract"), bound("hints")), evidence


def check(directory, name, proof_files, expected_roots):
    """Only a trusted test author chooses local source files and theorem names."""
    c.need(proof_files and expected_roots, "missing local proof or audit")
    statement, machine, evidence = checked_machine(directory, name)
    pieces = [statement, c.read(HERE / "Observation.lean.in"), machine]
    for path in proof_files:
        c.need(
            path.resolve().is_relative_to(BROAD) and path.name.endswith(".lean.in"),
            "repository lemma",
        )
        pieces.append(c.read(path).removeprefix(b"import Std\n"))
    script = b"\n".join(pieces)
    c.need(len(script) <= prove.derive.LIMIT, "observation proof size")
    result = subprocess.run(
        [
            "lean",
            "--stdin",
            "-t0",
            "-j1",
            "-M1536",
            "-DmaxHeartbeats=800000",
            "-DwarningAsError=true",
        ],
        cwd=ROOT / "proofs/lean",
        env={
            k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ
        },
        input=script,
        timeout=45,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    c.need(
        result.returncode == 0,
        "observation proof failed\n" + result.stdout[:2048].decode(errors="replace"),
    )
    roots = ["Broad.subject", "Obs.Eval.unique", "Obs.output", *expected_roots]
    for root, line in zip(roots, result.stdout.decode().splitlines(), strict=True):
        if line == f"'{root}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([A-Za-z., ]+)\]", line)
        c.need(
            match
            and match[1] == root
            and set(match[2].split(", "))
            <= {"propext", "Classical.choice", "Quot.sound"},
            "observation proof audit",
        )
    print(name, len(script), c.sha(script), flush=True)
    return evidence
