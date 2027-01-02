"""Elaborate closed Wasm regions into the checked Lean semantics. No proof scripts from input."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import contract as c
import slices
import verify
import wire

MODEL = Path(__file__).resolve().with_name("Guest.lean.in")


def flag(value):
    return "true" if value else "false"


def nums(values):
    return "[" + ",".join(str(x) for x in values) + "]"


def region(items):
    term = ".stop"
    for tag, *a in reversed(items):
        if tag == "return":
            c.need(term == ".stop", "return continuation")
            term = f"(.ret {a[0]})"
        elif tag == "trap":
            c.need(term == ".stop", "trap continuation")
            term = ".trap"
        elif tag == "if":
            x, t, e = a
            term = f"(.branch {x} {region(t)} {region(e)} {term})"
        elif tag == "call":
            d, target, args = a
            term = f"(.call {d} {target} {nums(args)} fn{target} {term})"
        elif tag in ("const", "bool"):
            d, v = a
            term = f"(.const {d} ({int(v)}) {flag(tag == 'bool')} {term})"
        elif tag in ("copy", "load8"):
            d, x = a
            term = f"(.{'copy' if tag == 'copy' else 'load'} {d} {x} {term})"
        else:
            d, x, y = a
            term = f"(.bin .{wire.OPS[tag][0]} {d} {x} {y} {term})"
    return term


def definition(row, name):
    if "code" in row:
        return f"def {name} : Code := {region(row['code'])}\n"
    codes = ", ".join(region(row[x]) for x in ("init", "first", "second", "finish"))
    settings = ", ".join(flag(row[x]) for x in ("pair", "keyed", "packed", "suffix"))
    slots = ", ".join(map(str, row["slots"]))
    return f"def {name} : Loop := ⟨{codes}, {settings}, {slots}⟩\n"


def charges(e, env, funcs):
    if type(e) is not list:
        return "0"
    op, *args = e
    if op == "call":
        f = funcs[args[0]]
        callargs = args[1:]
        actuals = [verify.translate(x, env, funcs) for x in callargs]
        local = dict(zip(f["params"], actuals, strict=True))
        costs = [charges(x, env, funcs) for x in callargs] + [
            "1",
            charges(f["body"], local, funcs),
        ]
    elif op in ("&&", "||"):
        # The right operand can itself contain a call. The A2 debit for it
        # occurs only on the edge that evaluates that operand.
        left, right = args
        decision = verify.translate(left, env, funcs)
        execute = 1 if op == "&&" else 0
        costs = [
            charges(left, env, funcs),
            f"(if value {decision} = {execute} then {charges(right, env, funcs)} else 0)",
        ]
    elif op == "if":
        cond, t, f = args
        decision = verify.translate(cond, env, funcs)
        yes, no = charges(t, env, funcs), charges(f, env, funcs)
        costs = [
            charges(cond, env, funcs),
            f"(if value {decision} = 1 then {yes} else {no})",
        ]
    else:
        costs = [charges(x, env, funcs) for x in args]
    return "(" + " + ".join(costs) + ")"


def scalar(s, p, name):
    funcs = {f["name"]: f for f in p["helpers"]}
    xs = [f"x{i}" for i in range(len(p["params"]))]
    env = {k: f"(num {x})" for k, x in zip(p["params"], xs, strict=True)}
    pre = verify.translate(s["requires"], env, {})
    value = verify.translate(p["body"], env, funcs)
    post = verify.translate(s["ensures"], {**env, "result": "(num r)"}, {})
    cost = charges(p["body"], env, funcs)
    bounds = " → ".join(f"Fits {x}" for x in xs)
    params = " ".join(xs)
    return f"""
theorem executed ({params} : Int) (m : Memory) :
    {bounds} → value {pre} = 1 →
    returned (value {value}) {cost} ({name}.eval m (frame {nums(xs)}) 0 True) := by
  intros
  simp at *
  all_goals repeat' first | omega | (split <;> try simp_all)

def Result : Prop :=
  ∀ ({params} : Int) (m : Memory), {bounds} → value {pre} = 1 →
    let observed := {name}.eval m (frame {nums(xs)}) 0 True
    value ((fun r => {post}) (value {value})) = 1 ∧
    returned (value {value}) {cost} observed ∧
    ∀ b : Nat, meter (traceOf observed) b =
      expected ⟨value {value}, List.range {cost}⟩ b

theorem result : Result := by
  intro {params} m {" ".join("h" + str(i) for i in range(len(xs)))} pre
  have h := executed {params} m {" ".join("h" + str(i) for i in range(len(xs)))} pre
  exact ⟨contract_post (subject {params} {" ".join("h" + str(i) for i in range(len(xs)))} pre),h,scalar_meter h⟩
"""


def scan(name, inv):
    return f"""
attribute [local simp] reference
theorem execution : Obligations {name} reference .{inv} := by
  constructor
  · intro m p n key hl hk
    simp at hl hk ⊢
    all_goals repeat' first | omega | (split <;> try simp_all)
  · intro m p n k i a x pay l hl hi hi' ha hr hp mem
    obtain ⟨p0,p1,pn,pk,pi,pa⟩ := hr
    have hb := byte_bound x
    cases pay <;> simp_all
    all_goals repeat' first | omega | (split <;> try simp_all)
  · intro m p n k a l pay hl ha hr hp
    obtain ⟨p0,p1,pn,pk,pi,pa⟩ := hr
    cases pay <;> simp_all
    all_goals repeat' first | omega | (split <;> try simp_all)

def Result := GuestCorrect {name} reference ∧ SliceCorrect {name} reference
theorem result : Result := ⟨loop_sound obligations execution, slice_sound verified⟩
"""


def script(s, p, images, inv):
    slices.bind(s, p, slices.render(p))
    core = verify.statement(slices.cut(s), slices.cut(p), inv).decode()
    names = [f"fn{i + 8}" for i in range(len(images))]
    definitions = "".join(
        definition(row, name) for row, name in zip(images, names, strict=True)
    )
    signatures = []
    links = []
    for j, (name, row) in enumerate(zip(names, images, strict=True)):
        signatures.append(f"⟨{row['arity']}, {nums(row['types'])}, {name}.wire⟩")
        if "code" in row:
            links.append(f"{name}.linked {nums(names[:j])} = true")
        else:
            links.append(f"{name}.linked = true")
    exported = nums(("tool__" + p["entry"]).encode("ascii"))
    raw = images[-1]["module"]
    c.need(len(raw) < 4096, "wasm proof image limit")
    chunks = ",".join(nums(raw[i : i + 32]) for i in range(0, len(raw), 32))
    wires = (
        " ∧\n  ".join(links)
        + f" ∧\n  moduleBytes {exported} [{','.join(signatures)}] =\n    ({'[' + chunks + ']'} : List Bytes).flatten"
    )
    checks = scan(names[-1], inv) if p["kind"] == "scan" else scalar(s, p, names[-1])
    guest = f"""
namespace Contracts.Guest
open Expr
{definitions}
def ExactCode : Prop :=
  {wires}
theorem exact_code : ExactCode := by
  unfold ExactCode
  decide +kernel

attribute [local simp] {" ".join(names)} Code.eval frame put Bin.apply value applyOp Fits
attribute [local simp] Inv off encode Loop.rel limits pick prep terminal
attribute [local simp] continueWith_branch continueWith.eq_1 continueWith.eq_2 continueWith.eq_3
attribute [local simp] resumeWith_branch resumeWith.eq_1 resumeWith.eq_2 resumeWith.eq_3
attribute [local simp] enters_branch enters.eq_1 enters.eq_2 enters.eq_3
attribute [local simp] follows_branch follows.eq_1 follows.eq_2 follows.eq_3
attribute [local simp] returned_branch returned.eq_1 returned.eq_2 returned.eq_3
{checks}
theorem guest : ExactCode ∧ Result := ⟨exact_code,result⟩
#print axioms guest
end Contracts.Guest
"""
    program = c.read(verify.KERNEL) + c.read(MODEL) + core.encode() + guest.encode()
    c.need(len(program) <= verify.PROOF_LIMIT, "guest proof limit")
    return program


LEAN_REVISION = "b4812ae53eea93439ad5dce5a5c26591c31cb697"


def check(program):
    # Invoke only with generated bytes. No paths, tactics or module names from a bundle.
    env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ}
    cwd = c.ROOT / "proofs/lean"
    revision = (
        subprocess.check_output(["lean", "--githash"], env=env, cwd=cwd, timeout=15)
        .decode()
        .strip()
    )
    c.need(revision == LEAN_REVISION, "lean revision")
    with tempfile.TemporaryFile() as log:
        proc = subprocess.run(
            [
                "lean",
                "--stdin",
                "-t0",
                "-j1",
                "-M1536",
                "-DmaxHeartbeats=800000",
                "-DwarningAsError=true",
            ],
            input=program,
            cwd=cwd,
            env=env,
            timeout=45,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
        log.seek(0)
        raw = log.read(c.LIMIT + 1)
    c.need(proc.returncode == 0 and len(raw) <= c.LIMIT, "guest proof not established")
    lines = raw.decode().splitlines()
    c.need(
        len(lines) == 2 and lines[1].startswith("'Contracts.Guest.guest' "),
        "guest proof audit",
    )
    return [
        verify.check_axioms(lines[0]),
        verify.check_axioms(
            lines[1].replace("Contracts.Guest.guest", "Contracts.subject")
        ),
    ]
