"""Produce and check a closed, numbered Lean path proof from inert input."""

import os
import re
import subprocess
import tempfile
from pathlib import Path

import binary
from logic import Theory, c, lean, need
from reference import closure

HERE = Path(__file__).resolve().parent
KERNEL = HERE / "Simulation.lean.in"
REVISION = "b4812ae53eea93439ad5dce5a5c26591c31cb697"
LIMIT = 256 * 1024


def wire_proof(w, entry, raw):
    def seq(items):
        return "[" + ",".join(map(str, items)) + "]"

    def types(ts):
        return seq(binary.TYPE[t] for t in ts)

    signatures = seq(f"({types(a)},{types(b)})" for a, b in w["types"][8:])
    fs = seq(
        f"⟨{f['type']},{types(f['locals'])},{seq(seq(binary.ins(op)) for op in f['code'])}⟩"
        for f in w["functions"]
    )
    exports = seq(
        f"(size {seq(k.encode())} ++ [0,{idx}])" for k, _, idx in w["exports"][2:]
    )
    segs = seq(
        f"([0,65] ++ {seq(binary.leb(p, True))} ++ [11] ++ size {seq(bytes.fromhex(v))})"
        for p, v in w["data"]
    )
    bump = seq(binary.leb(w["globals"][0][2], True))
    index = next(i for i, (_, _, x) in enumerate(w["exports"][2:]) if x == entry)
    name = w["exports"][index + 2][0]
    return f"""def exports : List Bytes := {exports}
def image : Bytes := encode {signatures} {fs} {bump} exports {segs}
abbrev Linked : Prop := image = {seq(raw)} ∧ exports[{index}]? = some (size {seq(name.encode())} ++ [0,{entry}])
theorem linked : Linked := by decide +kernel
"""


def script(spec, hints, w, entry, raw=None):
    t = Theory()
    m = closure(t, spec, hints, w, entry)
    chunks = [
        c.read(KERNEL).decode(),
        c.read(HERE / "Encoding.lean.in").decode(),
        wire_proof(w, entry, binary.layout(w) if raw is None else raw),
    ]
    goals = t.text()
    for i, (_, body) in enumerate(goals):
        chunks.append(
            f"def Check{i} : Prop := {body}\n"
            f"theorem safe{i} : Check{i} := by\n  unfold Check{i}\n"
            "  intros\n  repeat' first | omega | (split <;> try simp_all)\n"
        )
    chunks.append("inductive Branch : Edge → Prop where")
    for j, (guards, edge) in enumerate(t.edges):
        names = set()
        budget = [12000]
        terms = [lean(x, names, budget) for x in edge[:-1]]
        terms.append("true" if edge[-1] else "false")
        cond = [lean(x, names, budget) for x in dict.fromkeys(guards) if x is not True]
        quant = " (" + " ".join(sorted(names)) + " : Int)" if names else ""
        facts = [lean(t.domains[k], names, budget) for k in sorted(names)] + cond
        clauses = " → ".join([*facts, ""])
        chunks.append(f"  | path{j}{quant} : {clauses}Branch ⟨{','.join(terms)}⟩")
    chunks.append("""theorem every : Valid Branch := by
  intro e edge
  cases edge <;> simp [Good]
  all_goals repeat' first | omega | (split <;> try simp_all)
""")
    names = [f"Check{i}" for i in range(len(goals))]
    proofs = [f"safe{i}" for i in range(len(goals))]

    # Balance the conjunction so the statement does not consume the kernel's
    # recursion limit as the number of independently checked paths grows.
    def balanced(items, proof):
        if len(items) == 1:
            return items[0]
        lo, hi = items[: len(items) // 2], items[len(items) // 2 :]
        a, b = balanced(lo, proof), balanced(hi, proof)
        return f"⟨{a},{b}⟩" if proof else f"({a} ∧ {b})"

    claims = balanced(
        [
            *names,
            "Valid Branch",
            "Accurate Branch",
            "Bounded Branch",
            "Total Branch",
            "Linked",
        ],
        False,
    )
    certs = balanced(
        [*proofs, "every", "accurate every", "bounded every", "total every", "linked"],
        True,
    )
    chunks.append(
        f"theorem subject : {claims} := {certs}\n#print axioms subject\nend Broad"
    )
    data = ("\n".join(chunks) + "\n").encode()
    need(len(data) <= LIMIT, "proof image limit")
    return data, dict(
        segments=len(t.edges),
        obligations=[s for s, _ in goals],
        sites=sorted(t.sites),
        opcodes=sorted({w["functions"][i - 8]["code"][pc][0] for i, pc in m.visited}),
        operations=len(m.visited),
        functions=sorted(m.targets),
        loops=sorted(m.used),
        work=t.work,
    )


def check(data):
    env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME") if k in os.environ}
    cwd = c.ROOT / "proofs/lean"
    need(
        subprocess.check_output(["lean", "--githash"], env=env, cwd=cwd, timeout=15)
        .decode()
        .strip()
        == REVISION,
        "lean revision",
    )
    with tempfile.TemporaryFile() as out:
        run = subprocess.run(
            [
                "lean",
                "--stdin",
                "-t0",
                "-j1",
                "-M1536",
                "-DmaxHeartbeats=800000",
                "-DwarningAsError=true",
            ],
            cwd=cwd,
            env=env,
            input=data,
            timeout=45,
            stdout=out,
            stderr=subprocess.STDOUT,
        )
        out.seek(0)
        log = out.read(c.LIMIT + 1)
    if run.returncode:
        if b"heartbeat" in log or b"memory" in log:
            raise c.Refused("unproved: proof resource limit")
        raise c.Refused("unproved: path obligations")
    match = re.fullmatch(
        rb"'Broad.subject' depends on axioms: \[([A-Za-z., ]+)\]\s*", log
    )
    need(match, "proof audit")
    axioms = match.group(1).decode().split(", ")
    need(
        set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, "unexpected axiom"
    )
    return axioms
