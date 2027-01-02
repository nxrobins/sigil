"""Closed component renderer. Input is a bounded internal pipe, never proof text."""

import json
import resource
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import derive  # noqa: E402
import region  # noqa: E402
from logic import Theory, c, lean, need  # noqa: E402


def constructor(t, i, guards, edge, move):
    args, lo, hi, before, after, events = move
    names = set()
    budget = [12000]

    def term(x):
        return lean(x, names, budget)

    def seq(xs):
        return "[" + ",".join(map(term, xs)) + "]"

    writes = []
    for kind, addr, width, v, ticks in events:
        need(kind == "store" and width == 1, "edit")
        writes.append(f"⟨{term(addr)},{term(v)},{term(ticks)}⟩")
    fields = [term(x) for x in edge[:-1]] + ["true" if edge[-1] else "false"]
    body = (
        f"Move {seq(args)} {term(lo)} {term(hi)} {seq(before)} mem "
        f"{seq(after)} [{','.join(writes)}] ⟨{','.join(fields)}⟩"
    )
    cond = [term(x) for x in dict.fromkeys(guards) if x is not True]
    # Saturate addresses backwards when one read indexes another.
    reads = []
    for key, var in reversed(t.names.items()):
        if var in names and key[0] == "byte":
            reads.append(f"(mem {term(key[1])}).toNat = {var}")
    ordered = sorted(names, key=lambda n: int(n[1:]))
    facts = [term(t.domains[k]) for k in ordered]
    quant = " (" + " ".join(ordered) + " : Int)" if ordered else ""
    return f"  | path{i} (mem : Memory){quant} : " + " → ".join(
        [*facts, *reads, *cond, body]
    )


def render(spec, hints, w, entry, raw):
    t = Theory()
    m = region.closure(t, spec, hints, w, entry)
    chunks = [
        c.read(derive.KERNEL).decode(),
        c.read(HERE / "Trace.lean.in").decode(),
        c.read(derive.HERE / "Encoding.lean.in").decode(),
        derive.wire_proof(w, entry, raw),
    ]
    goals = t.text()
    for i, (_, body) in enumerate(goals):
        chunks.append(
            f"def Check{i} : Prop := {body}\n"
            f"theorem safe{i} : Check{i} := by\n  unfold Check{i}\n"
            "  intros\n  repeat' first | omega | (split <;> try simp_all)\n"
        )
    chunks.append(
        "inductive Move : List Int → Int → Int → List Int → Memory → List Int → List Edit → Edge → Prop where"
    )
    for i, ((guards, edge), move) in enumerate(zip(t.edges, m.moves, strict=True)):
        chunks.append(constructor(t, i, guards, edge, move))
    chunks.append("""theorem safe : Safe Move := by
  intro args lo hi start m next es e edge
  cases edge <;> simp [Good, Inside]
  all_goals repeat' first | omega | (split <;> try simp_all)

abbrev Branch := Projects Move
theorem every : Valid Branch := valid_projection safe
""")

    def balanced(xs, proof=False):
        if len(xs) == 1:
            return xs[0]
        i = len(xs) // 2
        a, b = balanced(xs[:i], proof), balanced(xs[i:], proof)
        return f"⟨{a},{b}⟩" if proof else f"({a} ∧ {b})"

    claims = balanced(
        [
            *(f"Check{i}" for i in range(len(goals))),
            "Safe Move",
            "Accurate Branch",
            "Bounded Branch",
            "Total Branch",
            "Linked",
        ]
    )
    proofs = balanced(
        [
            *(f"safe{i}" for i in range(len(goals))),
            "safe",
            "accurate every",
            "bounded every",
            "total every",
            "linked",
        ],
        True,
    )
    chunks.append(
        f"theorem subject : {claims} := {proofs}\n#print axioms subject\nend Broad"
    )
    data = "\n".join(chunks) + "\n"
    need(len(data.encode()) <= derive.LIMIT, "proof image limit")
    return data, dict(
        segments=len(m.moves),
        functions=sorted(m.targets),
        cuts=sorted(m.used),
        obligations=[s for s, _ in goals],
        sites=sorted(t.sites),
        work=t.work,
    )


def main():
    for k, limit in [
        (resource.RLIMIT_CPU, 20),
        (resource.RLIMIT_AS, 1536 * 1024 * 1024),
    ]:
        if k == resource.RLIMIT_AS and sys.platform == "darwin":
            continue
        bound = min(
            [limit] + [x for x in resource.getrlimit(k) if x != resource.RLIM_INFINITY]
        )
        resource.setrlimit(k, (bound, bound))
    spec, hints, w, index, raw = json.loads(sys.stdin.buffer.read(8 * 1024 * 1024))
    sys.stdout.buffer.write(
        c.canonical(list(render(spec, hints, w, index, bytes.fromhex(raw))))
    )


if __name__ == "__main__":
    try:
        main()
    except c.Refused as exc:
        sys.stdout.buffer.write(str(exc).encode("ascii")[:128])
        sys.exit(2)
    except (
        ValueError,
        TypeError,
        IndexError,
        KeyError,
        AttributeError,
        RecursionError,
    ):
        sys.stdout.buffer.write(b"invalid component input")
        sys.exit(2)
