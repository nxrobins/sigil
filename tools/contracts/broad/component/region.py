"""Inductive component cuts for immutable borrows and single-owner slices."""

from dataclasses import dataclass, replace

from logic import add, both, bounds, c, need, one
from machine import End, Machine, World
from reference import compare, domain, expr, instantiate, pred, step, valid_name


@dataclass(frozen=True)
class Region(World):
    left: object = 0
    right: object = 0

    def window(self, addr, length, write=False):
        if write:
            return both(
                one(">=", addr, self.left), one("<=", add(addr, length), self.right)
            )
        return super().window(addr, length)

    def store(self, addr, width, v):
        need(width == 1, "component store width")
        return super().store(addr, width, v)


@dataclass(frozen=True)
class Tail:
    args: tuple


class Components(Machine):
    """Suspend an entire suffix only if it can do nothing except forward i64."""

    def __init__(self, w, entry, proof, heads, tail):
        super().__init__(w, entry, proof, heads, {})
        self.tail = tail
        self.moves = []
        for i, f in enumerate(w["functions"], 8):
            code = f["code"]
            for j, op in enumerate(code):
                need(
                    op[0] not in ("global.get", "global.set", "call_indirect")
                    and op != ["call", 4],
                    "component isolation",
                )
                if tail is None or op != ["call", tail]:
                    continue
                rest = code[j + 1 : j + 4]
                if rest[0][0] == "local.set":
                    need(rest[1] == ["local.get", rest[0][1]], "tail forwarding")
                    rest = rest[2:]
                need(i in (entry, tail) and rest[0] == ["return"], "tail continuation")

    def call(self, s, i, args, active):
        if i == self.tail:
            need(
                active in [(self.entry,), (i,)] and len(args) == len(self.sig(i)[0]),
                "tail scope",
            )
            self.targets.add(i)
            self.used.add(-1)
            yield End(s, Tail(tuple(args)))
        else:
            yield from super().call(s, i, args, active)

    def resume(self, pc, bindings, s):
        if pc == -1:
            f = self.w["functions"][self.tail - 8]
            args = tuple(bindings[k] for k in range(len(self.sig(self.tail)[0])))
            loc = args + (0,) * len(f["locals"])
            return self.paths(self.tail, 0, loc, s, (self.tail,))
        types = self.sig(self.entry)[0] + self.w["functions"][self.entry - 8]["locals"]
        loc = tuple(
            bindings[j]
            if j in bindings
            else self.proof.fresh(
                ("unknown", pc, j),
                *(
                    [-(1 << 31), (1 << 31) - 1]
                    if t == "i32"
                    else [-(1 << 63), (1 << 63) - 1]
                ),
            )
            for j, t in enumerate(types)
        )
        return self.paths(self.entry, pc, loc, s, (self.entry,), True)


def closure(proof, spec, hints, w, entry):
    c.exact(spec, ["version", "revision", "abi", "params", "writes", "body", "states"])
    c.exact(hints, ["version", "heads", "fees"])
    need(
        spec["version"] == hints["version"] == 1
        and type(spec["revision"]) is int
        and spec["revision"] > 0,
        "component version",
    )
    need(spec["abi"] in ("borrowed", "owned"), "component ABI")
    params = spec["params"]
    need(
        type(params) is list
        and 1 <= len(params) <= 7
        and all(type(row) is list and len(row) == 3 for row in params)
        and params[0][0] == "n"
        and 0 <= params[0][1] <= params[0][2] <= 4096,
        "component length",
    )
    arg = domain(params, proof, "inputs")
    need("p" not in arg, "reserved pointer")
    base = w["globals"][0][2]
    arg = {"p": base, **arg}
    n = arg["n"]
    owned = spec["abi"] == "owned"
    if owned:
        need(
            type(spec["writes"]) is list and len(spec["writes"]) == 2,
            "write range shape",
        )
        lo, hi = spec["writes"]
        need(
            lo in arg
            and hi in arg
            and lo not in ("n", "p")
            and hi not in ("n", "p", lo),
            "write range parameters",
        )
        intervals = {k: (a, b) for k, a, b in params}
        need(intervals[lo] == intervals[hi] == (0, params[0][2]), "write domain")
        left, right = arg[lo], arg[hi]
    else:
        need(spec["writes"] == [], "borrowed write range")
        left = right = 0
    world = Region(
        proof,
        base,
        n,
        areas=((base, n),) if owned else (),
        left=add(base, left),
        right=add(base, right),
    )
    # Declare exactly this ABI domain. No caller-supplied premise or heap predicate.
    world = world.assume(both(one("<=", left, right), one("<=", right, n)))
    world.require(one("<=", add(base, n), 65536), "component layout")
    states = spec["states"]
    fees = hints["fees"]
    need(
        type(states) is dict
        and len(states) <= 12
        and type(fees) is dict
        and type(hints["heads"]) is list,
        "component grammar",
    )
    used = set()
    first = instantiate(spec["body"], fees, used)
    bodies = {k: instantiate(row["body"], fees, used) for k, row in states.items()}
    need(
        used == set(fees) and all(type(v) is int and v >= 0 for v in fees.values()),
        "component fees",
    )
    heads = {}
    target = {}
    tail = None
    for h in hints["heads"]:
        rec = "tail" in h
        c.exact(h, ["state", "locals", "tail" if rec else "pc"])
        if rec:
            tail = h["tail"]
            need(
                not owned
                and type(tail) is int
                and 8 <= tail < 8 + len(w["functions"])
                and tail != entry,
                "immutable recursive cut",
            )
            pc = -1
        else:
            pc = h["pc"]
            need(
                type(pc) is int
                and pc >= 0
                and w["functions"][entry - 8]["code"][pc] == ["loop"],
                "loop header",
            )
        k = valid_name(h["state"])
        need(
            pc not in heads and k in states and k not in target,
            "duplicate or unknown cut",
        )
        heads[pc] = h
        target[k] = pc
    need(set(target) == set(states), "missing state")
    m = Components(w, entry, proof, heads, tail)
    need(m.sig(entry) == [["i64"] * len(arg), ["i64"]], "component signature")
    if tail is not None:
        need(m.sig(tail) == [["i64"] * len(m.sig(tail)[0]), ["i64"]], "tail signature")

    def bind(pc, values, s):
        head = heads[pc]
        row = states[head["state"]]
        c.exact(row, ["params", "invariant", "rank", "body"])
        keys = row["params"]
        need(
            type(keys) is list
            and len(keys) == len(set(keys)) <= 24
            and all(valid_name(k) not in arg for k in keys),
            "state variables",
        )
        env = {**arg, **dict(zip(keys, values, strict=True))}
        count = (
            len(m.sig(tail)[0])
            if pc == -1
            else len(arg) + len(w["functions"][entry - 8]["locals"])
        )
        bindings = {}
        need(
            type(head["locals"]) is list
            and all(type(pair) is list and len(pair) == 2 for pair in head["locals"]),
            "register list",
        )
        for reg, e in head["locals"]:
            need(
                type(reg) is int and 0 <= reg < count and reg not in bindings,
                "register binding",
            )
            bindings[reg] = expr(s, e, env)
        need(pc != -1 or len(bindings) == count, "incomplete tail arguments")
        return bindings, env, pred(s, row["invariant"], env), expr(s, row["rank"], env)

    def match(out, model, before, prior):
        if isinstance(out.value, Tail):
            out = End(out.world, None, -1, out.value.args)
        actual, other = out.world, model.world
        s = replace(actual, guards=(*actual.guards, *other.guards))
        if False in s.guards:
            return
        proof.spend()
        s.require(one("=", actual.ticks, other.ticks), "cooperative cost")
        compare(s, actual.changes, other.changes, "ordered heap effects")
        if model.label is None or out.label is None:
            if model.label is not None or out.label is not None:
                s.require(False, "return versus continue")
                return
            s.require(one("=", out.value, model.value), "wrong return")
            after = ()
            edge = (
                prior if prior is not None else 0,
                -1,
                out.value,
                model.value,
                actual.ticks,
                other.ticks,
                False,
            )
        else:
            pc = target[model.label]
            if pc != out.label:
                s.require(False, "wrong successor")
                return
            bindings, _, inv, rank = bind(pc, model.locals, s)
            for v in model.locals:
                s.require(bounds(v), "state range")
            for j, v in bindings.items():
                s.require(one("=", out.locals[j], v), "cut binding")
            s.require(inv, "invariant preservation")
            s.require(one(">=", rank, 0), "successor rank")
            if prior is not None:
                s.require(one("<", rank, prior), "strict descent")
            after = (pc, *model.locals)
            edge = (
                prior if prior is not None else add(rank, 1),
                rank,
                0,
                0,
                actual.ticks,
                other.ticks,
                True,
            )
        proof.edge(s.guards, *edge)
        m.moves.append(
            (tuple(arg.values()), s.left, s.right, before, after, actual.changes)
        )

    def prove(paths, s, body, env, before, rank=None):
        # A mutable result must identify the very slice supplied by its owner.
        outputs = list(step(s, body, env, owned))
        need(outputs, "missing segment")
        if owned:
            for end in outputs:
                if end.label is None:
                    end.world.require(
                        one("=", end.value, add(base << 32, n)), "caller slice identity"
                    )
        for out in paths:
            for model in outputs:
                match(out, model, before, rank)

    prove(m.call(world, entry, list(arg.values()), ()), world, first, arg, ())
    for pc, h in heads.items():
        row = states[h["state"]]
        vals = [proof.fresh(("state", pc, k)) for k in row["params"]]
        s = world.annotate(f"cut {pc}")
        bindings, env, inv, rank = bind(pc, vals, s)
        s = s.assume(inv).assume(one(">=", rank, 0))
        prove(m.resume(pc, bindings, s), s, bodies[h["state"]], env, (pc, *vals), rank)
    need(
        m.used == set(heads) and len(m.moves) == len(proof.edges) > 0,
        "component coverage",
    )
    return m
