"""A data-only small-step reference language. No program-specific dispatch."""

from dataclasses import replace

from logic import (
    BASE,
    HI,
    I32,
    LO,
    add,
    both,
    bounds,
    c,
    choose,
    either,
    mul,
    need,
    neg,
    one,
    quot,
    sub,
)
from machine import End, Machine, World


def valid_name(k):
    c.identifier(k)
    need(k not in ("base", "limit"), "reserved name")
    return k


def pred(s, e, env):
    s.proof.spend()
    need(type(e) is list and len(e) >= 2, "predicate")
    op, *a = e
    if op == "and":
        return both(*(pred(s, v, env) for v in a))
    if op == "or":
        return either(*(pred(s, v, env) for v in a))
    if op == "not":
        (x,) = a
        return neg(pred(s, x, env))
    x, y = a
    return one("=" if op == "==" else op, expr(s, x, env), expr(s, y, env))


def expr(s, e, env):
    s.proof.spend()
    if type(e) is int:
        return e
    if type(e) is str:
        need(e in env, "unknown variable")
        return env[e]
    need(type(e) is list and len(e) >= 2, "expression")
    op, *a = e
    if op == "if":
        guard, left, right = a
        h = pred(s, guard, env)
        return choose(
            h, expr(s.assume(h), left, env), expr(s.assume(neg(h)), right, env)
        )
    if op in ("byte", "load"):
        (pos,) = a
        at = expr(s, pos, env)
        if op == "byte":
            s.require(bounds(at, 0, sub(s.n, 1)), "input index")
            at = add(s.origin, at)
        return s.load(at)
    x, y = (expr(s, v, env) for v in a)
    if op == "+":
        return add(x, y)
    if op == "-":
        return sub(x, y)
    if op == "*":
        return mul(x, y)
    if op in ("/", "%"):
        s.require(one(">=", x, 0), "nonnegative operand")
        return quot(x, y, op == "%")
    if op == "min":
        return choose(one("<=", x, y), x, y)
    if op == "max":
        return choose(one(">=", x, y), x, y)
    raise ValueError("unknown expression")


def step(s, body, env, tool):
    s.proof.spend()
    need(type(body) is list and len(body) >= 2, "reference block")
    op, *a = body
    if op == "if":
        e, t, f = a
        h = pred(s, e, env)
        yield from step(s.assume(h), t, env, tool)
        yield from step(s.assume(neg(h)), f, env, tool)
    elif op in ("let", "alloc"):
        name, e, cont = a
        need(valid_name(name) not in env, "shadowed binding")
        v = expr(s, e, env)
        if op == "alloc":
            need(tool, "scalar allocation in spec")
            s, v = s.alloc(v)
        yield from step(s, cont, {**env, name: v}, tool)
    elif op == "store":
        need(tool, "scalar write in spec")
        addr, v, cont = a
        yield from step(
            s.store(expr(s, addr, env), 1, expr(s, v, env)), cont, env, tool
        )
    elif op == "charge":
        amount, cont = a
        cost = expr(s, amount, env)
        s.require(bounds(cost, 0, HI), "negative charge")
        yield from step(s.charged(cost), cont, env, tool)
    elif op == "next":
        name, values = a
        need(type(values) is list, "state arguments")
        yield End(s, None, valid_name(name), tuple(expr(s, e, env) for e in values))
    elif op == "slice":
        need(tool, "slice ABI")
        ptr, length = (expr(s, e, env) for e in a)
        s.require(
            both(
                bounds(length, 0, 65536),
                either(
                    s.window(ptr, length), both(one("=", ptr, 0), one("=", length, 0))
                ),
            ),
            "result provenance",
        )
        yield End(s, add(mul(ptr, BASE), length))
    elif op == "return":
        need(not tool, "packed return required")
        (e,) = a
        yield End(s, expr(s, e, env))
    else:
        raise ValueError("unsupported reference statement")


def domain(row, proof, scope):
    env = {}
    for key, lo, hi in row:
        need(
            valid_name(key) not in env
            and type(lo) is int
            and type(hi) is int
            and LO <= lo <= hi <= HI,
            "input interval",
        )
        env[key] = proof.fresh((scope, key), lo, hi)
    return env


def relate(s, x, y, why):
    if isinstance(x, str) and not x.startswith("v"):
        s.require(x == y, why)
    else:
        s.require(one("=", x, y), why)


def compare(s, a, b, tag):
    s.require(len(a) == len(b), tag)
    for x, y in zip(a, b, strict=False):
        s.require(len(x) == len(y), tag)
        for p, q in zip(x, y, strict=False):
            relate(s, p, q, tag)


def instantiate(body, fees, used):
    # A billing placeholder may never affect a result, guard or location.
    op, *args = body
    if op == "charge":
        term = args[0]
        if type(term) is list and term[:1] == ["fee"]:
            _, k = term
            used.add(valid_name(k))
            args[0] = fees[k]
    if op == "if":
        args[1] = instantiate(args[1], fees, used)
    if op in ("charge", "let", "store", "alloc", "if"):
        args[-1] = instantiate(args[-1], fees, used)
    return [op, *args]


def closure(proof, spec, hints, w, entry):
    c.exact(spec, ["version", "revision", "abi", "params", "body", "states"])
    c.exact(
        hints, ["version", "heads", "summaries"] + (["fees"] if "fees" in hints else [])
    )
    fees = hints.get("fees", {})
    need(
        type(fees) is dict
        and type(hints["heads"]) is list
        and type(hints["summaries"]) is list,
        "hint grammar",
    )
    used = set()
    start = instantiate(spec["body"], fees, used)
    need(
        spec["version"] == hints["version"] == 1
        and type(spec["revision"]) is int
        and spec["revision"] > 0,
        "contract version",
    )
    need(
        spec["abi"] in ("scalar", "tool") and type(spec["params"]) is list,
        "contract ABI",
    )
    tool = spec["abi"] == "tool"
    base = w["globals"][0][2]
    arg = domain(spec["params"], proof, "inputs")
    if tool:
        need(
            list(arg) == ["n"]
            and spec["params"][0][1] >= 0
            and spec["params"][0][2] <= 4096,
            "input size",
        )
        arg = {"p": base, **arg}
    need(1 <= len(arg) <= 8, "input arity")
    world = World(proof, base, arg["n"] if tool else 0)
    world.require(one("<=", world.bump, 65536), "input layout")
    states = spec["states"]
    heads = {}
    mapping = {}
    need(type(states) is dict and len(states) <= 12, "state count")
    bodies = {k: instantiate(v["body"], fees, used) for k, v in states.items()}
    need(used == set(fees), "unused price")
    for h in hints["heads"]:
        c.exact(
            h,
            ["state", "pc", "locals", "steps"]
            + (["invariant"] if "invariant" in h else []),
        )
        pc = h["pc"]
        name = h["state"]
        need(
            type(pc) is int
            and pc >= 0
            and pc not in heads
            and name not in mapping
            and name in states,
            "cutpoint",
        )
        need(w["functions"][entry - 8]["code"][pc] == ["loop"], "loop pc")
        heads[pc] = h
        mapping[name] = pc
    need(set(states) == set(mapping), "missing loop binding")
    summaries = {}
    machine = Machine(w, entry, proof, heads, summaries)
    need(machine.sig(entry) == [["i64"] * len(arg), ["i64"]], "actual ABI")

    # The only allowed recursion is a pure scalar SCC. Each edge establishes
    # the entire callee domain and a strict rank decrease. A cyclic graph of
    # assumptions cannot discharge even one concrete recursive branch.
    assumptions = {}
    definitions = {}
    for item in hints["summaries"]:
        c.exact(item, ["index", "params", "rank", "value", "cost"])
        i = item["index"]
        need(
            type(i) is int and i in machine.flow and i not in definitions,
            "summary target",
        )
        need(machine.sig(i) == [["i64"] * len(item["params"]), ["i64"]], "summary type")
        definitions[i] = item

    def pure_summary(i, s, args, active):
        info = definitions[i]
        values = {}
        for (k, lo, hi), x in zip(info["params"], args, strict=True):
            s.require(bounds(x, lo, hi), "callee precondition")
            values[k] = x
        # Summary terms cannot read the call site's memory.
        isolated = replace(s, n=0, areas=(), writes=())
        rank = expr(isolated, info["rank"], values)
        if active[0] in assumptions:
            s.require(one("<", rank, assumptions[active[0]]), "recursive descent")
        else:
            need(active[0] not in definitions, "unranked recursive invocation")
        v = expr(isolated, info["value"], values)
        ticks = expr(isolated, info["cost"], values)
        return End(s.charged(ticks), v)

    for i in definitions:
        summaries[i] = lambda s, a, active, i=i: pure_summary(i, s, a, active)
    for i, info in definitions.items():
        args = domain(info["params"], proof, i)
        pure = World(proof, base, 0, site=f"summary {i}", pure=True)
        r = expr(pure, info["rank"], args)
        assumptions[i] = r
        pure.require(one(">=", r, 0), "negative rank")
        v = expr(pure, info["value"], args)
        ticks = expr(pure, info["cost"], args)
        pure.require(both(bounds(v), bounds(ticks, 0, HI)), "summary range")
        for done in machine.call(pure, i, list(args.values()), ()):
            end = done.world
            end.require(done.label is None and not end.changes, "pure summary")
            end.require(one("=", done.value, v), "recursive result")
            end.require(one("=", end.ticks, ticks), "recursive cost")
        del assumptions[i]

    localtypes = machine.sig(entry)[0] + w["functions"][entry - 8]["locals"]

    def bind(head, values, s):
        row = states[head["state"]]
        c.exact(row, ["params", "invariant", "rank", "areas", "body"])
        keys = row["params"]
        need(
            type(keys) is list and len(keys) == len(set(keys)) and len(keys) <= 24,
            "state variables",
        )
        need(all(valid_name(k) not in arg for k in keys), "state shadowing")
        env = {**arg, **dict(zip(keys, values, strict=True))}
        sizes = [expr(s, x, env) for x in row["areas"]]
        bindings = {}
        for reg, e in head["locals"]:
            need(
                type(reg) is int and 0 <= reg < len(localtypes) and reg not in bindings,
                "register binding",
            )
            bindings[reg] = expr(s, e, env)
        return env, sizes, bindings

    def match(out, model, prior):
        actual = out.world
        other = model.world
        s = replace(actual, guards=(*actual.guards, *other.guards))
        if False in s.guards:
            return
        proof.spend()
        s.require(one("=", actual.ticks, other.ticks), "cooperative cost")
        if heads:
            s.require(not actual.released, "loop region release")
        if tool or heads:
            compare(s, actual.changes, other.changes, "ordered heap effects")
        if model.label is None or out.label is None:
            s.require(
                model.label is None and out.label is None, "return versus continue"
            )
            if model.label is None and out.label is None:
                s.require(one("=", out.value, model.value), "wrong return")
                proof.edge(
                    s.guards,
                    prior if prior is not None else 0,
                    -1,
                    out.value,
                    model.value,
                    actual.ticks,
                    other.ticks,
                    False,
                )
            return
        need(model.label in mapping, "unknown successor")
        if out.label != mapping[model.label]:
            s.require(False, "wrong loop successor")
            return
        h = heads[out.label]
        row = states[model.label]
        env, sizes, bindings = bind(h, model.locals, s)
        for v in model.locals:
            s.require(bounds(v), "state range")
        compare(
            s,
            [(sz,) for _, sz in actual.areas],
            [(sz,) for sz in sizes],
            "allocation shape",
        )
        for j, v in bindings.items():
            s.require(one("=", out.locals[j], v), "state binding")
        s.require(pred(s, row["invariant"], env), "invariant preservation")
        if "invariant" in h:
            s.require(pred(s, h["invariant"], env), "cut invariant")
        rank = expr(s, row["rank"], env)
        s.require(one(">=", rank, 0), "negative successor rank")
        if prior is not None:
            s.require(one("<", rank, prior), "loop descent")
        proof.edge(
            s.guards,
            prior if prior is not None else add(rank, 1),
            rank,
            0,
            0,
            actual.ticks,
            other.ticks,
            True,
        )

    def run_model(s, b, env, limit):
        for z in step(s, b, env, tool):
            if z.label is None or limit == 1:
                yield z
            else:
                need(z.label in states, "unknown reference state")
                row = states[z.label]
                local = {**arg, **dict(zip(row["params"], z.locals, strict=True))}
                yield from run_model(z.world, bodies[z.label], local, limit - 1)

    def prove_paths(paths, s, b, env, limit, rank=None):
        def options(t, n):
            if type(n) is int:
                need(1 <= n <= 8, "step count")
                yield from run_model(t, b, env, n)
            else:
                op, condition, left, right = n
                need(op == "if", "step selection")
                guard = pred(t, condition, env)
                yield from options(t.assume(guard), left)
                yield from options(t.assume(neg(guard)), right)

        outputs = list(options(s, limit))
        need(outputs, "missing reference exits")
        for out in paths:
            for model in outputs:
                match(out, model, rank)

    # Do not let a summary stand in for the top-level body.
    if entry in definitions:
        need(not heads and not tool, "recursive entry shape")
        for (_, lo, hi), (_, a, b) in zip(
            spec["params"], definitions[entry]["params"], strict=True
        ):
            need(a <= lo <= hi <= b, "entry outside recursive domain")
        paths = [pure_summary(entry, world, list(arg.values()), (-1,))]
    else:
        paths = machine.call(world, entry, list(arg.values()), ())
    prove_paths(paths, world, start, arg, 1)
    for pc, h in heads.items():
        row = states[h["state"]]
        vals = [proof.fresh(("state", pc, k)) for k in row["params"]]
        s = world.annotate(f"loop {pc}")
        env, sizes, bindings = bind(h, vals, s)
        s = s.assume(pred(s, row["invariant"], env))
        if "invariant" in h:
            s = s.assume(pred(s, h["invariant"], env))
        rank = expr(s, row["rank"], env)
        s = s.assume(one(">=", rank, 0))
        for size in sizes:
            s = s.assume(
                both(bounds(size, 0, I32), one("<=", add(s.bump, size), 65536))
            )
            s = replace(s, areas=(*s.areas, (s.bump, size)))
        ls = tuple(
            bindings[j]
            if j in bindings
            else proof.fresh(
                ("unknown", pc, j), *([-(1 << 31), I32] if t == "i32" else [LO, HI])
            )
            for j, t in enumerate(localtypes)
        )
        paths = machine.paths(entry, pc, ls, s, (entry,), True)
        prove_paths(paths, s, bodies[h["state"]], env, h["steps"], rank)
    need(
        machine.used == set(heads) and proof.edges, "unused loop cut or missing result"
    )
    return machine
