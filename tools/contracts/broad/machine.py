"""Symbolically execute complete block paths of the validated integer module.

Cutpoints occur only on an empty operand stack. Fresh locals are unconstrained
unless the predecessor established their binding. Every slow/unsupported edge
is an outstanding False obligation, never an assumed-unreachable edge.
"""

from dataclasses import dataclass, replace

from logic import (
    I32,
    add,
    both,
    bounds,
    choose,
    either,
    mul,
    need,
    neg,
    one,
    quot,
    sub,
    truth,
)


@dataclass(frozen=True)
class World:
    proof: object
    origin: int
    n: object
    guards: tuple = ()
    areas: tuple = ()
    writes: tuple = ()
    changes: tuple = ()
    ticks: object = 0
    released: bool = False
    pure: bool = False
    site: str = "entry"

    def assume(self, fact):
        return replace(self, guards=self.guards + (() if fact is True else (fact,)))

    def require(self, fact, why):
        self.proof.require(self.guards, fact, self.site + "/" + why)

    def annotate(self, site):
        return replace(self, site=site)

    def event(self, *xs):
        return replace(self, changes=(*self.changes, (*xs, self.ticks)))

    def charged(self, amount):
        return replace(self, ticks=add(self.ticks, amount))

    @property
    def bump(self):
        return add(*self.areas[-1]) if self.areas else add(self.origin, self.n)

    def alloc(self, size):
        self.require(not self.released, "reuse after region release")
        at = self.bump
        self.require(bounds(size, 0, I32), "allocation size")
        self.require(one("<=", add(at, size), 65536), "allocation limit")
        need(len(self.areas) < 64, "allocation count")
        return replace(
            self.event("alloc", at, size), areas=(*self.areas, (at, size))
        ), at

    def restore(self, addr):
        if addr == self.bump:
            return self
        # Reclamation is stack-shaped. A value cannot authorize an arbitrary
        # BUMP_PTR write. Discard prior cells of every released allocation.
        starts = [start for start, _ in self.areas]
        if addr not in starts:
            self.require(False, "region boundary")
            return self
        i = starts.index(addr)
        return replace(
            self.event("release", addr),
            areas=self.areas[:i],
            released=True,
            writes=tuple(t for t in self.writes if t[0] < i),
        )

    def window(self, addr, length, write=False):
        pool = list(self.areas)
        if not write:
            pool.append((self.origin, self.n))
        return either(
            *(
                both(
                    one(">=", addr, start),
                    one("<=", add(addr, length), add(start, size)),
                )
                for start, size in pool
            )
        )

    def store(self, addr, width, v):
        self.require(self.window(addr, width, True), "exclusive store")
        # A write may never straddle allocations. Remember its allocation
        # for region replay. More general address selection needs a proof.
        slot = next(
            (
                j
                for j, (p, _) in reversed(list(enumerate(self.areas)))
                if addr == p
                or (
                    type(addr) is int
                    and type(p) is int
                    and type(self.areas[j][1]) is int
                    and p <= addr < p + self.areas[j][1]
                )
            ),
            None,
        )
        if slot is None:
            slot = len(self.areas) - 1
        if slot < 0:
            self.require(False, "missing allocation")
            return self
        start, size = self.areas[slot]
        self.require(
            both(one(">=", addr, start), one("<=", add(addr, width), add(start, size))),
            "write provenance",
        )
        if width == 1:
            self.require(bounds(v, 0, 255), "byte narrowing")
        else:
            self.require(
                bounds(v, -(1 << (8 * width - 1)), (1 << (8 * width - 1)) - 1),
                "word narrowing",
            )
        return replace(
            self.event("store", addr, width, v),
            writes=(*self.writes, (slot, addr, width, v)),
        )

    def load(self, addr, width=1, signed=False):
        self.require(self.window(addr, width), "read provenance")
        # Full-word writes are retained as signed values. Reject a partial
        # overlap or a change of representation without a layout rule.
        for _, p, w, v in reversed(self.writes):
            if p == addr and width == w:
                if width == 1 and signed:
                    self.require(bounds(v, 0, 127), "signed byte")
                return v
            self.require(
                either(one("<=", add(p, w), addr), one("<=", add(addr, width), p)),
                "load alignment",
            )
        if width != 1:
            self.require(False, "uninitialized word")
            return 0
        x = self.proof.fresh(("byte", addr), 0, 255)
        return choose(one("<", x, 128), x, sub(x, 256)) if signed else x


def binary(s, kind, x, y):
    typ, op = kind.split(".")
    bits = 32 if typ == "i32" else 64
    top = 1 << (bits - 1)
    key = op.split("_")[0]
    if op.endswith("_u"):
        # For a comparison, map negative signed representatives to their
        # unsigned residue before comparing. No implicit narrowing.
        x = choose(one("<", x, 0), add(x, 2 * top), x)
        y = choose(one("<", y, 0), add(y, 2 * top), y)
    if key in ("lt", "le", "gt", "ge", "eq", "ne"):
        rel = {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "=", "ne": "!="}[key]
        return choose(one(rel, x, y), 1, 0)
    if op in ("and", "or", "xor"):
        if type(x) is int and type(y) is int:
            return {"and": x & y, "or": x | y, "xor": x ^ y}[op]
        if op == "and" and type(y) is int and 0 < y < top and y & (y + 1) == 0:
            return quot(x, y + 1, True)
        s.require(both(bounds(x, 0, 1), bounds(y, 0, 1)), "Boolean operands")
        return choose(
            {
                "and": both(truth(x), truth(y)),
                "or": either(truth(x), truth(y)),
                "xor": one("!=", x, y),
            }[op],
            1,
            0,
        )
    if op == "add":
        v = add(x, y)
    elif op == "sub":
        v = sub(x, y)
    elif op == "mul":
        v = mul(x, y)
    elif key in ("div", "rem"):
        need(type(y) is int and 0 < y < top, "constant divisor")
        s.require(one(">=", x, 0), "nonnegative dividend")
        v = quot(x, y, key == "rem")
    elif key in ("shl", "shr"):
        need(type(y) is int and 0 <= y < bits, "shift count")
        s.require(one(">=", x, 0), "shift operand")
        v = mul(x, 1 << y) if key == "shl" else quot(x, 1 << y)
    else:
        raise ValueError("unsupported integer operation")
    s.require(bounds(v, -top, top - 1), "arithmetic overflow")
    return v


def jumps(code):
    stack = []
    ends = {}
    alt = {}
    scopes = {}
    for pos, op in enumerate(code):
        k = op[0]
        scopes[pos] = tuple(stack)
        if k in ("if", "block", "loop"):
            stack.append(pos)
        elif k == "else":
            need(code[stack[-1]] == ["if"] and stack[-1] not in alt, "else")
            alt[stack[-1]] = pos
        elif k == "end":
            if not stack:
                need(pos == len(code) - 1, "early end")
            else:
                ends[stack.pop()] = pos
    need(not stack and code[-1] == ["end"], "unterminated function")
    targets = {}
    for pos, scope in scopes.items():
        targets[pos] = [
            i if code[i][0] == "loop" else ends[i] + 1 for i in reversed(scope)
        ]
    return ends, alt, targets


@dataclass(frozen=True)
class End:
    world: World
    value: object
    label: object = None
    locals: tuple = ()


class Machine:
    def __init__(self, w, entry, proof, heads, summaries):
        self.w, self.entry, self.proof = w, entry, proof
        self.heads, self.summaries = heads, summaries
        self.flow = {8 + i: jumps(f["code"]) for i, f in enumerate(w["functions"])}
        self.used = set()
        self.targets = set()
        self.visited = set()

    def sig(self, i):
        return self.w["types"][self.w["functions"][i - 8]["type"]]

    def call(self, s, i, args, active):
        need(
            8 <= i < 8 + len(self.flow) and len(active) < 24,
            "function target or nesting",
        )
        signature = self.sig(i)
        need(len(args) == len(signature[0]), "call arity")
        self.targets.add(i)
        if i in self.summaries and active:
            yield self.summaries[i](s, args, active)
            return
        need(i not in active, "recursion requires decreasing contract")
        loc = tuple(args) + (0,) * len(self.w["functions"][i - 8]["locals"])
        yield from self.paths(i, 0, loc, s, (*active, i))

    def paths(self, i, start, loc, s, active, resume=False):
        code = self.w["functions"][i - 8]["code"]
        ends, alts, targets = self.flow[i]
        arity = len(self.sig(i)[1])
        todo = [(start, loc, (), s, resume)]
        while todo:
            pc, locals_, stack, state, first = todo.pop()
            ls = list(locals_)
            st = list(stack)
            while True:
                self.proof.spend()
                if False in state.guards:
                    break
                need(
                    len(todo) < 512 and len(state.guards) <= 96 and len(st) <= 512,
                    "path expansion",
                )
                self.visited.add((i, pc))
                inst, *data = code[pc]
                at = pc
                pc += 1
                state = state.annotate(f"function {i} op {at}")
                if state.pure:
                    need(
                        not (
                            inst.startswith("global.")
                            or ".load" in inst
                            or ".store" in inst
                            or (inst == "call" and data == [4])
                        ),
                        "memory-dependent summary",
                    )
                if (
                    inst == "loop"
                    and not first
                    and i == self.entry
                    and at in self.heads
                ):
                    need(
                        len(active) == 1
                        and i == self.entry
                        and at in self.heads
                        and not st,
                        "unbound loop",
                    )
                    self.used.add(at)
                    yield End(state, None, at, tuple(ls))
                    break
                first = False
                if inst in ("block", "loop", "nop"):
                    if inst == "loop" and not (i == self.entry and at in self.heads):
                        # Only a fully explored, statically finite unrolling can finish.
                        need(self.proof.work < 12000, "loop needs a cutpoint")
                    continue
                if inst == "end" and pc < len(code):
                    continue
                if inst in ("return", "end"):
                    need(len(st) == arity, "result stack")
                    yield End(state, st[-1] if st else None)
                    break
                if inst == "unreachable":
                    state.require(False, "reachable trap")
                    break
                if inst == "drop":
                    st.pop()
                elif inst == "if":
                    cond = truth(st.pop())
                    need(not st, "condition stack")
                    todo.append(
                        (
                            alts.get(at, ends[at]) + 1,
                            tuple(ls),
                            (),
                            state.assume(neg(cond)),
                            False,
                        )
                    )
                    state = state.assume(cond)
                elif inst == "else":
                    need(not st, "merge stack")
                    pc = ends[next(h for h, v in alts.items() if v == at)] + 1
                elif inst in ("br", "br_if", "br_table"):
                    choice = st.pop() if inst != "br" else None
                    need(not st, "branch stack")
                    if inst == "br_table":
                        labels, default = data
                        need(len(labels) <= 64, "branch table")
                        for j, index in enumerate(labels):
                            todo.append(
                                (
                                    targets[at][index],
                                    tuple(ls),
                                    (),
                                    state.assume(one("=", choice, j)),
                                    False,
                                )
                            )
                        state = state.assume(neg(bounds(choice, 0, len(labels) - 1)))
                        pc = targets[at][default]
                    else:
                        if inst == "br_if":
                            cond = truth(choice)
                            todo.append(
                                (pc, tuple(ls), (), state.assume(neg(cond)), False)
                            )
                            state = state.assume(cond)
                        pc = targets[at][data[0]]
                elif inst == "select":
                    cond, y, x = st.pop(), st.pop(), st.pop()
                    st.append(choose(truth(cond), x, y))
                elif inst == "local.get":
                    st.append(ls[data[0]])
                elif inst == "local.set":
                    ls[data[0]] = st.pop()
                elif inst == "local.tee":
                    ls[data[0]] = st[-1]
                elif inst == "global.get":
                    st.append(state.bump)
                elif inst == "global.set":
                    state = state.restore(st.pop())
                elif inst == "memory.size":
                    st.append(1)
                elif inst == "call" and data == [0]:
                    amount = st.pop()
                    state.require(one("=", amount, 1), "unit debit")
                    state = state.charged(amount)
                elif inst == "call" and data == [4]:
                    state, p = state.alloc(st.pop())
                    st.append(p)
                elif inst in ("call", "call_indirect"):
                    target = data[0]
                    if inst == "call_indirect":
                        idx = st.pop()
                        need(
                            data[1] == 0
                            and type(idx) is int
                            and 0 <= idx < len(self.w["elements"]),
                            "unresolved indirect call",
                        )
                        target = self.w["elements"][idx]
                        need(
                            self.sig(target) == self.w["types"][data[0]],
                            "indirect type",
                        )
                    need(target >= 8, "non-guest call")
                    count = len(self.sig(target)[0])
                    args = [st.pop() for _ in range(count)][::-1]
                    for done in self.call(state, target, args, active):
                        need(done.label is None, "call cut")
                        frame = tuple(st) if done.value is None else (*st, done.value)
                        todo.append((pc, tuple(ls), frame, done.world, False))
                    break
                elif inst in ("i32.const", "i64.const"):
                    st.append(data[0])
                elif inst.endswith(".eqz"):
                    st.append(choose(neg(truth(st.pop())), 1, 0))
                elif inst == "i32.wrap_i64":
                    state.require(bounds(st[-1], -(1 << 31), I32), "32-bit narrowing")
                elif inst == "i64.extend_i32_u":
                    state.require(bounds(st[-1], 0, I32), "unsigned extension")
                elif inst == "i64.extend_i32_s":
                    pass
                elif ".load" in inst or ".store" in inst:
                    write = ".store" in inst
                    size = inst.split("store" if write else "load")[1].split("_")[0]
                    size = int(size or inst[1:3]) // 8
                    if write:
                        v = st.pop()
                    x = st.pop()
                    state.require(one(">=", x, 0), "address wrap")
                    addr = add(x, data[1])
                    if write:
                        state = state.store(addr, size, v)
                    else:
                        v = state.load(addr, size, inst.endswith("_s"))
                        if inst.endswith("_u") and size > 1:
                            state.require(one(">=", v, 0), "zero extension")
                        st.append(v)
                else:
                    y, x = st.pop(), st.pop()
                    st.append(binary(state, inst, x, y))
