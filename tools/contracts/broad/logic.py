"""Closed integer expressions and finite path obligations for the Stage E model.

All strings in generated goals are locally numbered variables or fixed operators.
No source spelling, proof text, path or disassembler comment becomes Lean input.
"""

import resource
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import contract as c

need = c.need
LO = -(1 << 63)
HI = (1 << 63) - 1
I32 = (1 << 31) - 1
BASE = 1 << 32


def add(x, y):
    if type(x) is int:
        if type(y) is int:
            return x + y
        x, y = y, x
    if y == 0:
        return x
    if isinstance(x, tuple) and x[0] == "+" and type(x[2]) is int and type(y) is int:
        return add(x[1], x[2] + y)
    return ("+", x, y)


def mul(x, y):
    if type(y) is int:
        x, y = y, x
    need(type(x) is int, "nonlinear product")
    if x == 0 or x == 1 or type(y) is int:
        return 0 if not x else y if x == 1 else x * y
    return ("*", x, y)


def sub(x, y):
    return 0 if x == y else add(x, -y) if type(y) is int else ("-", x, y)


def one(op, x, y):
    need(op in ("=", "!=", "<", "<=", ">", ">="), "comparison")
    if x == y or (type(x) is int and type(y) is int):
        return {
            "=": x == y,
            "!=": x != y,
            "<": False if x == y else x < y,
            "<=": True if x == y else x <= y,
            ">": False if x == y else x > y,
            ">=": True if x == y else x >= y,
        }[op]
    return (op, x, y)


def neg(v):
    if type(v) is bool:
        return not v
    if v[0] == "not":
        return v[1]
    return ("not", v)


def join(op, parts):
    identity = op == "and"
    terms = []
    for x in parts:
        if x is not identity:
            if x is (not identity):
                return not identity
            terms.append(x)
    return identity if not terms else terms[0] if len(terms) == 1 else (op, *terms)


def both(*parts):
    return join("and", parts)


def either(*parts):
    return join("or", parts)


def bounds(x, low=LO, high=HI):
    return both(one(">=", x, low), one("<=", x, high))


def choose(cond, x, y):
    if cond is True or x == y:
        return x
    if cond is False:
        return y
    return ("ite", cond, x, y)


def truth(x):
    if isinstance(x, tuple) and x[0] == "ite" and x[2:] == (1, 0):
        return x[1]
    return one("!=", x, 0)


def quot(x, y, rem=False):
    need(type(y) is int and y > 0, "division requires positive constant")
    return (x % y if rem else x // y) if type(x) is int else ("%" if rem else "/", x, y)


def lean(expr, variables, budget, level=0):
    budget[0] -= 1
    need(budget[0] >= 0 and level <= 96, "expression expansion")
    if type(expr) is bool:
        return str(expr)
    if type(expr) is int:
        need(expr.bit_length() <= 192, "constant range")
        return "(" + str(expr) + " : Int)"
    if isinstance(expr, str):
        need(
            expr.startswith("v") and expr[1:].isascii() and expr[1:].isdigit(),
            "internal name",
        )
        variables.add(expr)
        return expr
    op, *args = expr
    xs = [lean(a, variables, budget, level + 1) for a in args]
    if op == "ite":
        return f"(if {xs[0]} then {xs[1]} else {xs[2]})"
    if op == "not":
        return f"(¬ {xs[0]})"
    token = {"!=": "≠", "and": "∧", "or": "\u2228", ">=": "≥", "<=": "≤"}.get(op, op)
    need(
        token in ["=", "≠", "∧", "\u2228", "≥", "≤", "<", ">", "+", "-", "*", "/", "%"],
        "internal operator",
    )
    return "(" + (" " + token + " ").join(xs) + ")"


class Theory:
    def __init__(self):
        self.names = {}
        self.domains = {}
        self.rules = {}
        self.sites = set()
        self.edges = []
        self.work = 0

    def spend(self, amount=1):
        self.work += amount
        need(self.work <= 50000, "symbolic work limit")
        if sys.platform == "darwin" and self.work % 128 == 0:
            need(
                resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < 1024**3,
                "renderer memory limit",
            )

    def fresh(self, key, lo=LO, hi=HI):
        if key not in self.names:
            name = "v" + str(len(self.names))
            self.names[key] = name
            self.domains[name] = bounds(name, lo, hi)
        return self.names[key]

    def require(self, guards, claim, site):
        self.spend()
        self.sites.add(site)
        if claim is True or False in guards or claim in guards:
            return
        guard = tuple(dict.fromkeys(g for g in guards if g is not True))
        need(len(guard) <= 96 and len(self.rules) <= 512, "obligation limit")
        self.rules.setdefault(guard, {}).setdefault(claim, site)

    def edge(self, guards, before, after, real, spec, cost, price, more):
        if False not in guards:
            need(len(self.edges) < 256, "path limit")
            self.edges.append((guards, (before, after, real, spec, cost, price, more)))

    def text(self):
        goals = []
        for assumptions, claims in self.rules.items():
            variables = set()
            budget = [8000]
            predicate = lean(both(*claims), variables, budget)
            hypotheses = [lean(x, variables, budget) for x in assumptions]
            if variables:
                names = sorted(variables)
                hypotheses = [
                    lean(self.domains[k], variables, budget) for k in names
                ] + hypotheses
                prefix = "∀ (" + " ".join(names) + " : Int), "
            else:
                prefix = ""
            body = prefix + " → ".join([*hypotheses, predicate])
            goals.append((list(claims.values()), body))
        return goals
