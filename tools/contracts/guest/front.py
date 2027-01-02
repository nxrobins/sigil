"""Check the closed contract grammar against the live compiler observations.

A separate grammar elaborates the reviewed term into declarations, bindings
and statements. A small source parser must recover that tree exactly. From
the tree we independently derive the types, CFG, operand order and debit
sites. Comparing the *whole* images includes dead branches and unused helpers.
"""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import contract as c
import slices

# No imports, effects, regions, type variables, captures, coercions or aliases.
# Inputs are validated by the same bounded grammar used in the core checker.
PRECEDENCE = {
    "||": 1,
    "&&": 2,
    "==": 3,
    "!=": 3,
    "<": 4,
    ">": 4,
    "<=": 4,
    ">=": 4,
    "+": 5,
    "-": 5,
    "*": 6,
}
TOKENS = re.compile(r"[a-z][a-z0-9_]*|[0-9]+|->|==|!=|<=|>=|\+=|&&|\|\||\S")


def same(actual, expected, stage):
    # Distinguish integer register IDs from JSON booleans.
    c.need(c.canonical(actual) == c.canonical(expected), stage)


class Parser:
    """Parse only the independently rendered, single-module source fragment."""

    def __init__(self, text):
        self.tokens = TOKENS.findall(text)[::-1]
        c.need(len(self.tokens) <= c.LIMIT, "source tokens")

    def get(self):
        c.need(self.tokens, "source EOF")
        return self.tokens.pop()

    def eat(self, token):
        if self.tokens and self.tokens[-1] == token:
            self.get()
            return True
        return False

    def expect(self, token):
        c.need(self.eat(token), "source syntax")

    def expr(self, minimum=0):
        token = self.get()
        if token == "(":
            value = self.expr()
            self.expect(")")
        elif token == "!":
            value = ["!", self.expr(7)]
        elif token == "-":
            value = -int(self.get())
        elif token.isdecimal():
            value = int(token)
        elif self.eat("("):
            args = [self.expr()]
            while self.eat(","):
                args.append(self.expr())
            self.expect(")")
            value = ["call", token, *args]
        else:
            value = token
        while self.tokens and PRECEDENCE.get(self.tokens[-1], -1) >= minimum:
            op = self.get()
            value = [op, value, self.expr(PRECEDENCE[op] + 1)]
        return value

    def block(self):
        self.expect("{")
        rows = []
        while not self.eat("}"):
            if self.eat("if"):
                test, yes = self.expr(), self.block()
                rows.append(["if", test, yes, self.block() if self.eat("else") else []])
            elif self.eat("while"):
                rows.append(["while", self.expr(), self.block()])
            else:
                if self.eat("return"):
                    rows.append(["return", self.expr()])
                elif self.eat("let"):
                    mutable, name = self.eat("mut"), self.get()
                    self.expect("=")
                    rows.append(["let", name, mutable, self.expr()])
                else:
                    name = self.get()
                    if self.eat("+="):
                        value = ["+", name, self.expr()]
                    else:
                        self.expect("=")
                        value = self.expr()
                    rows.append(["set", name, value])
                self.expect(";")
        return rows

    def parse(self):
        for token in ["module", "tool", ";"]:
            self.expect(token)
        functions = []
        while self.tokens:
            public = self.eat("pub")
            self.expect("fn")
            name = self.get()
            self.expect("(")
            params = []
            while True:
                params.append(self.get())
                self.expect(":")
                self.expect("i64")
                if not self.eat(","):
                    break
            self.expect(")")
            self.expect("->")
            self.expect("i64")
            functions.append([name, public, params, self.block()])
        return functions


def elaborate(p):
    """The source interpretation of the core. Never read compiler records here."""

    def expr(e):
        if not isinstance(e, list):
            return e
        if e[0] == "call":
            return ["call", "contractfn_" + e[1], *map(expr, e[2:])]
        return [e[0], *map(expr, e[1:])]

    keyed = p.get("input") == "keyed"
    base = ["+", "p", 1] if keyed else "p"

    def result(e, target="return"):
        if isinstance(e, list) and e[0] == "if":
            return [["if", expr(e[1]), result(e[2], target), result(e[3], target)]]
        value = expr(e)
        if target == "update":
            return [["set", "a", value]]
        if target == "output" and p["output"] == "prefix":
            value = ["+", ["*", base, 4294967296], value]
        elif target == "output" and p["output"] == "suffix":
            value = ["+", ["*", ["+", base, value], 4294967296], ["-", "n", value]]
        return [["return", value]]

    defs = [
        ["contractfn_" + f["name"], False, f["params"], result(f["body"])]
        for f in p["helpers"]
    ]
    if p["kind"] == "scalar":
        return [*defs, [p["entry"], True, p["params"], result(p["body"])]]

    fold = p["fold"]
    rows = [["if", ["<", "size", 1], [["return", 0]], []]] if keyed else []
    rows.extend(
        [
            ["let", "n", False, ["-", "size", 1] if keyed else "size"],
            ["let", "key", False, ["call", "load8", "p"] if keyed else 0],
            ["let", "i", True, 0],
            ["let", "a", True, 0],
        ]
    )
    step = [
        ["let", "b", False, ["call", "load8", ["+", base, "i"]]],
        ["if", expr(fold["stop"]), result(fold["hit"], "output"), []],
        *result(fold["next"], "update"),
        ["set", "i", ["+", "i", 1]],
    ]
    cond = ["<", "i", "n"]
    body = step if p["width"] == 1 else [*step, ["if", cond, step, []]]
    rows.append(["while", cond, body])
    rows.extend(result(fold["finish"], "output"))
    return [*defs, [p["entry"], True, ["p", "size"], rows]]


def typed(decls):
    arity = {}

    def term(e, scope):
        if type(e) is str:
            c.need(e in scope, "typed unresolved binding")
            return ["i64", e]
        if type(e) is int:
            return ["i64", e]
        op, *args = e
        if op == "call":
            name, *actuals = args
            c.need(arity.get(name) == len(actuals), "typed unresolved call")
            return ["i64", ["call", "tool::" + name, [term(a, scope) for a in actuals]]]
        if op == "!":
            return ["bool", ["==", term(args[0], scope), ["bool", False]]]
        return [
            "i64" if op in {"+", "-", "*"} else "bool",
            [op, *[term(a, scope) for a in args]],
        ]

    def block(stmts, scope):
        scope = set(scope)
        out = []
        returns = False
        for tag, *args in stmts:
            c.need(not returns, "typed unreachable statement")
            if tag == "let":
                name, mutable, e = args
                if isinstance(e, list) and e[:2] == ["call", "load8"]:
                    value = ["i64", ["load8", term(e[2], scope)]]
                else:
                    value = term(e, scope)
                out.append([tag, name, mutable, "i64", value])
                scope.add(name)
            elif tag == "set":
                name, e = args
                c.need(name in scope and name in ("a", "i"), "typed mutation")
                # Both mutable scan cells are initialized by literal zero.
                # The compiler retains its literal type on the lvalue only.
                out.append([tag, [["lit", 0], name], term(e, scope)])
            elif tag == "return":
                out.append([tag, term(args[0], scope)])
                returns = True
            elif tag == "while":
                out.append([tag, term(args[0], scope), block(args[1], scope)])
            else:
                c.need(tag == "if", "typed statement")
                test = term(args[0], scope)
                yes, no = block(args[1], scope), block(args[2], scope)
                out.append([tag, test, yes, no])
                returns = yes[0] and no[0]
        return [returns, out]

    output = []
    for name, public, params, body in decls:
        c.need(name not in arity, "typed duplicate definition")
        result = block(body, params)
        c.need(result[0], "typed missing result")
        output.append(
            dict(
                name="tool::" + name,
                export="tool__" + name,
                public=public,
                params=params,
                body=result,
            )
        )
        arity[name] = len(params)
    return output


def logical(stmts):
    """Materialize a Boolean temp and evaluate the RHS on one path only."""
    names = iter(range(c.LIMIT))

    def guard(typed_expr, prelude):
        t, e = typed_expr
        if not isinstance(e, list):
            return typed_expr
        if e[0] in ("call", "load8"):
            return typed_expr
        op, x, y = e
        left = guard(x, prelude)
        if op not in ("&&", "||"):
            return [t, [op, left, guard(y, prelude)]]
        branch = []
        right = guard(y, branch)
        local = "$" + str(next(names))
        ref = ["bool", local]
        prelude.append(["let", local, True, "bool", ["bool", op == "||"]])
        branch.append(["set", ref, right])
        jump = [False, branch]
        skip = [False, []]
        yes, no = (jump, skip) if op == "&&" else (skip, jump)
        prelude.append(["if", left, yes, no])
        return ref

    # Only guards may contain Boolean expressions. The sole loop test is i<n.
    acc = []
    for s in stmts:
        if s[0] == "if":
            acc.append(["if", guard(s[1], acc), s[2], s[3]])
        else:
            acc.append(s)
    return acc


class Graph:
    """Dense local allocation and a continuation for each non-returning block."""

    def __init__(self, f):
        self.types = ["i64"] * len(f["params"])
        self.blocks = []
        env = {name: i for i, name in enumerate(f["params"])}
        self.lower(f["body"][1], env, self.reserve(), None)
        self.image = dict(
            name=f["name"],
            export=f["export"],
            public=f["public"],
            params=len(f["params"]),
            types=self.types,
            blocks=self.blocks,
        )

    def reserve(self):
        c.need(len(self.blocks) < 256, "a0 block count")
        self.blocks.append([])
        return len(self.blocks) - 1

    def fresh(self, t):
        self.types.append(t)
        return len(self.types) - 1

    def expression(self, term, ops, env, dst=None):
        t, e = term
        if dst is None and isinstance(e, str):
            return env[e]
        if dst is None:
            dst = self.fresh(t)
        if type(e) is int:
            row = ["const", dst, e]
        elif type(e) is bool:
            row = ["bool", dst, e]
        elif type(e) is str:
            row = ["copy", dst, env[e]]
        elif e[0] == "call":
            row = ["call", dst, e[1], [self.expression(x, ops, env) for x in e[2]]]
        else:
            row = [e[0], dst, *[self.expression(x, ops, env) for x in e[1:]]]
        ops.append(row)
        return dst

    def lower(self, stmts, env, bid, cont):
        env = dict(env)
        stmts = logical(stmts)
        ops = self.blocks[bid]
        for index, (tag, *args) in enumerate(stmts):
            if tag == "return":
                ops.append(["return", self.expression(args[0], ops, env)])
                return
            if tag == "let":
                name, _, t, e = args
                dst = self.fresh(t)
                self.expression(e, ops, env, dst)
                env[name] = dst
            elif tag == "set":
                self.expression(args[1], ops, env, env[args[0][1]])
            elif tag == "while":
                test, body, done = self.reserve(), self.reserve(), self.reserve()
                ops.append(["jump", test])
                cond = self.expression(args[0], self.blocks[test], env)
                self.blocks[test].append(["loop", cond, body, done])
                self.lower(args[1][1], env, body, test)
                ops = self.blocks[done]
            else:
                c.need(tag == "if", "a0 statement")
                cond = self.expression(args[0], ops, env)
                yes, no = self.reserve(), self.reserve()
                more = index + 1 < len(stmts)
                tail = self.reserve() if more else cont
                ops.append(["branch", cond, yes, no, tail])
                self.lower(args[1][1], env, yes, tail)
                self.lower(args[2][1], env, no, tail)
                if not more:
                    return
                ops = self.blocks[tail]
        c.need(cont is not None, "a0 fallthrough")
        ops.append(["jump", cont])


def meter(graphs):
    """Check the actual charge placement and the distinct static recommendation."""
    charges = {}
    out = []
    for f in graphs:
        blocks = []
        cost = 0
        for block in f["blocks"]:
            row = []
            for op in block:
                if op[0] in ("call", "loop"):
                    row.append(["fuel", 1])
                    cost += 1
                    if op[0] == "call":
                        cost += charges[op[2]]
                row.append(op)
            blocks.append(row)
        charges[f["name"]] = min(2**40, cost)
        out.append(dict(f, blocks=blocks))
    return out, 128 + 8 * min(2**40, sum(charges.values()))


def validate(program, capture):
    """No artifact hashes or accepted-result flags participate in this check."""
    c.need(type(capture) is dict, "source capture")
    src = slices.render(program).decode("ascii")
    same(capture.get("source"), src, "source bytes")
    rows = Parser(src).parse()
    same(rows, elaborate(program), "source elaboration")
    declarations = typed(rows)
    same(capture.get("typed"), declarations, "typed declarations")
    same(capture.get("desugared"), declarations, "desugared identity")
    graphs = [Graph(f).image for f in declarations]
    same(capture.get("a0"), graphs, "a0 graph")
    # The only memory access in this grammar is an immutable byte read from
    # the input slice. There are no frames or rewritten allocations.
    same(capture.get("a1"), graphs, "a1 memory identity")
    metered, budget = meter(graphs)
    same(capture.get("a2"), metered, "a2 metered graph")
    same(capture.get("fuel_budget"), budget, "a2 budget recommendation")
