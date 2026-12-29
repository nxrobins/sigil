"""Read the arithmetic fragment of pinned SpecTec as closed expression data."""

import re

from baseline import require

TOKEN = re.compile(r"\$signed_|\$\(|/\x5c|[A-Za-z0-9_]+|<=|>=|[-+*\\^(),=<>]")
BINARY = {
    "+": (1, "add"),
    "-": (1, "sub"),
    "*": (2, "mul"),
    "\\": (2, "mod"),
    "^": (3, "pow"),
}
COMPARE = {"<": "lt", "<=": "le", "=": "eq", ">": "lt", ">=": "le"}


class Parser:
    """Partial parser for integer expressions, comparisons and conjunction."""

    def __init__(self, source, args, *, signed=False):
        self.tokens = TOKEN.findall(source)
        require("".join(self.tokens) == "".join(source.split()), "unknown token")
        self.tokens.reverse()
        self.env = dict(zip(args, (".width", ".left", ".right"), strict=False))
        self.signed = signed

    def peek(self):
        return self.tokens[-1] if self.tokens else ""

    def take(self, expected):
        require(self.peek() == expected, f"expected {expected}")
        self.tokens.pop()

    def expr(self, minimum=1):
        require(self.tokens, "missing operand")
        op = self.tokens.pop()
        if op in {"(", "$("}:
            result = self.expr()
            self.take(")")
        elif op == "$signed_" and self.signed:
            self.take("(")
            n = self.expr()
            self.take(",")
            value = self.expr()
            self.take(")")
            result = f"(.signed {n} {value})"
        elif op.isdecimal():
            result = f"(.lit {int(op)})"
        else:
            require(op in self.env, "unbound operand")
            result = self.env[op]
        while self.peek() in BINARY:
            prec, symbol = BINARY[self.peek()]
            if prec < minimum:
                break
            infix = self.tokens.pop()
            rhs = self.expr(prec if infix == "^" else prec + 1)
            result = f"(.{symbol} {result} {rhs})"
        return result

    def test(self):
        left = self.expr()
        parts = []
        while self.peek() in COMPARE:
            op = self.tokens.pop()
            right = self.expr()
            x, y = (right, left) if op.startswith(">") else (left, right)
            parts.append(f"(.{COMPARE[op]} {x} {y})")
            left = right
        require(parts, "missing comparison")
        if self.peek() == "/\\":
            self.take("/\\")
            parts.append(self.test())
        result = parts.pop()
        for part in reversed(parts):
            result = f"(.both {part} {result})"
        return result

    def complete(self, *, test=False):
        result = self.test() if test else self.expr()
        require(not self.tokens, "trailing symbols")
        return result


def clause(source, args):
    result, guard = re.split(r"\s+-- if\s+", source)
    require(guard.startswith("$(") and guard.endswith(")"), "guard")
    body = Parser(result, args).complete()
    condition = Parser(guard[2:-1], args).complete(test=True)
    return f"⟨{body}, {condition}⟩"


def extract(sources):
    binary, numbers, types = (sources[key] for key in ["5.1", "3.1", "1.2"])
    lines = ["namespace Equation", ""]

    def definition(name, kind, value):
        lines.append(f"def {name} : {kind} := {value}")

    def matches(text, pattern):
        return re.findall("^" + pattern + "$", text, re.MULTILINE)

    def unique(text, pattern):
        (value,) = matches(text, pattern)
        return value

    def exact(text, line):
        unique(text, re.escape(line))

    for bits in ["32", "64"]:
        exact(binary, f"grammar Bu{bits} : u{bits} = BuN({bits})")
        exact(binary, f"grammar Bi{bits} : i{bits} = BiN({bits})")
        width = unique(types, rf"def \$size\(I{bits}\) = (\d+)")
        definition(f"size{bits}", "Nat", int(width))
    exact(binary, "grammar Bbyte : byte = 0x00 | ... | 0xFF")
    unique(binary, r"  \| i:BsN\(N\) +=> \$inv_signed_\(N, i\)")
    for grammar, tail, prefix in [("BuN", "m", "unsigned"), ("BsN", "i", "signed")]:
        block = unique(binary, rf"grammar {grammar}\(N\)[^\n]*\n((?:  \| [^\n]+\n)+)")
        cases = matches(block, r"  \| n:Bbyte +=> (.*)")
        require(len(cases) == (1 if grammar == "BuN" else 2), "terminal groups")
        definition(prefix + "Last", "Clause", clause(cases[0], ["N", "n"]))
        width, group = unique(
            block, rf"  \| n:Bbyte {tail}:{grammar}\(\(\$\(([^)]+)\)\)\) => (.*)"
        )
        definition(prefix + "Width", "Expr", Parser(width, ["N"]).complete())
        definition(prefix + "More", "Clause", clause(group, ["N", "n", tail]))

    pos, neg = matches(numbers, r"def \$signed_\(N, i\) = (.+)")
    inv, _ = matches(numbers, r"def \$inv_signed_\(N, i\) = (.+)")
    for name, case in [("nonnegative", pos), ("negative", neg), ("inverse", inv)]:
        definition(name, "Clause", clause(case, ["N", "i"]))

    for boolean in ["false", "true"]:
        digit = unique(numbers, rf"def \$bool\({boolean}\) = (\d+)")
        definition(boolean + "Bit", "Nat", int(digit))

    # Check the chains from Step_pure operands to the selected definitions.
    for name in ["sizenn", "sizenn1", "sizenn2"]:
        exact(types, f"def ${name}(nt) = $size(nt)")
    for group, mnemonic, fn in [
        ("binop", "ADD", "iadd"),
        ("binop", "MUL", "imul"),
        ("relop", "LT sx", "ilt"),
        ("relop", "EQ", "ieq"),
        ("testop", "EQZ", "ieqz"),
    ]:
        sign = "sx, " if fn == "ilt" else ""
        args = "i" if group == "testop" else "i_1, i_2"
        exact(
            numbers,
            f"def ${group}_(Inn, {mnemonic}, {args}) = ${fn}_($sizenn(Inn), {sign}{args})",
        )
        lhs = f"N, {'S, ' if sign else ''}{'i_1' if group == 'testop' else args}"
        rhs = unique(numbers, re.escape(f"def ${fn}_({lhs}) = ") + "(.+)")
        params = [x for x in lhs.split(", ") if x != "S"]
        if group == "binop":
            definition(fn, "Expr", Parser(rhs, params).complete())
        else:
            require(rhs.startswith("$bool(") and rhs.endswith(")"), "bool")
            expr = Parser(rhs[6:-1], params, signed=bool(sign))
            definition(fn, "Test", expr.complete(test=True))
        unary = group == "testop"
        params = "c_1" if unary else "c_1, c_2"
        given = "(CONST nt c_1)" + ("" if unary else " (CONST nt c_2)")
        rel = "<-" if group == "binop" else "="
        result = "nt" if group == "binop" else "I32"
        rule = "binop-val" if group == "binop" else group
        exact(
            sources["4.3"],
            f"rule Step_pure/{rule}:\n  {given} ({group.upper()} nt {group})  ~>  (CONST {result} c)"
            f"\n  -- if c {rel} ${group}_(nt, {group}, {params})\n",
        )
    return [*lines, "", "end Equation"]
