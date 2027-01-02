"""Exact decoding by matching the sole canonical encoding of a checked A2 graph."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import contract as c

# Ordered type signatures and import names from the reviewed ephemeral ABI.
SIGS = ("i", "iiii", "iiiil:l", "iiiii:i", "i:i", "ii:i", "il:i", ":i")
IMPORTS = (
    "fuel_decrement",
    "send",
    "ask",
    "spawn",
    "alloc",
    "cap_restrict",
    "cap_split",
    "cap_mint",
)
PROFILE = bytes.fromhex(
    "010000009e91afc1add69d84af577110ccc02c50f661e81887df977c386c959761b7743b"
)
OPS = {
    "+": ("add", 124),
    "-": ("sub", 125),
    "*": ("mul", 126),
    "==": ("eq", 81),
    "!=": ("ne", 82),
    "<": ("lt", 83),
    ">": ("gt", 85),
    "<=": ("le", 87),
    ">=": ("ge", 89),
    "eq32": ("eq32", 70),
    "ne32": ("ne32", 71),
}


def leb(n, signed=False):
    c.need(type(n) is int and (signed or n >= 0), "wasm integer")
    out = bytearray()
    while not ((-64 <= n <= 63) if signed else n <= 127):
        out.append(128 | (n & 127))
        n >>= 7
    out.append(n & 127)
    return bytes(out)


def sized(raw):
    return leb(len(raw)) + raw


def vec(items):
    items = list(items)
    return leb(len(items)) + b"".join(items)


def signature(text):
    def types(t):
        return sized(bytes(126 if k == "l" else 127 for k in t))

    args, _, result = text.partition(":")
    return bytes([96]) + types(args) + types(result)


class Reader:
    def __init__(self, raw):
        self.raw = raw
        self.pos = 0

    def take(self, n):
        c.need(0 <= n <= len(self.raw) - self.pos, "wasm short section")
        self.pos += n
        return self.raw[self.pos - n : self.pos]

    def match(self, expected, stage):
        c.need(self.take(len(expected)) == expected, "wasm " + stage)

    def part(self):
        n = 0
        for i in range(3):
            b = self.take(1)[0]
            n |= (b & 127) << (7 * i)
            if b < 128:
                c.need(len(leb(n)) == i + 1, "wasm noncanonical size")
                return Reader(self.take(n))
        raise c.Refused("wasm length limit")

    def end(self):
        c.need(self.pos == len(self.raw), "wasm trailing data")


def structured(f, targets, scan):
    """Recover straight-line regions. Each block has exactly one lexical owner."""
    blocks = f["blocks"]
    types = f["types"]
    c.need(0 < len(types) < 128 and len(blocks) <= 128, "wasm function size")
    visited = set()

    def visit(i):
        c.need(i not in visited and 0 <= i < len(blocks), "wasm unexpected edge")
        visited.add(i)
        return blocks[i]

    def walk(i, stop):
        ops = []
        while i != stop:
            *stmts, term = visit(i)
            paid = False
            for op in stmts:
                tag = op[0]
                c.need(paid == (tag == "call"), "wasm call debit")
                paid = False
                if tag == "fuel":
                    c.need(op == ["fuel", 1], "wasm unit debit")
                    paid = True
                elif tag == "call":
                    c.need(
                        scan is None,
                        "wasm scan call adds a debit outside the reviewed budget",
                    )
                    _, d, name, args = op
                    c.need(name in targets, "wasm direct target")
                    ops.append(["call", d, targets[name], args])
                elif tag in ("==", "!=") and types[op[2]] == "bool":
                    ops.append(["eq32" if tag == "==" else "ne32", *op[1:]])
                else:
                    c.need(
                        tag in OPS or tag in ("const", "copy", "bool", "load8"),
                        "wasm operation",
                    )
                    ops.append(op)
            c.need(not paid, "wasm stray debit")
            if term[0] == "return":
                ops.append(term)
                break
            if term[0] == "jump":
                i = term[1]
                continue
            c.need(term[0] == "branch", "wasm control")
            _, test, t, e, merge = term
            ops.append(["if", test, walk(t, merge), walk(e, merge)])
            if merge is None:
                ops.append(["trap"])
                break
            i = merge
        return ops

    if scan is None:
        result = {"code": walk(0, None)}
    else:
        (h,) = [i for i, b in enumerate(blocks) if b[-1][0] == "loop"]
        setup = walk(0, h)
        guard, charge, term = visit(h)
        _, t, b, end = term
        n, k, i, a = (5, 7, 8, 9) if scan["input"] == "keyed" else (2, 3, 4, 5)
        c.need(
            guard == ["<", t, i, n] and t > a and charge == ["fuel", 1], "wasm guard"
        )
        first = walk(b, h)
        second = []
        t2 = 0
        if scan["width"] == 2:
            second_guard, branch = first[-2:]
            t2 = second_guard[1]
            c.need(
                second_guard == ["<", t2, i, n]
                and t2 > a
                and branch[:2] == ["if", t2]
                and branch[3] == [],
                "wasm second guard",
            )
            first, second = first[:-2], branch[2]
        result = dict(
            init=setup,
            first=first,
            second=second,
            finish=walk(end, None),
            pair=scan["width"] == 2,
            keyed=scan["input"] == "keyed",
            packed=scan["output"] in ("prefix", "suffix"),
            suffix=scan["output"] == "suffix",
            slots=[n, k, i, a, t, t2],
        )
    c.need(len(visited) == len(blocks), "wasm unreachable blocks")
    return result


def code(items):
    result = bytearray()
    for op in items:
        tag, *args = op
        if tag in ("const", "bool"):
            d, v = args
            result += (
                bytes([65 if tag == "bool" else 66])
                + leb(int(v), True)
                + bytes([33, d])
            )
        elif tag == "copy":
            d, x = args
            result += bytes([32, x, 33, d])
        elif tag in OPS:
            d, x, y = args
            result += bytes([32, x, 32, y, OPS[tag][1], 33, d])
        elif tag == "load8":
            d, x = args
            result += bytes([32, x, 167, 45, 0, 0, 173, 33, d])
        elif tag == "if":
            x, t, e = args
            result += (
                bytes([32, x, 4, 64]) + code(t) + bytes([5]) + code(e) + bytes([11])
            )
        elif tag == "call":
            d, target, vs = args
            result += (
                bytes([65, 1, 16, 0])
                + b"".join(bytes([32, v]) for v in vs)
                + bytes([16, target, 33, d])
            )
        elif tag == "return":
            result += bytes([32, args[0], 15])
        else:
            c.need(tag == "trap", "wasm terminator")
            result += bytes([0])
    return bytes(result)


def instructions(row):
    if "code" in row:
        return code(row["code"])
    n, _, i, _, t, t2 = row["slots"]

    def test(x):
        return bytes([32, i, 32, n, 83, 33, x])

    group = (
        test(t2)
        + bytes([32, t2, 4, 64])
        + code(row["second"])
        + bytes([12, 1, 5, 12, 1, 11])
        if row["pair"]
        else bytes([12, 0])
    )
    return (
        code(row["init"])
        + bytes([2, 64, 3, 64])
        + test(t)
        + bytes([65, 1, 16, 0, 32, t, 69, 13, 1])
        + code(row["first"])
        + group
        + bytes([11, 11])
        + code(row["finish"])
    )


def decode(p, record):
    fs = record["a2"]
    entry = "tool__" + p["entry"]
    c.need(
        [f["export"] for f in fs if f["public"]] == [entry]
        and fs[-1]["export"] == entry,
        "wasm entry",
    )
    c.need(record["outer"] is None, "wasm outer ring")
    raw = bytes.fromhex(record["inner"])
    c.need(len(raw) <= 65536 and raw.hex() == record["inner"], "wasm module size")
    r = Reader(raw)
    r.match(bytes.fromhex("0061736d01000000"), "header")

    def section(tag, expected, label):
        r.match(bytes([tag]), "section order")
        part = r.part()
        part.match(expected, label)
        part.end()

    count = len(fs)
    indices = sized(bytes(range(8, 8 + count)))
    section(
        1,
        vec(signature(s) for s in [*SIGS, *["l" * f["params"] + ":l" for f in fs]]),
        "types",
    )
    section(
        2,
        vec(
            sized(b"sigil") + sized(name.encode()) + bytes([0, i])
            for i, name in enumerate(IMPORTS)
        ),
        "imports",
    )
    section(3, indices, "type indices")
    section(4, bytes([1, 112, 1, count, count]), "table")
    section(5, bytes([1, 0, 1]), "memory")
    section(6, bytes([1, 127, 1, 65, 128, 8, 11]), "global")
    section(
        7,
        vec(
            [
                sized(b"memory") + bytes([2, 0]),
                sized(b"BUMP_PTR") + bytes([3, 0]),
                sized(entry.encode("ascii")) + bytes([0, 7 + count]),
            ]
        ),
        "exports",
    )
    section(9, bytes([1, 2, 0, 65, 0, 11, 0]) + indices, "initialization")
    r.match(bytes([10]), "code section")
    funcs = r.part()
    funcs.match(leb(count), "function count")
    targets = {}
    images = []
    for j, f in enumerate(fs):
        body = funcs.part()
        row = structured(f, targets, p if f["public"] and p["kind"] == "scan" else None)
        locals_ = f["types"][f["params"] :]
        body.match(
            vec(bytes([1, 126 if t == "i64" else 127]) for t in locals_), "locals"
        )
        start = body.pos
        body.match(instructions(row), "instructions")
        row["bytes"] = body.raw[start : body.pos]
        row["types"] = [126 if t == "i64" else 127 for t in locals_]
        row["arity"] = f["params"]
        body.match(bytes([11]), "end")
        body.end()
        targets[f["name"]] = 8 + j
        images.append(row)
    funcs.end()
    section(0, sized(b"sigil.host-profile") + PROFILE, "profile")
    r.end()
    images[-1]["module"] = raw
    return images
