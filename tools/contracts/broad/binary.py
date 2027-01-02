"""Second, independent encoding of the observed integer guest. No prefix matches."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import contract as c

# Use the reviewed stage D signatures without selecting another loader.
sys.path.append(str(c.HERE / "guest"))
from wire import IMPORTS, PROFILE, SIGS, leb, signature, sized, vec

TYPE = {"i32": 127, "i64": 126}
KIND = {"func": 0, "memory": 2, "global": 3}
SIMPLE = {
    "unreachable": 0,
    "nop": 1,
    "else": 5,
    "end": 11,
    "return": 15,
    "drop": 26,
    "select": 27,
    "i32.wrap_i64": 167,
    "i64.extend_i32_s": 172,
    "i64.extend_i32_u": 173,
}
INDEX = {
    "br": 12,
    "br_if": 13,
    "call": 16,
    "local.get": 32,
    "local.set": 33,
    "local.tee": 34,
    "global.get": 35,
    "global.set": 36,
    "memory.size": 63,
    "memory.grow": 64,
}
MEMORY = {
    "i32.load": 40,
    "i64.load": 41,
    "i32.load8_s": 44,
    "i32.load8_u": 45,
    "i32.load16_s": 46,
    "i32.load16_u": 47,
    "i64.load8_s": 48,
    "i64.load8_u": 49,
    "i64.load16_s": 50,
    "i64.load16_u": 51,
    "i64.load32_s": 52,
    "i64.load32_u": 53,
    "i32.store": 54,
    "i64.store": 55,
    "i32.store8": 58,
    "i32.store16": 59,
    "i64.store8": 60,
    "i64.store16": 61,
    "i64.store32": 62,
}
for typ, cmp, arith in [("i32", 69, 103), ("i64", 80, 121)]:
    for i, k in enumerate(
        [
            "eqz",
            "eq",
            "ne",
            "lt_s",
            "lt_u",
            "gt_s",
            "gt_u",
            "le_s",
            "le_u",
            "ge_s",
            "ge_u",
        ]
    ):
        SIMPLE[typ + "." + k] = cmp + i
    for i, k in enumerate(
        [
            "clz",
            "ctz",
            "popcnt",
            "add",
            "sub",
            "mul",
            "div_s",
            "div_u",
            "rem_s",
            "rem_u",
            "and",
            "or",
            "xor",
            "shl",
            "shr_s",
            "shr_u",
            "rotl",
            "rotr",
        ]
    ):
        SIMPLE[typ + "." + k] = arith + i


def ins(op):
    k, *xs = op
    if k in SIMPLE:
        c.need(not xs, "simple immediates")
        return bytes([SIMPLE[k]])
    if k in ("if", "block", "loop"):
        c.need(not xs, "block type")
        return bytes([{"if": 4, "block": 2, "loop": 3}[k], 64])
    if k in ("i32.const", "i64.const"):
        (v,) = xs
        return bytes([65 if k == "i32.const" else 66]) + leb(v, True)
    if k in INDEX:
        (i,) = xs
        return bytes([INDEX[k]]) + leb(i)
    if k in MEMORY or k == "call_indirect":
        a, b = xs
        return bytes([MEMORY.get(k, 17)]) + leb(a) + leb(b)
    if k == "br_table":
        labels, default = xs
        return bytes([14]) + vec(map(leb, labels)) + leb(default)
    if k in ("memory.copy", "memory.fill"):
        c.need(xs == ([0, 0] if k == "memory.copy" else [0]), "memory index")
        return bytes([252, 10 if k == "memory.copy" else 11, *xs])
    raise c.Refused("unsupported opcode")


def const(v):
    return ins(["i32.const", v]) + bytes([11])


def body(f):
    c.exact(f, ["type", "locals", "code"])
    c.need(len(f["locals"]) <= 384 and 0 < len(f["code"]) <= 4096, "function size")
    return sized(
        vec(bytes([1, TYPE[t]]) for t in f["locals"]) + b"".join(map(ins, f["code"]))
    )


def layout(w):
    c.exact(
        w,
        [
            "types",
            "imports",
            "functions",
            "exports",
            "table",
            "elements",
            "memory",
            "globals",
            "data",
            "profile",
        ],
    )
    fs = w["functions"]
    n = len(fs)
    c.need(0 < n <= 64 and len(w["types"]) <= 96, "function count")
    c.need(
        w["imports"] == [["sigil", s, i] for i, s in enumerate(IMPORTS)],
        "import signature",
    )
    c.need(
        w["memory"] == [1, None]
        and w["table"] == [n, n]
        and w["elements"] == list(range(8, 8 + n)),
        "ring layout",
    )
    c.need(w["profile"] == PROFILE.hex(), "guest profile")
    ((ty, mutable, base),) = w["globals"]
    c.need(
        ty == "i32" and mutable is True and type(base) is int and 1024 <= base <= 65536,
        "bump layout",
    )
    types = []
    for args, rets in w["types"]:
        c.need(len(args) <= 24 and len(rets) <= 1, "signature arity")
        types.append(
            bytes([96])
            + sized(bytes(TYPE[t] for t in args))
            + sized(bytes(TYPE[t] for t in rets))
        )
    c.need(types[:8] == [signature(s) for s in SIGS], "host types")
    exports = w["exports"]
    c.need(
        exports[:2] == [["memory", "memory", 0], ["BUMP_PTR", "global", 0]]
        and all(kind == "func" and 8 <= idx < n + 8 for _, kind, idx in exports[2:]),
        "export layout",
    )
    c.need(len({x[0] for x in exports}) == len(exports), "duplicate export")
    data = []
    last = 0
    for at, h in w["data"]:
        raw = bytes.fromhex(h)
        c.need(at >= last and at + len(raw) <= base, "overlapping data")
        last = at + len(raw)
        data.append(bytes([0]) + const(at) + sized(raw))
    sections = {
        1: vec(types),
        2: vec(
            sized(mod.encode()) + sized(name.encode()) + b"\0" + leb(t)
            for mod, name, t in w["imports"]
        ),
        3: vec(leb(f["type"]) for f in fs),
        4: bytes([1, 112, 1, n, n]),
        5: bytes([1, 0, 1]),
        6: bytes([1, 127, 1]) + const(base),
        7: vec(
            sized(name.encode("ascii")) + bytes([KIND[k]]) + leb(i)
            for name, k, i in exports
        ),
        9: bytes([1, 2, 0]) + const(0) + bytes([0]) + vec(map(leb, w["elements"])),
        10: vec(body(f) for f in fs),
    }
    if data:
        sections[11] = vec(data)
    sections[0] = sized(b"sigil.host-profile") + PROFILE
    return bytes.fromhex("0061736d01000000") + b"".join(
        bytes([i]) + sized(payload) for i, payload in sections.items()
    )


def check(obs, entry):
    w = obs["wasm"]
    c.need(obs["outer"] is None, "unsupported outer ring")
    raw = layout(w)
    c.need(len(raw) <= 65536 and raw.hex() == obs["inner"], "binary mismatch")
    entries = [i for name, k, i in w["exports"] if k == "func" and name == entry]
    c.need(len(entries) == 1, "unknown entry")
    return entries[0]
