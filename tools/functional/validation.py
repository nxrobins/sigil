"""Extract the numeric pilot's instruction typing rules from SpecTec.

The emitted judgments have a stack before, an ordered sequence of local
initialization effects and a stack after. Only the fixed vocabulary below
can be emitted. Premises outside that vocabulary must match in full.
"""

import re

from baseline import require
from productions import exact, indented, only


def active(text):
    """Ignore commented-out rules, in particular the obsolete generic load."""
    text = re.sub(r"(?ms)^\(;\n.*?^;\)$", "", text)
    text = re.sub(r";;[^\n]*", "", text)
    require("(;" not in text and ";)" not in text, "unsupported comment")
    return text


def read(text, name):
    body = indented(text, rf"rule {re.escape(name)}:")
    return [" ".join(row.split()) for row in body.splitlines() if row.strip()]


def check(text, name, *expected):
    require(read(text, name) == list(expected), "changed validation rule " + name)


def stack(raw, variables):
    if raw == "eps":
        return "[]"
    parts = []
    for word in raw.split():
        require(word in variables, "unbound stack variable " + word)
        parts.append(variables[word])
    return " ++ ".join(parts)


def signature(text, name, head, variables, *premises):
    result, *conditions = read(text, "Instr_ok/" + name)
    require(conditions == list(premises), "changed premises for " + name)
    lhs, effect, rhs = only(
        "^" + re.escape("C |- " + head + " : ") + r"(.+) ->(_\(x\))? (.+)$",
        result,
    )
    require(not effect or name == "local.set", "unbound local effect")
    return (
        "⟨"
        + stack(lhs, variables)
        + ", "
        + ("[x]" if effect else "[]")
        + ", "
        + stack(rhs, variables)
        + "⟩"
    )


def instructions(text):
    args = {"t_1*": "a", "t_2*": "b"}
    label = {"t*": "ts", "I32": "[.i32]", "I64": "[.i64]"}
    local = {"t": "[t]", "I32": "[.i32]", "I64": "[.i64]"}
    well = "-- Instrtype_ok: C |- t_1* -> t_2* : OK"
    labels = "-- if C.LABELS[l] = t*"
    for name, params, rule, head, env, conditions in [
        (
            "get",
            "(t : Kind)",
            "local.get",
            "LOCAL.GET x",
            local,
            ["-- if C.LOCALS[x] = SET t"],
        ),
        (
            "assign",
            "(x : Nat) (t : Kind)",
            "local.set",
            "LOCAL.SET x",
            local,
            ["-- if C.LOCALS[x] = init t"],
        ),
        (
            "call",
            "(a b : List Kind)",
            "call",
            "CALL x",
            args,
            ["-- Expand: C.FUNCS[x] ~~ FUNC t_1* -> t_2*"],
        ),
        ("jump", "(a b ts : List Kind)", "br", "BR l", args | label, [labels, well]),
        ("branch", "(ts : List Kind)", "br_if", "BR_IF l", label, [labels]),
        (
            "ret",
            "(a b ts : List Kind)",
            "return",
            "RETURN",
            args | label,
            ["-- if C.RETURN = (t*)", well],
        ),
        (
            "load",
            "(atTy num : Kind)",
            "load-pack",
            "LOAD Inn (K _ sx) x memarg",
            {"at": "[atTy]", "Inn": "[num]"},
            ["-- if C.MEMS[x] = at lim PAGE", "-- Memarg_ok: |- memarg : at -> K"],
        ),
    ]:
        value = signature(text, rule, head, env, *conditions)
        yield f"def {name} {params} : Judgement := {value}"
    for name, head, branches in [
        ("block", "BLOCK bt instr*", [""]),
        ("loop", "LOOP bt instr*", [""]),
        ("cond", "IF bt instr_1* ELSE instr_2*", ["_1", "_2"]),
    ]:
        rule = "if" if name == "cond" else name
        conditions = ["-- Blocktype_ok: C |- bt : t_1* -> t_2*"]
        for suffix in branches:
            pattern = (
                "-- Instrs_ok: {LABELS (@)} ++ C |- instr"
                + suffix
                + "* : t_1* ->_(x"
                + suffix
                + "*) t_2*"
            )
            term = only(
                "^" + re.escape(pattern).replace("@", r"(t_[12]\*)") + "$",
                "\n".join(read(text, "Instr_ok/" + rule)),
            )
            conditions.append(pattern.replace("@", term))
            params = "a _b" if args[term] == "a" else "_a b"
            yield f"def {name}Label{suffix} ({params} : List Kind) : List Kind := {args[term]}"
        value = signature(
            text, rule, head, args | {"I32": "[.i32]", "I64": "[.i64]"}, *conditions
        )
        yield f"def {name} (a b : List Kind) : Judgement := {value}"


def composition(text, sub):
    for name, head, *premises in [
        (
            "Blocktype_ok/valtype",
            "C |- _RESULT valtype? : eps -> valtype?",
            "-- (Valtype_ok: C |- valtype : OK)?",
        ),
        ("Instrs_ok/empty", "C |- eps : eps -> eps"),
        (
            "Instrs_ok/instr",
            "C |- instr : t_1* ->_(x*) t_2*",
            "-- Instr_ok: C |- instr : t_1* ->_(x*) t_2*",
        ),
        (
            "Instrs_ok/seq",
            "C |- instr_1* instr_2* : t_1* ->_(x_1* x_2*) t_3*",
            "-- Instrs_ok: C |- instr_1* : t_1* ->_(x_1*) t_2*",
            "-- (if C.LOCALS[x_1] = init t)*",
            "-- Instrs_ok: $with_locals(C, x_1*, (SET t)*) |- instr_2* : t_2* ->_(x_2*) t_3*",
        ),
        (
            "Instrs_ok/sub",
            "C |- instr* : it'",
            "-- Instrs_ok: C |- instr* : it",
            "-- Instrtype_sub: C |- it <: it'",
            "-- Instrtype_ok: C |- it' : OK",
        ),
        (
            "Instrs_ok/frame",
            "C |- instr* : (t* t_1*) ->_(x*) (t* t_2*)",
            "-- Instrs_ok: C |- instr* : t_1* ->_(x*) t_2*",
            "-- Resulttype_ok: C |- t* : OK",
        ),
        ("Expr_ok", "C |- instr* : t*", "-- Instrs_ok: C |- instr* : eps -> t*"),
    ]:
        check(text, name, head, *premises)
    check(sub, "Numtype_sub", "C |- numtype <: numtype")
    check(
        sub,
        "Valtype_sub/num",
        "C |- numtype_1 <: numtype_2",
        "-- Numtype_sub: C |- numtype_1 <: numtype_2",
    )
    check(
        sub, "Resulttype_sub", "C |- t_1* <: t_2*", "-- (Valtype_sub: C |- t_1 <: t_2)*"
    )
    check(
        sub,
        "Instrtype_sub",
        "C |- t_11* ->_(x_1*) t_12* <: t_21* ->_(x_2*) t_22*",
        "-- Resulttype_sub: C |- t_21* <: t_11*",
        "-- Resulttype_sub: C |- t_12* <: t_22*",
        "-- if x* = $setminus_(localidx, x_2*, x_1*)",
        "-- (if C.LOCALS[x] = SET t)*",
    )


def context(types, modules):
    check(types, "Numtype_ok", "C |- numtype : OK")
    check(
        types, "Valtype_ok/num", "C |- numtype : OK", "-- Numtype_ok: C |- numtype : OK"
    )
    check(types, "Resulttype_ok", "C |- t* : OK", "-- (Valtype_ok: C |- t : OK)*")
    check(
        types,
        "Instrtype_ok",
        "C |- t_1* ->_(x*) t_2* : OK",
        "-- Resulttype_ok: C |- t_1* : OK",
        "-- Resulttype_ok: C |- t_2* : OK",
        "-- (if C.LOCALS[x] = lct)*",
    )
    check(
        modules,
        "Local_ok/set",
        "C |- LOCAL t : SET t",
        "-- Valtype_ok: C |- t : OK",
        "-- Defaultable: |- t DEFAULTABLE",
    )
    check(
        modules,
        "Func_ok",
        "C |- FUNC x local* expr : C.TYPES[x]",
        "-- Expand: C.TYPES[x] ~~ FUNC t_1* -> t_2*",
        "-- (Local_ok: C |- local : lct)*",
        "----",
        "-- Expr_ok: C ++ {LOCALS (SET t_1)* lct*, LABELS (t_2*), RETURN (t_2*)} |- expr : t_2*",
    )


def extract(sources):
    text = active(sources["2.3"])
    types = active(sources["2.1"])
    composition(text, active(sources["2.2"]))
    context(types, active(sources["2.4"]))
    values = active(sources["4.1"])
    exact(active(sources["2.0"]), "def $with_locals(C, eps, eps) = C")
    exact(values, "rule Defaultable: |- t DEFAULTABLE -- if $default_(t) =/= eps")
    zero = only(r"^def \$default_\(Inn\) = \(CONST Inn (\d+)\)$", values)
    arg, align, offset = read(text, "Memarg_ok")
    require(arg == "|- {ALIGN n, OFFSET m} : at -> N", "memory operand")
    base, byte = only(r"^-- if \$\((\d+)\^n <= N/(\d+)\)$", align)
    addr = only(r"^-- if \$\(m < (\d+)\^\$size\(at\)\)$", offset)
    check(
        types,
        "Limits_ok",
        "C |- `[n .. m?] : k",
        "-- if n <= k",
        "-- (if n <= m <= k)?",
    )
    page = only(
        r"^C \|- addrtype limits PAGE : OK -- Limits_ok: C \|- limits : \$\(2\^\(\$size\(addrtype\) - (\d+)\)\)$",
        " ".join(read(types, "Memtype_ok")),
    )
    reserved = only(
        r"^C \|- addrtype limits reftype : OK -- Limits_ok: C \|- limits : \$\(2\^\$size\(addrtype\) - (\d+)\) -- Reftype_ok: C \|- reftype : OK$",
        " ".join(read(types, "Tabletype_ok")),
    )
    return [
        "namespace Validation",
        "",
        "structure Judgement where",
        "  before : List Kind",
        "  writes : List Nat",
        "  after : List Kind",
        "",
        f"def defaultInt : Nat := {int(zero)}",
        f"def pageBits : Nat := {int(page)}",
        f"def reserved : Nat := {int(reserved)}",
        "def memarg (align off width bits : Nat) : Prop :=",
        f"  {int(base)}^align ≤ width/{int(byte)} ∧ off < {int(addr)}^bits",
        "",
        *instructions(text),
        "",
        "end Validation",
    ]
