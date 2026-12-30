"""Read control reductions for the single-frame numeric pilot.

Only closed choices for branch arms, conditions, arities, label
continuations and constants can enter the generated Lean expressions.
"""

from baseline import require
from instances import pattern
from module_rules import equations
from validation import active, check, read


def context(config, steps):
    check(
        steps,
        "Step/ctxt-frame",
        "s; f; (FRAME_ n `{f'} instr*) ~> s'; f; (FRAME_ n `{f''} instr'*)",
        "-- Step: s; f'; instr* ~> s'; f''; instr'*",
    )
    check(
        steps,
        "Step/ctxt-label",
        "z; (LABEL_ n `{instr_0*} instr*) ~> z'; (LABEL_ n `{instr_0*} instr'*)",
        "-- Step: z; instr* ~> z'; instr'*",
    )
    check(steps, "Step_pure/label-vals", "(LABEL_ n `{instr*} val*) ~> val*")
    check(steps, "Step_pure/frame-vals", "(FRAME_ n `{f} val^n) ~> val^n")
    check(
        steps,
        "Step_pure/return-frame",
        "(FRAME_ n `{f} val'* val^n RETURN instr*) ~> val^n",
    )
    check(
        steps,
        "Step_pure/return-label",
        "(LABEL_ n `{instr'*} val* RETURN instr*) ~> val* RETURN",
    )
    check(steps, "Step_pure/trap-frame", "(FRAME_ n `{f} TRAP) ~> TRAP")
    check(steps, "Step_pure/trap-label", "(LABEL_ n `{instr'*} TRAP) ~> TRAP")
    equations(
        config,
        "def $local(z, x) = $fof(z).LOCALS[x]",
        "def $with_local(z, x, v) = $sof(z); $fof(z)[.LOCALS[x] = v]",
    )
    check(
        steps,
        "Step_read/local.get",
        "z; (LOCAL.GET x) ~> val",
        "-- if $local(z, x) = val",
    )
    check(
        steps, "Step/local.set", "z; val (LOCAL.SET x) ~> $with_local(z, x, val); eps"
    )
    result, guard = read(steps, "Step_pure/trap-instrs")
    require(result == "val* TRAP instr* ~> TRAP", "trap discarded instructions")
    test = pattern("-- if val* =/= eps @ instr* =/= eps", guard, r"\\/|/\\")
    op = "||" if test == "\\/" else "&&"
    return [f"def discard (hasValues hasCode : Bool) := hasValues {op} hasCode"]


def host(config, steps):
    equations(
        config,
        'syntax result hint(desc "result") = | _VALS val* | `(REF.EXN_ADDR exnaddr) THROW_REF | TRAP',
        'syntax hostcallresult = | RES store result hint(show (%, %)) | BOT hint(macro "bot")',
        "def $hostcall(hostfunc, store, val*) : hostcallresult* hint(show %1#(%2, %3))",
        "def $hostcall hint(builtin)",
        "def $lift_result(_VALS val*) = val*",
        "def $lift_result(TRAP) = TRAP",
    )
    check(
        steps,
        "Step_read/call",
        "z; (CALL x) ~> (REF.FUNC_ADDR a) (CALL_REF $s(z).FUNCS[a].TYPE)",
        "-- if $f(z).MODULE.FUNCS[x] = a",
    )
    call = "s; f; val^n (REF.FUNC_ADDR a) (CALL_REF yy)"
    for rule, outcome, result in [
        ("res", "s'; f; $lift_result(result)", "RES s' result"),
        ("div", call, "BOT"),
    ]:
        check(
            steps,
            "Step/call_ref-hostfunc-" + rule,
            call + " ~> " + outcome,
            "----",
            "-- if s.FUNCS[a] = fi",
            "-- Expand: fi.TYPE ~~ FUNC t_1^n -> t_2^m",
            "-- if fi.CODE = _HOSTFUNC hf",
            "-- if " + result + " <- $hostcall(_HOSTFUNC hf, s, val^n)",
        )


def blocks(steps):
    equations(steps, "def $blocktype_(z, _RESULT t?) = eps -> t?")
    for op in ("block", "loop"):
        result, premise = read(steps, "Step_read/" + op)
        require(
            premise == "-- if $blocktype_(z, bt) = t_1^m -> t_2^n", "block signature"
        )
        arity, cont = pattern(
            "z; val^m (" + op.upper() + " bt instr*) ~> (LABEL_ @ `{@} val^m instr*)",
            result,
            "[mn]",
            r"eps|LOOP bt instr\*",
        )
        target = "none" if cont == "eps" else "some _body"
        yield f"def {op}Arity (_m _n : Nat) := _{arity}"
        yield f"def {op}Continuation (_body : Code) : Option Code := {target}"


def branches(steps):
    conditional = "(CONST I32 c) (IF bt instr_1* ELSE instr_2*) ~> (BLOCK bt instr_@*)"
    branch = "(CONST I32 c) (BR_IF l) ~> @"
    for name, head, choices, params, ty in [
        ("if", conditional, {"1": "_yes", "2": "_no"}, " (_yes _no : Code)", "Code"),
        ("br_if", branch, {"(BR l)": "true", "eps": "false"}, "", "Bool"),
    ]:
        answers = {}
        for arm in ("true", "false"):
            out, premise = read(steps, "Step_pure/" + name + "-" + arm)
            value = pattern(head, out, ".+")
            require(value in choices, "branch result")
            require(premise in ("-- if c =/= 0", "-- if c = 0"), "branch condition")
            answers[premise] = choices[value]
        require(len(answers) == 2, "conditional coverage")
        op = "selectArm" if name == "if" else "taken"
        yield f"def {op} (c : BitVec 32){params} : {ty} :="
        yield (
            "  if c = 0 then "
            + answers["-- if c = 0"]
            + " else "
            + answers["-- if c =/= 0"]
        )
    check(
        steps,
        "Step_pure/br-label-zero",
        "(LABEL_ n `{instr'*} val'* val^n (BR l) instr*) ~> val^n instr'*",
        "-- if l = 0",
    )
    out, premise = read(steps, "Step_pure/br-label-succ")
    require(premise == "-- if l > 0", "positive branch")
    dec = pattern(
        "(LABEL_ n `{instr'*} val* (BR l) instr*) ~> val* (BR $(l - @))", out, "[0-9]+"
    )
    yield f"def outerDepth (l : Nat) := l - {int(dec)}"


def extract(src):
    config, steps = active(src["4.0"]), active(src["4.3"])
    host(config, steps)
    return [
        "namespace Context",
        *context(config, steps),
        *blocks(steps),
        *branches(steps),
        "end Context",
    ]
