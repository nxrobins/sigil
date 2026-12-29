"""Specialize store allocation, active element initialization and invocation.

The generated expressions use an allowlist of local names and literal
operands. Only one fresh module with function imports is in scope.
"""

import re

from baseline import require
from module_rules import SPACE, equations
from productions import only
from validation import active, check, read


def body(text, lhs):
    """Read exactly one definition, including all of its side conditions."""
    prefix = "def $" + lhs + " = "
    entries = (" ".join(g.split()) for g in re.split(r"^(?=\S)", text, flags=re.M))
    (result,) = [e[len(prefix) :] for e in entries if e.startswith(prefix)]
    return result


def clauses(text, lhs):
    return (
        body(text, lhs).replace(" ---- ----", "").replace(" ----", "").split(" -- if ")
    )


def pattern(template, text, *args):
    parts = template.split("@")
    require(len(parts) == len(args) + 1, "instance pattern arity")
    expr = re.escape(parts[0])
    for capture, part in zip(args, parts[1:], strict=True):
        expr += "(" + capture + ")" + re.escape(part)
    return only("^" + expr + "$", text)


def layout(config, modules):
    ki = int(only(r"^([0-9]+)$", body(config, "Ki")))
    fill, scale = pattern(
        "(s ++ {MEMS meminst}, |s.MEMS|) ---- ---- -- if meminst = { TYPE (at \x60[i .. j?] PAGE), BYTES (@)^(i * $($(@ * $Ki))) }",
        body(modules, "allocmem(s, at \x60[i .. j?] PAGE)"),
        r"0x[0-9A-Fa-f]{2}",
        r"\d+",
    )
    lines = [
        f"def pageBytes : Nat := {int(scale)} * {ki}",
        f"def fillByte : UInt8 := {fill.lower()}",
    ]
    # The free addresses for the five present kinds come from the
    # lengths in the incoming store, not the module's own index lists.
    for kind, components, instance in [
        ("global", "globaltype, val", "TYPE globaltype, VALUE val"),
        (
            "func",
            "deftype, funccode, moduleinst",
            "TYPE deftype, MODULE moduleinst, CODE funccode",
        ),
        ("elem", "elemtype, ref*", "TYPE elemtype, REFS ref*"),
        ("table", "at \x60[i .. j?] rt, ref", "TYPE (at \x60[i .. j?] rt), REFS ref^i"),
    ]:
        space = kind.upper() + "S"
        equations(
            modules,
            f"def $alloc{kind}(s, {components}) = (s ++ {{{space} {kind}inst}}, |s.{space}|) ---- ---- -- if {kind}inst = {{ {instance} }}",
        )
    for kind, short, params in [
        ("global", "ga", ["globaltype", "val"]),
        ("mem", "ma", ["memtype"]),
        ("table", "ta", ["tabletype", "ref"]),
        ("elem", "ea", ["rt", "ref*"]),
        ("func", "fa", ["dt", "funccode", "moduleinst"]),
    ]:
        op = "$alloc" + kind
        nil = ", ".join("eps" for _ in params)

        def tail(p):
            return "(" + p[:-1] + "'*)*" if p.endswith("*") else p + "'*"

        def head(p):
            return f"({p})" if p.endswith("*") else p

        args = ", ".join(head(p) + " " + tail(p) for p in params)
        more = ", ".join(tail(p) for p in params)
        equations(
            modules,
            f"def {op}s(s, {nil}) = (s, eps)",
            f"def {op}s(s, {args}) = (s_2, {short} {short}'*) "
            f"-- if (s_1, {short}) = {op}(s, {', '.join(params)}) "
            f"-- if (s_2, {short}'*) = {op}s(s_1, {more})",
        )
    for kind in ["tag", "global", "mem", "table", "func"]:
        op = "$" + kind + "sxa"
        # The fallback overlaps the clause for this kind.
        require(
            config.index(f"def {op}(({kind.upper()} a) xa*)")
            < config.index(f"def {op}(externaddr xa*)"),
            "misordered address filter",
        )
        equations(
            config,
            f"def {op}(eps) = eps",
            f"def {op}(({kind.upper()} a) xa*) = a {op}(xa*)",
            f"def {op}(externaddr xa*) = {op}(xa*) -- otherwise",
        )
    for kind in ["global", "mem", "func"]:
        k = kind.upper()
        address = pattern(
            "{ NAME name, ADDR (" + k + " moduleinst.@[x]) }",
            body(modules, f"allocexport(moduleinst, EXPORT name ({k} x))"),
            "[A-Z]+",
        )
        require(address in SPACE, "unknown export address")
        lines.append(f"def {kind}Address : Linking.Space := .{SPACE[address]}")
    return lines


MODULE = "module = MODULE type* import* tag* global* mem* table* func* data* elem* start? export*"
PREDICT = "($(|s.FUNCS|+i_F))^(i_F<|func*|)"


def appender(name, tokens, imported, fresh):
    parts = tokens.split()
    require(
        sorted(parts) == sorted([imported, fresh]), "imported and allocated addresses"
    )
    terms = {imported: "linked", fresh: "allocated"}
    return f"def {name} (linked allocated : List Nat) : List Nat := " + " ++ ".join(
        terms[k] for k in parts
    )


def allocation(modules):
    equations(
        modules,
        "def $alloctypes(eps) = eps",
        "def $alloctypes(type'* type) = deftype'* deftype* -- if deftype'* = $alloctypes(type'*) -- if type = TYPE rectype -- if deftype* = $subst_all_deftypes($rolldt(x, rectype), deftype'*) -- if x = |deftype'*|",
        "def $alloctags(s, eps) = (s, eps)",
        "def $allocdatas(s, eps, eps) = (s, eps)",
        "def $allocexports(moduleinst, export*) = $allocexport(moduleinst, export)*",
    )
    steps = clauses(
        modules, "allocmodule(s, module, externaddr*, val_G*, ref_T*, (ref_E*)*)"
    )
    require(
        steps[:-2]
        == [
            "(s_7, moduleinst)",
            MODULE,
            "tag* = (TAG tagtype)*",
            "global* = (GLOBAL globaltype expr_G)*",
            "mem* = (MEMORY memtype)*",
            "table* = (TABLE tabletype expr_T)*",
            "func* = (FUNC x local* expr_F)*",
            "data* = (DATA byte* datamode)*",
            "elem* = (ELEM elemtype expr_E* elemmode)*",
            "aa_I* = $tagsxa(externaddr*)",
            "ga_I* = $globalsxa(externaddr*)",
            "ma_I* = $memsxa(externaddr*)",
            "ta_I* = $tablesxa(externaddr*)",
            "fa_I* = $funcsxa(externaddr*)",
            "dt* = $alloctypes(type*)",
            "fa* = " + PREDICT,
            "(s_1, aa*) = $alloctags(s, $subst_all_tagtype(tagtype, dt*)*)",
            "(s_2, ga*) = $allocglobals(s_1, $subst_all_globaltype(globaltype, dt*)*, val_G*)",
            "(s_3, ma*) = $allocmems(s_2, $subst_all_memtype(memtype, dt*)*)",
            "(s_4, ta*) = $alloctables(s_3, $subst_all_tabletype(tabletype, dt*)*, ref_T*)",
            "(s_5, da*) = $allocdatas(s_4, OK^(|data*|), (byte*)*)",
            "(s_6, ea*) = $allocelems(s_5, $subst_all_reftype(elemtype, dt*)*, (ref_E*)*)",
            "(s_7, fa*) = $allocfuncs(s_6, dt*[x]*, (FUNC x local* expr_F)*, moduleinst^(|func*|))",
        ],
        "allocation chain",
    )
    prefix = (
        "TAGS aa_I* aa*, GLOBALS ga_I* ga*, MEMS ma_I* ma*, TABLES ta_I* ta*, FUNCS "
    )
    exports = pattern(
        "xi* = $allocexports({" + prefix + "@}, export*)", steps[-2], "[^}]+"
    )
    fields = pattern(
        "moduleinst = { TYPES dt*, "
        + prefix
        + "@, DATAS da*, ELEMS ea*, EXPORTS xi* }",
        steps[-1].replace("\\ ", ""),
        "[^,]+",
    )
    return [
        appender("exportFuncs", exports, "fa_I*", "fa*"),
        appender("moduleFuncs", fields, "fa_I*", "fa*"),
    ]


def helpers(types, seq, steps, values):
    equations(
        types,
        "def $subst_all_deftypes(eps, tu*) = eps",
        "def $subst_all_deftypes(dt_1 dt*, tu*) = $subst_all_deftype(dt_1, tu*) $subst_all_deftypes(dt*, tu*)",
        "def $subst_tabletype((at lim rt), tv*, tu*) = at lim $subst_reftype(rt, tv*, tu*)",
        "def $subst_reftype((REF null? ht), tv*, tu*) = REF null? $subst_heaptype(ht, tv*, tu*)",
        "def $subst_heaptype(ht, tv*, tu*) = ht -- otherwise",
    )
    for kind, var in [
        ("reftype", "rt"),
        ("tabletype", "tt"),
        ("memtype", "mt"),
        ("globaltype", "gt"),
    ]:
        equations(
            types,
            f"def $subst_all_{kind}({var}, tu^n) = $subst_{kind}({var}, (_IDX i)^(i<n), tu^n)",
        )
    equations(
        seq,
        "def $concat_(syntax X, eps) = eps",
        "def $concat_(syntax X, (w*) (w'*)*) = w* ++ $concat_(X, (w'*)*)",
    )
    check(values, "Num_ok", "s |- CONST nt c : nt")
    check(values, "Val_ok/num", "s |- num : nt", "-- Num_ok: s |- num : nt")
    check(
        steps,
        "Step/read",
        "z; instr* ~> z; instr'*",
        "-- Step_read: z; instr* ~> instr'*",
    )
    check(steps, "Steps/refl", "z; instr* ~>* z; instr*")
    check(
        steps,
        "Steps/trans",
        "z; instr* ~>* z''; instr''*",
        "-- Step: z; instr* ~> z'; instr'*",
        "-- Steps: z'; instr'* ~>* z''; instr''*",
    )
    check(
        steps,
        "Step/ctxt-instrs",
        "z; val* instr* instr_1* ~> z'; val* instr'* instr_1*",
        "-- Step: z; instr* ~> z'; instr'*",
        r"-- if (val* =/= eps \/ instr_1* =/= eps)",
    )


def initialization(modules, steps, values):
    check(
        values,
        "Externaddr_ok/func",
        "s |- FUNC a : FUNC funcinst.TYPE",
        "-- if s.FUNCS[a] = funcinst",
    )
    check(
        steps, "Eval_expr", "z; instr* ~>* z'; val*", "-- Steps: z; instr* ~>* z'; val*"
    )
    check(steps, "Step_read/ref.null", "z; (REF.NULL ht) ~> REF.NULL_ADDR")
    check(
        steps,
        "Step_read/ref.func",
        "z; (REF.FUNC x) ~> (REF.FUNC_ADDR $f(z).MODULE.FUNCS[x])",
    )
    equations(
        modules,
        "def $evalexprs(z, eps) = (z, eps)",
        "def $evalexprs(z, expr expr'*) = (z'', ref ref'*) ---- -- Eval_expr: z; expr ~>* z'; ref -- if (z'', ref'*) = $evalexprs(z', expr'*)",
        "def $evalexprss(z, eps) = (z, eps)",
        "def $evalexprss(z, expr* expr'**) = (z'', ref* ref'**) ---- -- if (z', ref*) = $evalexprs(z, expr*) -- if (z'', ref'**) = $evalexprss(z', expr'**)",
        "def $evalglobals(z, eps, eps) = (z, eps)",
        "def $evalglobals(z, gt gt'*, expr expr'*) = (z'', val val'*) ---- -- Eval_expr: z; expr ~>* z'; val -- if z' = s; f -- if (s', a) = $allocglobal(s, gt, val) -- if (z'', val'*) = $evalglobals((s'; f[.MODULE.GLOBALS =++ a]), gt'*, expr'*)",
    )
    seq = clauses(modules, "instantiate(s, module, externaddr*)")
    require(
        len(seq) == 17
        and seq[:7]
        == [
            "s''''; {MODULE moduleinst}; instr_E* instr_D* instr_S? -- Module_ok: |- module : xt_I* -> xt_E* -- (Externaddr_ok: s |- externaddr : xt_I)*",
            MODULE,
            "global* = (GLOBAL globaltype expr_G)*",
            "table* = (TABLE tabletype expr_T)*",
            "data* = (DATA byte* datamode)*",
            "elem* = (ELEM reftype expr_E* elemmode)*",
            "start? = (START x)?",
        ]
        and seq[8:13]
        == [
            "z = s; {MODULE moduleinst_0}",
            "(z', val_G*) = $evalglobals(z, globaltype*, expr_G*)",
            "(z'', ref_T*) = $evalexprs(z', expr_T*)",
            "(z''', ref_E**) = $evalexprss(z'', expr_E**)",
            "z''' = s'''; f",
        ]
        and seq[14:]
        == [
            "instr_D* = $concat_(instr, $rundata_(i_D, data*[i_D])^(i_D<|data*|))",
            "instr_E* = $concat_(instr, $runelem_(i_E, elem*[i_E])^(i_E<|elem*|))",
            "instr_S? = (CALL x)?",
        ],
        "instantiate sequence",
    )
    funcs = pattern(
        "moduleinst_0 = { TYPES $alloctypes(type*), GLOBALS $globalsxa(externaddr*), FUNCS @ \\ }",
        seq[7],
        "[^}]+",
    )
    initial = pattern(
        "(s'''', moduleinst) = $allocmodule(@, module, externaddr*, val_G*, ref_T*, (ref_E*)*)",
        seq[13],
        "s(?:''')?",
    )
    return [
        appender("evalFuncs", funcs, "$funcsxa(externaddr*)", PREDICT),
        "def keepGlobals : Bool := " + str(initial != "s").lower(),
    ]


def segment(modules, steps, config):
    equations(
        config,
        "def $store((s; f)) = s",
        "def $frame((s; f)) = f",
        "def $s(z) = $store(z)",
        "def $f(z) = $frame(z)",
        "def $sof(z) = $store(z)",
        "def $fof(z) = $frame(z)",
        "def $table(z, x) = $sof(z).TABLES[$fof(z).MODULE.TABLES[x]]",
        "def $elem(z, x) = $sof(z).ELEMS[$fof(z).MODULE.ELEMS[x]]",
        "def $with_table(z, x, i, r) = $sof(z)[.TABLES[$fof(z).MODULE.TABLES[x]].REFS[i] = r]; $fof(z)",
        "def $with_elem(z, x, r*) = $sof(z)[.ELEMS[$fof(z).MODULE.ELEMS[x]].REFS = r*]; $fof(z)",
    )
    src, count, table, elem, drop = pattern(
        "instr* (CONST I32 @) (CONST I32 @) (TABLE.INIT @ @) (ELEM.DROP @)",
        body(modules, "runelem_(x, ELEM rt e^n (ACTIVE y instr*))"),
        "[0n]",
        "[0n]",
        "[xy]",
        "[xy]",
        "[xy]",
    )
    head = "z; (CONST at i) (CONST I32 j) (CONST I32 n) (TABLE.INIT x y) ~>"
    # Both later rules say "otherwise". Even n = 0 can trap.
    require(
        re.findall(r"^rule Step_read/table\.init-([^:]+):", steps, re.M)
        == ["oob", "zero", "succ"],
        "changed table.init priority",
    )
    check(
        steps, "Step_read/table.init-zero", head + " eps", "-- otherwise", "-- if n = 0"
    )
    trap, bar, guard = read(steps, "Step_read/table.init-oob")
    require(trap == head + " TRAP" and bar == "---- ----", "table.init trap")
    left, right = pattern(
        "-- if $(i + n) @ |$table(z, x).REFS| \\/ $(j + n) @ |$elem(z, y).REFS|",
        guard,
        ">=?",
        ">=?",
    )
    copy, write, again, cond = read(steps, "Step_read/table.init-succ")
    require(
        copy == head
        and write == "(CONST at i) $elem(z,y).REFS[j] (TABLE.SET x)"
        and cond == "-- otherwise",
        "table.init copy",
    )
    to_step, from_step = pattern(
        "(CONST at $(i+@)) (CONST I32 $(j+@)) (CONST I32 $(n-1)) (TABLE.INIT x y)",
        again,
        "[0-9]+",
        "[0-9]+",
    )
    check(
        steps,
        "Step/table.set-val",
        "z; (CONST at i) ref (TABLE.SET x) ~> $with_table(z, x, i, ref); eps",
        "-- if i < |$table(z, x).REFS|",
    )
    check(
        steps,
        "Step/table.set-oob",
        "z; (CONST at i) ref (TABLE.SET x) ~> z; TRAP",
        "-- if i >= |$table(z, x).REFS|",
    )
    check(steps, "Step/elem.drop", "z; (ELEM.DROP x) ~> $with_elem(z, x, eps); eps")
    # A changed production may no longer use one of its arguments. Emit
    # a well-formed definition so that replay tests the actual equation.
    variables = {src, count, table, elem, drop, "offset"}
    args = " ".join(v if v in variables else "_" + v for v in ("x", "y", "offset", "n"))
    return [
        "inductive Op where",
        "  | push (v : Nat)",
        "  | init (table elem : Nat)",
        "  | drop (elem : Nat)",
        f"def segment ({args} : Nat) : List Op :=",
        f"  [.push offset,.push {src},.push {count},.init {table} {elem},.drop {drop}]",
        "def exceeds (i j n capacity source : Nat) : Bool :=",
        f"  decide (i + n {left} capacity \u2228 j + n {right} source)",
        f"def advanceTable (i : Nat) := i + {int(to_step)}",
        f"def advanceElem (j : Nat) := j + {int(from_step)}",
    ]


def invocation(modules, steps):
    equations(
        modules,
        "def $invoke(s, funcaddr, val*) = s; {MODULE {}}; val* (REF.FUNC_ADDR funcaddr) (CALL_REF s.FUNCS[funcaddr].TYPE) ---- -- Expand: s.FUNCS[funcaddr].TYPE ~~ FUNC t_1* -> t_2* -- (Val_ok: s |- val : t_1)*",
    )
    call, *premises, frame = read(steps, "Step/call_ref-func")
    require(
        premises
        == [
            "----",
            "-- if $s(z).FUNCS[a] = fi",
            "-- Expand: fi.TYPE ~~ FUNC t_1^n -> t_2^m",
            "-- if fi.CODE = FUNC x (LOCAL t)* (instr*)",
        ],
        "call_ref premises",
    )
    a, b = pattern(
        "z; val^n (REF.FUNC_ADDR a) (CALL_REF yy) ~> z; (FRAME_ @ \x60{f} (LABEL_ @ \x60{eps} instr*))",
        call,
        "[mn]",
        "[mn]",
    )
    slots = pattern("-- if f = {LOCALS @, MODULE fi.MODULE}", frame, "[^,]+")
    parts = slots.split()
    args = {"val^n": "args", "($default_(t))*": "defaults"}
    require(sorted(parts) == sorted(args), "initial locals")
    return [
        "def arities (_n _m : Nat) : Nat \u00d7 Nat := (_" + a + ",_" + b + ")",
        "def makeLocals {\u03b1 : Type} (args defaults : List \u03b1) := "
        + " ++ ".join(args[v] for v in parts),
    ]


def extract(sources):
    config, values, steps, modules = (
        active(sources[v]) for v in ("4.0", "4.1", "4.3", "4.4")
    )
    helpers(active(sources["1.2"]), active(sources["0.3"]), steps, values)
    return [
        "namespace Instantiation",
        *layout(config, modules),
        *allocation(modules),
        *initialization(modules, steps, values),
        *segment(modules, steps, config),
        *invocation(modules, steps),
        "end Instantiation",
    ]
