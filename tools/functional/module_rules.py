"""Read the module contexts and typing premises used by the numeric pilot.

Translate the binding lists in Module_ok into ordered columns. Resolve the
names of rules and variables here so that the Lean output contains only
closed constructors. Refuse unsupported changes to the selected premises.
"""

import re

from baseline import require
from productions import indented, only
from validation import active, check, read

SPACE = {
    "TYPES": "types",
    "GLOBALS": "globals",
    "FUNCS": "funcs",
    "REFS": "refs",
    "TAGS": "tags",
    "MEMS": "mems",
    "TABLES": "tables",
    "DATAS": "datas",
    "ELEMS": "elems",
}
SOURCE = {
    "dt'*": "types",
    "gt_I*": "importGlobals",
    "dt_I*": "importFuncs",
    "dt*": "funcs",
    "x*": "refs",
    "jt_I*": "importTags",
    "jt*": "tags",
    "gt*": "globals",
    "mt_I*": "importMems",
    "mt*": "mems",
    "tt_I*": "importTables",
    "tt*": "tables",
    "ok*": "datas",
    "rt*": "elems",
}
PHASE = {"C'": "prior", "C": "full"}


def enum(name, cases):
    return [
        f"inductive {name} where",
        "  | " + " | ".join(cases),
        "deriving DecidableEq",
        "",
    ]


def listing(values):
    return "[" + ",".join("." + x for x in values) + "]"


def equations(text, *rows):
    """Require complete equations, including indented conditions."""
    groups = re.split(r"^(?=\S)", text, flags=re.M)
    normalized = [" ".join(item.split()) for item in groups]
    for row in rows:
        require(normalized.count(" ".join(row.split())) == 1, "changed equation " + row)


def columns(fields, used):
    result = {}
    for binding in fields.split(", "):
        space, *parts = binding.split()
        require(space in SPACE and space not in result and parts, "module field")
        require(all(p in SOURCE for p in parts), "context source")
        used.extend(parts)
        result[space] = [SOURCE[p] for p in parts]
    return result


def contexts(modules, types):
    rows = iter(read(modules, "Module_ok"))

    def expect(line):
        require(next(rows, None) == line, "module premise " + line)

    expect(
        "|- MODULE type* import* tag* global* mem* table* func* data* elem* start? export* : $clos_moduletype(C, xt_I* -> xt_E*)"
    )
    expect("-- Types_ok: {} |- type* : dt'*")
    expect("-- (Import_ok: {TYPES dt'*} |- import : xt_I)*")
    expect("----")
    stages = {}
    for site, pattern in [
        ("tag", "-- (Tag_ok: @ |- tag : jt)*"),
        ("globals", "-- Globals_ok: @ |- global* : gt*"),
        ("memory", "-- (Mem_ok: @ |- mem : mt)*"),
        ("table", "-- (Table_ok: @ |- table : tt)*"),
        ("function", "-- (Func_ok: @ |- func : dt)*"),
        ("data", "-- (Data_ok: @ |- data : ok)*"),
        ("element", "-- (Elem_ok: @ |- elem : rt)*"),
        ("start", "-- (Start_ok: @ |- start : OK)?"),
        ("exported", "-- (Export_ok: @ |- export : nm xt_E)*"),
    ]:
        if site == "data":
            expect("----")
        phase = only(
            "^" + re.escape(pattern).replace("@", "(C'?)") + "$", next(rows, "")
        )
        stages[site] = PHASE[phase]
    expect("-- if $disjoint_(name, nm*)")
    expect("----")
    used = []
    added = columns(only(r"^-- if C = C' \+\+ \{(.+)\}$", next(rows, "")), used)
    expect("----")
    prior = columns(only(r"^-- if C' = \{(.+)\}$", next(rows, "")), used)
    require(sorted(used) == sorted(SOURCE), "incomplete context")
    expect("-- if x* = $funcidx_nonfuncs(global* mem* table* elem* export*)")
    expect("----")
    for kind, var in [
        ("tag", "jt"),
        ("global", "gt"),
        ("mem", "mt"),
        ("table", "tt"),
        ("func", "dt"),
    ]:
        project = f"${kind}sxt"
        expect(f"-- if {var}_I* = {project}(xt_I*)")
        equations(
            types,
            f"def {project}(eps) = eps",
            f"def {project}(({kind.upper()} {var}) xt*) = {var} {project}(xt*)",
            f"def {project}(externtype xt*) = {project}(xt*) -- otherwise",
        )
    require(not list(rows), "unexpected module premise")
    lines = [
        *enum("Space", SPACE.values()),
        *enum("Source", SOURCE.values()),
        *enum("Site", stages),
        *enum("Stage", PHASE.values()),
        "def stage : Site → Stage",
        *(f"  | .{name} => .{value}" for name, value in stages.items()),
    ]
    for name, fields in [("prior", prior), ("added", added)]:
        lines.extend(["", f"def {name} : Space → List Source"])
        for space, tag in SPACE.items():
            lines.append(f"  | .{tag} => {listing(fields.get(space, []))}")
    return lines


def references(src):
    """The data, function, start, type, tag and import lists are empty
    in the auxiliary module. Only elements and exports contribute FUNCS."""
    equations(
        src["2.4"],
        "def $funcidx_nonfuncs(global* mem* table* elem* export*) = $funcidx_module(MODULE eps eps eps global* mem* table* eps eps elem* eps export*)",
    )
    equations(
        src["1.4"],
        "def $funcidx_module(module) = $free_module(module).FUNCS",
        "def $free_global(GLOBAL globaltype expr) = $free_globaltype(globaltype) ++ $free_expr(expr)",
        "def $free_mem(MEMORY memtype) = $free_memtype(memtype)",
        "def $free_table(TABLE tabletype expr) = $free_tabletype(tabletype) ++ $free_expr(expr)",
        "def $free_elem(ELEM reftype expr* elemmode) = $free_reftype(reftype) ++ $free_list($free_expr(expr)*) ++ $free_elemmode(elemmode)",
        "def $free_elemmode(ACTIVE tableidx expr) = $free_tableidx(tableidx) ++ $free_expr(expr)",
        "def $free_export(EXPORT name externidx) = $free_externidx(externidx)",
    )
    equations(
        src["1.3"],
        "def $free_expr(instr*) = $free_list($free_instr(instr)*)",
        "def $free_instr(REF.FUNC funcidx) = $free_funcidx(funcidx)",
        "def $free_instr(REF.NULL heaptype) = $free_heaptype(heaptype)",
    )
    equations(
        src["1.2"],
        "def $free_absheaptype(absheaptype) = {}",
        "def $free_heaptype(absheaptype) = $free_absheaptype(absheaptype)",
        "def $free_addrtype(addrtype) = {}",
        "def $free_reftype(REF null? heaptype) = $free_heaptype(heaptype)",
        "def $free_tabletype(addrtype limits reftype) = $free_addrtype(addrtype) ++ $free_reftype(reftype)",
        "def $free_globaltype(mut? valtype) = $free_valtype(valtype)",
        "def $free_memtype(addrtype limits PAGE) = $free_addrtype(addrtype)",
    )
    for kind in ["func", "mem", "global", "table"]:
        if kind != "table":
            equations(
                src["1.1"],
                f"def $free_externidx({kind.upper()} {kind}idx) = $free_{kind}idx({kind}idx)",
            )
        if kind != "func":  # free_funcidx is read by productions.free_indices
            equations(
                src["1.1"],
                f"def $free_{kind}idx({kind}idx) = {{{kind.upper()}S {kind}idx}}",
            )
    rhs = indented(
        src["1.4"],
        r"def \$free_module\(MODULE type\* import\* tag\* global\* mem\* table\* func\* data\* elem\* start\? export\*\) =",
    )
    order = []
    for part in " ".join(rhs.split()).split(" ++ "):
        if part == "$free_opt($free_start(start)?)":
            order.append("start")
        else:
            order.append(only(r"^\$free_list\(\$free_(\w+)\(\1\)\*\)$", part))
    require(
        sorted(order)
        == sorted(
            [
                "type",
                "import",
                "tag",
                "global",
                "mem",
                "table",
                "func",
                "data",
                "elem",
                "start",
                "export",
            ]
        ),
        "free module inventory",
    )
    sources = {"elem": "elements", "export": "exports"}
    # Both REF.FUNC and FUNC exports end at this same free-index rule.
    if (
        only(r"^def \$free_funcidx\(funcidx\) = \{(\w+) funcidx\}$", src["1.1"])
        != "FUNCS"
    ):
        order = []
    return [
        *enum("Origin", sources.values()),
        "def refOrder : List Origin := "
        + listing(sources[k] for k in order if k in sources),
    ]


def definitions(src):
    """Only singleton final function groups with no supertypes occur.
    Numeric arguments and results have no variables under substitution."""
    types = src["2.1"]
    modules = src["2.4"]
    check(modules, "Types_ok/empty", "C |- eps : eps")
    check(
        modules,
        "Types_ok/cons",
        "C |- type_1 type* : dt_1* dt*",
        "-- Type_ok: C |- type_1 : dt_1*",
        "-- Types_ok: C ++ {TYPES dt_1*} |- type* : dt*",
    )
    check(
        modules,
        "Type_ok",
        "C |- TYPE rectype : dt*",
        "-- if x = |C.TYPES|",
        "-- if dt* = $rolldt(x, rectype)",
        "-- Rectype_ok: C ++ {TYPES dt*} |- rectype : OK(x)",
    )
    for rule, n, suffix in [("Rectype_ok", "x", ""), ("Rectype_ok2", "i", "2")]:
        check(types, rule + "/empty", f"C |- REC eps : OK({n})")
        check(
            types,
            rule + "/cons",
            f"C |- REC (subtype_1 subtype*) : OK({n})",
            f"-- Subtype_ok{suffix}: C |- subtype_1 : OK({n})",
            f"-- Rectype_ok{suffix}: C |- REC subtype* : OK($({n}+1))",
        )
    check(
        types,
        "Subtype_ok",
        "C |- SUB FINAL? (_IDX x)* comptype : OK(x_0)",
        "-- if |x*| <= 1",
        "-- (if x < x_0)*",
        "-- (if $unrolldt(C.TYPES[x]) = SUB yy* comptype')*",
        "----",
        "-- Comptype_ok: C |- comptype : OK",
        "-- (Comptype_sub: C |- comptype <: comptype')*",
    )
    check(
        types,
        "Subtype_ok2",
        "C |- SUB FINAL? typeuse* comptype : OK(i)",
        "-- if |typeuse*| <= 1",
        "-- (Typeuse_ok: C |- typeuse : OK)*",
        "-- (if $before(typeuse, i))*",
        "----",
        "-- (if $unrollht_(C, typeuse) = SUB typeuse'* comptype')*",
        "----",
        "-- Comptype_ok: C |- comptype : OK",
        "-- (Comptype_sub: C |- comptype <: comptype')*",
    )
    check(
        types,
        "Comptype_ok/func",
        "C |- FUNC t_1* -> t_2* : OK",
        "-- Resulttype_ok: C |- t_1* : OK",
        "-- Resulttype_ok: C |- t_2* : OK",
    )
    check(
        types,
        "Deftype_ok",
        "C |- _DEF rectype i : OK",
        "-- Rectype_ok2: C, RECS subtype^n |- rectype : OK(0)",
        "-- if rectype = REC subtype^n",
        "-- if i < n",
    )
    check(
        types,
        "Typeuse_ok/deftype",
        "C |- deftype : OK",
        "-- Deftype_ok: C |- deftype : OK",
    )
    check(
        types,
        "Typeuse_ok/typeidx",
        "C |- _IDX typeidx : OK",
        "-- if C.TYPES[typeidx] = dt",
    )
    check(
        types,
        "Externtype_ok/func",
        "C |- FUNC typeuse : OK",
        "-- Typeuse_ok: C |- typeuse : OK",
        "-- Expand_use: typeuse ~~_C $($(FUNC t_1* -> t_2*))",
    )
    check(
        modules,
        "Import_ok",
        "C |- IMPORT name_1 name_2 xt : $clos_externtype(C, xt)",
        "-- Externtype_ok: C |- xt : OK",
    )
    equations(
        types,
        "rule Expand: deftype ~~ comptype   -- if $unrolldt(deftype) = SUB final? typeuse* comptype",
    )
    equations(
        types,
        "rule Expand_use/typeidx: _IDX typeidx ~~_C comptype  -- Expand: C.TYPES[typeidx] ~~ comptype",
    )
    equations(
        src["2.0"],
        "def $clos_externtype(C, xt) = $subst_all_externtype(xt, dt*) -- if dt* = $clos_deftypes(C.TYPES)",
        "def $clos_moduletype(C, mmt) = $subst_all_moduletype(mmt, dt*) -- if dt* = $clos_deftypes(C.TYPES)",
        "def $clos_deftypes(eps) = eps",
        "def $clos_deftypes(dt* dt_n) = dt'* $subst_all_deftype(dt_n, dt'*) -- if dt'* = $clos_deftypes(dt*)",
    )
    equations(
        src["1.2"],
        "def $rollrt(x, rectype) = REC ($subst_subtype(subtype, ((_IDX $(x + i)))^(i<n), (REC i)^(i<n)))^n -- if rectype = REC subtype^n",
        "def $unrollrt(rectype) = REC ($subst_subtype(subtype, (REC i)^(i<n), (_DEF rectype i)^(i<n)))^n -- if rectype = REC subtype^n",
        "def $rolldt(x, rectype) = (_DEF (REC subtype^n) i)^(i<n) -- if $rollrt(x, rectype) = REC subtype^n",
        "def $unrolldt(_DEF rectype i) = subtype*[i] -- if $unrollrt(rectype) = REC subtype*",
        "def $subst_numtype(nt, tv*, tu*) = nt",
        "def $subst_valtype(nt, tv*, tu*) = $subst_numtype(nt, tv*, tu*)",
        "def $subst_comptype((FUNC t_1* -> t_2*), tv*, tu*) = FUNC $subst_valtype(t_1, tv*, tu*)* -> $subst_valtype(t_2, tv*, tu*)*",
        "def $subst_subtype((SUB final? tu'* ct), tv*, tu*) = SUB final? $subst_typeuse(tu', tv*, tu*)* $subst_comptype(ct, tv*, tu*)",
        "def $subst_deftype((_DEF qt i), tv*, tu*) = _DEF $subst_rectype(qt, tv*, tu*) i",
        "def $subst_rectype((REC st*), tv*, tu*) = REC $subst_subtype(st, tv'*, tu'*)* -- if (tv'*, tu'*) = $minus_recs(tv*, tu*)",
        "def $minus_recs(eps, eps) = (eps, eps)",
        "def $minus_recs((_IDX x) tv*, tu_1 tu*) = ((_IDX x) tv'*, tu_1 tu'*) -- if (tv'*, tu'*) = $minus_recs(tv*, tu*)",
        "def $subst_typeuse(tv', tv*, tu*) = $subst_typevar(tv', tv*, tu*)",
        "def $subst_typeuse(dt, tv*, tu*) = $subst_deftype(dt, tv*, tu*)",
        "def $subst_typevar(tv, eps, eps) = tv",
        "def $subst_typevar(tv, tv_1 tv'*, tu_1 tu'*) = tu_1 -- if tv = tv_1",
        "def $subst_typevar(tv, tv_1 tv'*, tu_1 tu'*) = $subst_typevar(tv, tv'*, tu'*) -- otherwise",
        "def $subst_globaltype((mut? t), tv*, tu*) = mut? $subst_valtype(t, tv*, tu*)",
        "def $subst_memtype((at lim PAGE), tv*, tu*) = at lim PAGE",
        "def $subst_externtype((FUNC tu'), tv*, tu*) = FUNC $subst_typeuse(tu', tv*, tu*)",
        "def $subst_externtype((GLOBAL gt), tv*, tu*) = GLOBAL $subst_globaltype(gt, tv*, tu*)",
        "def $subst_externtype((MEM mt), tv*, tu*) = MEM $subst_memtype(mt, tv*, tu*)",
        "def $subst_moduletype(xt_1* -> xt_2*, tv*, tu*) = $subst_externtype(xt_1, tv*, tu*)* -> $subst_externtype(xt_2, tv*, tu*)*",
        "def $subst_all_deftype(dt, tu^n) = $subst_deftype(dt, (_IDX i)^(i<n), tu^n)",
        "def $subst_all_externtype(xt, tu^n) = $subst_externtype(xt, (_IDX i)^(i<n), tu^n)",
        "def $subst_all_moduletype(mmt, tu^n) = $subst_moduletype(mmt, (_IDX i)^(i<n), tu^n)",
    )


def field(line, pattern):
    space = only("^" + re.escape(pattern).replace("@", "([A-Z]+)") + "$", line)
    require(space in SPACE, "unknown context field")
    return "." + SPACE[space]


def constants(src):
    modules, instr, sub, types = (src[k] for k in ("2.4", "2.3", "2.2", "2.1"))
    check(types, "Globaltype_ok", "C |- MUT? t : OK", "-- Valtype_ok: C |- t : OK")
    check(types, "Heaptype_ok/abs", "C |- absheaptype : OK")
    check(
        types,
        "Heaptype_ok/typeuse",
        "C |- typeuse : OK",
        "-- Typeuse_ok: C |- typeuse : OK",
    )
    check(
        types,
        "Reftype_ok",
        "C |- REF NULL? heaptype : OK",
        "-- Heaptype_ok: C |- heaptype : OK",
    )
    check(sub, "Heaptype_sub/refl", "C |- heaptype <: heaptype")
    check(
        sub,
        "Heaptype_sub/func",
        "C |- deftype <: FUNC",
        "-- Expand: deftype ~~ FUNC t_1* -> t_2*",
    )
    check(
        sub,
        "Valtype_sub/ref",
        "C |- reftype_1 <: reftype_2",
        "-- Reftype_sub: C |- reftype_1 <: reftype_2",
    )
    for rule, lhs, rhs in [
        ("nonnull", "REF", "REF"),
        ("null", "REF NULL?", "REF NULL"),
    ]:
        check(
            sub,
            "Reftype_sub/" + rule,
            f"C |- {lhs} ht_1 <: {rhs} ht_2",
            "-- Heaptype_sub: C |- ht_1 <: ht_2",
        )
    check(
        instr,
        "Instr_ok/ref.null",
        "C |- REF.NULL ht : eps -> (REF NULL ht)",
        "-- Heaptype_ok: C |- ht : OK",
    )
    result, lookup, member = read(instr, "Instr_ok/ref.func")
    nullable = only(r"^C \|- REF\.FUNC x : eps -> \(REF (NULL )?dt\)$", result)
    for rule, syntax in [
        ("const", "CONST nt c_nt"),
        ("ref.null", "REF.NULL ht"),
        ("ref.func", "REF.FUNC x"),
    ]:
        check(instr, "Instr_const/" + rule, f"C |- ({syntax}) CONST")
    equations(
        instr,
        "rule Expr_const: C |- instr* CONST\n  -- (Instr_const: C |- instr CONST)*",
    )
    check(
        instr,
        "Expr_ok_const",
        "C |- expr : t CONST",
        "-- Expr_ok: C |- expr : t",
        "-- Expr_const: C |- expr CONST",
    )
    check(modules, "Globals_ok/empty", "C |- eps : eps")
    check(
        modules,
        "Globals_ok/cons",
        "C |- global_1 global* : gt_1 gt*",
        "-- Global_ok: C |- global_1 : gt_1",
        "-- Globals_ok: C ++ {GLOBALS gt_1} |- global* : gt*",
    )
    check(
        modules,
        "Global_ok",
        "C |- GLOBAL globaltype expr : globaltype",
        "-- Globaltype_ok: C |- globaltype : OK",
        "-- if globaltype = MUT? t",
        "-- Expr_ok_const: C |- expr : t CONST",
    )
    check(
        modules,
        "Mem_ok",
        "C |- MEMORY memtype : memtype",
        "-- Memtype_ok: C |- memtype : OK",
    )
    check(
        modules,
        "Table_ok",
        "C |- TABLE tabletype expr : tabletype",
        "-- Tabletype_ok: C |- tabletype : OK",
        "-- if tabletype = at lim rt",
        "-- Expr_ok_const: C |- expr : rt CONST",
    )
    check(
        modules,
        "Elem_ok",
        "C |- ELEM elemtype expr* elemmode : elemtype",
        "-- Reftype_ok: C |- elemtype : OK",
        "-- (Expr_ok_const: C |- expr : elemtype CONST)*",
        "-- Elemmode_ok: C |- elemmode : elemtype",
    )
    mode, target, coerce, offset = read(modules, "Elemmode_ok/active")
    require(
        [mode, coerce, offset]
        == [
            "C |- ACTIVE x expr : rt",
            "-- Reftype_sub: C |- rt <: rt'",
            "-- Expr_ok_const: C |- expr : at CONST",
        ],
        "active segment",
    )
    lines = [
        "def refFuncs : Space := " + field(lookup, "-- if C.@[x] = dt"),
        "def refMembers : Space := " + field(member, "-- if x <- C.@"),
        "def refNullable : Bool := " + ("true" if nullable else "false"),
        "def targetTables : Space := " + field(target, "-- if C.@[x] = at lim rt'"),
    ]
    check(
        modules,
        "Export_ok",
        "C |- EXPORT name externidx : name xt",
        "-- Externidx_ok: C |- externidx : xt",
    )
    equations(
        src["0.3"],
        "def $disjoint_(syntax X, eps) = true",
        r"def $disjoint_(syntax X, w w'*) = ~(w <- w'*) /\ $disjoint_(X, w'*)",
    )
    for kind, ty in [("func", "dt"), ("mem", "mt"), ("global", "gt")]:
        head, index = read(modules, "Externidx_ok/" + kind)
        require(head == f"C |- {kind.upper()} x : {kind.upper()} {ty}", "export type")
        source = field(index, f"-- if C.@[x] = {ty}")
        lines.append(f"def {kind}Exports : Space := {source}")
    return lines


def extract(sources):
    src = {
        k: active(v)
        for k, v in sources.items()
        if k.startswith(("1.", "2.")) or k == "0.3"
    }
    definitions(src)
    return [
        "namespace Linking",
        "",
        *contexts(src["2.4"], src["1.2"]),
        "",
        *references(src),
        "",
        *constants(src),
        "",
        "end Linking",
    ]
