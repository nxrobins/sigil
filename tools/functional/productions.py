"""Specialize the pinned binary grammar for the three pilot modules.

A change to a literal is reflected in the generated data. A change to the
shape of a selected rule requires review of its Lean interpretation.
"""

import re

from baseline import require

# Names in Bmodule, sorted by semantic role here. Wire order is read below.
SECTIONS = {
    "type": ("type*", "Btype"),
    "import": ("import*", "Bimport"),
    "func": ("typeidx*", "Btypeidx"),
    "table": ("table*", "Btable"),
    "mem": ("mem*", "Bmem"),
    "global": ("global*", "Bglobal"),
    "export": ("export*", "Bexport"),
    "elem": ("elem*", "Belem"),
    "code": ("(local*, expr)*", "Bcode"),
    "tag": ("tag*", "Btag"),
    "start": ("start?", "Bstart"),
    "data": ("data*", "Bdata"),
    "datacnt": ("n?", "Bdatacnt"),
}


def only(pattern, text):
    (value,) = re.findall(pattern, text, re.MULTILINE)
    return value


def indented(text, header):
    """Include premises after blank or comment-only lines."""
    return only(rf"^{header}\n((?:[ \t][^\n]*\n|\n)+)(?=\S|\Z)", text)


def rule(text, name):
    """Return whole alternatives, including their continuation lines and guards."""
    body = indented(text, rf"grammar B{re.escape(name)}(?:\([^\n]*\))? : [^\n]*=")
    return [
        " ".join(item.split()) for item in re.split(r"^  \| ", body, flags=re.M)[1:]
    ]


def fixed(text, name, expected):
    require(rule(text, name).count(expected) == 1, "changed production B" + name)


def literal(text, name, template):
    pattern = re.escape(template).replace("@", r"(0x[0-9a-fA-F]{2})")
    return only("^" + pattern + "$", "\n".join(rule(text, name))).lower()


def exact(text, line):
    only("^" + re.escape(line) + "$", text)


def sequences(text):
    """Check all equations used for optional fields, flattening and effects."""
    selected = [
        " ".join(line.split())
        for line in text.splitlines()
        if re.match(r"^def \$(?:opt|concat|setminus1?)_\(", line) and " = " in line
    ]
    require(
        selected
        == [
            "def $opt_(syntax X, eps) = eps",
            "def $opt_(syntax X, w) = w",
            "def $concat_(syntax X, eps) = eps",
            "def $concat_(syntax X, (w*) (w'*)*) = w* ++ $concat_(X, (w'*)*)",
            "def $setminus_(syntax X, eps, w*) = eps",
            "def $setminus_(syntax X, w_1 w'*, w*) = $setminus1_(X, w_1, w*) ++ $setminus_(X, w'*, w*)",
            "def $setminus1_(syntax X, w, eps) = w",
            "def $setminus1_(syntax X, w, w_1 w'*) = eps -- if w = w_1",
            "def $setminus1_(syntax X, w, w_1 w'*) = $setminus1_(X, w, w'*) -- otherwise",
        ],
        "unsupported sequence helpers",
    )


def assembly(modules):
    """Check the binders including omitted fields, interleaved customs and join."""
    fixed(modules, "section_", "N:Bbyte len:Bu32 en*:BX => en* -- if len = ||BX||")
    fixed(modules, "section_", "eps => eps")
    fixed(modules, "custom", "Bname Bbyte* => ()")
    ids = {}
    for name, (_, grammar) in SECTIONS.items():
        (production,) = rule(modules, name + "sec")
        if name in {"start", "datacnt"}:
            ty = "start" if name == "start" else "u32"
            suffix = rf"{grammar}\) => \$opt_\({ty}, \1\)"
        else:
            suffix = rf"Blist\({grammar}\)\) => \1"
        _, number = only(r"^(\w+\*?):Bsection_\((\d+), " + suffix + "$", production)
        ids[name] = int(number)
    ids["custom"] = int(
        only(r"^Bsection_\((\d+), Bcustom\) => \(\)$", *rule(modules, "customsec"))
    )
    require(
        len(set(ids.values())) == len(ids) and max(ids.values()) < 256,
        "section identifiers",
    )
    lines = [f"def {name}Id : UInt8 := {n}" for name, n in ids.items()]
    for name in ("magic", "version"):
        word = only(
            rf"^grammar B{name} : \(\) = ((?:0x[\da-fA-F]{{2}} ){{4}})=> \(\)$", modules
        )
        lines.append(f"def {name}Bytes : Bytes := [{','.join(word.lower().split())}]")
    (body,) = rule(modules, "module")
    lhs, rhs = body.split(" => ")
    require(
        rhs
        == (
            "MODULE type* import* tag* global* mem* table* func* data* elem* start? export* "
            "---- -- (if n = |data*|)? -- if (n? =/= eps \\/ $dataidx_funcs(func*) = eps) "
            "-- (if func = FUNC typeidx local* expr)*"
        ),
        "module side conditions",
    )
    first, *fields, last = lhs.split(" Bcustomsec*")
    require((first, last) == ("Bmagic Bversion", ""), "module framing")
    order = []
    for item in fields:
        binder, name = only(r"^ (.+):B(\w+)sec$", item)
        require(binder == SECTIONS[name][0], "section binding")
        order.append(name)
    require(sorted(order) == sorted(SECTIONS), "module inventory")
    lines.append(
        "def sectionOrder : Bytes := [" + ",".join(n + "Id" for n in order) + "]"
    )
    return lines


def forms(sources):
    vals, types, instr, modules = (sources[k] for k in ("5.1", "5.2", "5.3", "5.4"))
    lines = assembly(modules)
    fixed(vals, "list", "n:Bu32 (el:BX)^n => el^n")
    fixed(vals, "name", "b*:Blist(Bbyte) => name -- if $utf8(name) = b*")
    exact(vals, "def $utf8(ch*) = $concat_(byte, $utf8single(ch)*)")
    ascii_end = only(
        r"^def \$utf8single\(ch\) = b\n  -- if ch < U\+([0-9A-F]{4})\n  -- if ch = b$",
        vals,
    )
    lines.append(f"def singleLimit : Nat := {int(ascii_end, 16)}")
    for kind in ["func", "local", "label", "type", "mem", "global", "table"]:
        only(rf"^grammar B{kind}idx : {kind}idx = (\w):Bu32 => \1$", vals)
    for name, expected in [
        ("valtype", "nt:Bnumtype => nt"),
        ("resulttype", "t*:Blist(Bvaltype) => t*"),
        ("subtype", "ct:Bcomptype => SUB FINAL eps ct"),
        ("rectype", "st:Bsubtype => REC st"),
        ("reftype", "ht:Babsheaptype => REF NULL ht"),
        ("tabletype", "rt:Breftype (at,lim):Blimits => at lim rt"),
        ("memtype", "(at,lim):Blimits => at lim PAGE"),
        ("globaltype", "t:Bvaltype mut?:Bmut => mut? t"),
    ]:
        fixed(types, name, expected)
    for name, expected in [
        ("type", "qt:Brectype => TYPE qt"),
        ("import", "nm_1:Bname nm_2:Bname xt:Bexterntype => IMPORT nm_1 nm_2 xt"),
        ("export", "nm:Bname xx:Bexternidx => EXPORT nm xx"),
        (
            "table",
            "tt:Btabletype => TABLE tt (REF.NULL ht) -- if tt = at lim (REF NULL? ht)",
        ),
        ("mem", "mt:Bmemtype => MEMORY mt"),
        ("global", "gt:Bglobaltype e:Bexpr => GLOBAL gt e"),
        ("locals", "n:Bu32 t:Bvaltype => (LOCAL t)^n"),
        ("code", "len:Bu32 code:Bfunc => code -- if len = ||Bfunc||"),
    ]:
        fixed(modules, name, expected)
    for sym, source, grammar, pattern in [
        (
            "functionType",
            types,
            "comptype",
            "@ t_1*:Bresulttype t_2*:Bresulttype => FUNC t_1* -> t_2*",
        ),
        ("functionImport", types, "externtype", "@ x:Btypeidx => FUNC (_IDX x)"),
        ("funcRef", types, "absheaptype", "@ => FUNC"),
        ("mutable", types, "mut", "@ => MUT"),
        ("openLimits", types, "limits", "@ n:Bu64 => (I32, `[n .. eps])"),
        ("boundedLimits", types, "limits", "@ n:Bu64 m:Bu64 => (I32, `[n .. m])"),
        ("elementKind", modules, "elemkind", "@ => REF FUNC"),
    ] + [
        (kind + "Export", vals, "externidx", f"@ x:B{kind}idx => {kind.upper()} x")
        for kind in ("func", "mem", "global")
    ]:
        lines.append(f"def {sym}Byte : UInt8 := {literal(source, grammar, pattern)}")
    mode = only(
        r"^(\d+):Bu32 x:Btableidx e:Bexpr rt:Belemkind y\*:Blist\(Bfuncidx\) => ELEM rt \(REF.FUNC y\)\* \(ACTIVE x e\)$",
        "\n".join(rule(modules, "elem")),
    )
    lines.append(f"def explicitTableMode : Nat := {int(mode)}")
    width = only(
        r"^loc\*\*:Blist\(Blocals\) e:Bexpr => \(\$concat_\(local, loc\*\*\), e\) -- if \$\(\|\$concat_\(local, loc\*\*\)\| < 2\^(\d+)\)$",
        *rule(modules, "func"),
    )
    lines.append(f"def localBits : Nat := {int(width)}")
    exponent = only(
        r"^n:Bu32 m:Bu64 => \(0, \{ALIGN n, OFFSET m\}\) -- if \$\(n < 2\^(\d+)\)$",
        "\n".join(rule(instr, "memarg")),
    )
    lines.append(f"def implicitMemoryBits : Nat := {int(exponent)}")
    return lines


def free_indices(sources, atoms):
    """Read the index spaces contributing to the DATAS side condition.

    Project only space membership, never counts, index values or label depth.
    Local and label updates do not affect the data projection.
    """
    vals, types, instr, modules = (sources[k] for k in ("1.1", "1.2", "1.3", "1.4"))
    for line in [
        "def $free_opt(eps) = {}",
        "def $free_list(eps) = {}",
        "def $free_list(free free'*) = free ++ $free_list(free'*)",
        "def $free_typeidx(typeidx) = {TYPES typeidx}",
    ]:
        exact(vals, line)
    exact(types, "def $free_numtype(numtype) = {}")
    exact(types, "def $free_valtype(numtype) = $free_numtype(numtype)")
    exact(modules, "def $free_local(LOCAL t) = $free_valtype(t)")
    exact(
        modules,
        "def $free_func(FUNC typeidx local* expr) =\n"
        "  $free_typeidx(typeidx) ++ $free_list($free_local(local)*) ++\n"
        "  $free_block(expr)[.LOCALS = eps]",
    )
    exact(modules, "def $dataidx_funcs(func*) = $free_list($free_func(func)*).DATAS")
    for line in [
        "def $free_block(instr*) = free[.LABELS = $shift_labelidxs(free.LABELS)]\n"
        "  -- if free = $free_list($free_instr(instr)*)",
        "def $free_blocktype(_RESULT valtype?) = $free_opt($free_valtype(valtype)?)",
        "def $free_instr(BLOCK blocktype instr*) = $free_blocktype(blocktype) ++ $free_block(instr*)",
        "def $free_instr(LOOP blocktype instr*) = $free_blocktype(blocktype) ++ $free_block(instr*)",
        "def $free_instr(IF blocktype instr_1* ELSE instr_2*) =\n"
        "  $free_blocktype(blocktype) ++ $free_block(instr_1*) ++ $free_block(instr_2*)",
    ]:
        exact(instr, line)
    spaces = {
        "FUNCS": ".func",
        "LOCALS": ".localVar",
        "LABELS": ".label",
        "MEMS": ".mem",
        "DATAS": ".data",
    }
    lines = [
        "inductive IndexSpace where",
        "  | func | localVar | label | mem | data",
        "deriving DecidableEq",
        "",
        "def spaces : Inst → List IndexSpace",
    ]
    for case, form, _ in atoms:
        op = re.escape(form.split()[0])
        args, body = only(
            rf"^def \$free_instr\({op}\b([^)]*)\) =((?:[^\n]|\n  )+)$", instr
        )
        terms = " ".join(body.split())
        refs = []
        for term in [] if terms == "{}" else terms.split(" ++ "):
            kind, arg = only(r"^\$free_(\w+)\((\w+)\)$", term)
            require(
                arg in args.split() and re.fullmatch(kind + r"(?:_\d+)?", arg),
                "free index argument",
            )
            if kind != "numtype":
                target = only(
                    rf"^def \$free_{kind}\({kind}\) = \{{(\w+) {kind}\}}$", vals
                )
                refs.append(spaces[target])
        lines.append(f"  | .{case} => [{','.join(refs)}]")
    return lines
