"""Specialize the pilot's integer builtins from the pinned reference interpreter.

Only literal parameters and a two-element bit-operation enum enter the
generated table. The rest of each selected OCaml definition is fixed,
including order, guards and unsupported branches. Never execute upstream code.
"""

import hashlib
import re

from baseline import require
from instances import pattern
from module_rules import equations
from productions import only
from validation import active, check, read


def definition(text, name):
    recursive, source = only(
        r"(?ms)^let (rec )?" + re.escape(name) + r" (.*?)(?=^let |\Z)", text
    )
    require(bool(recursive) == (name == "strip_suffix"), "builtin recursion " + name)
    return source.rstrip()


# Each pattern selects one literal (or operation) from the indicated body.
# Substituting a marker for that field gives a shape whose hash is pinned
# separately. Changes to the markers' context require explicit review.
FIELDS = {
    # Keep the positive seed fixed. pred 0 would be negative in Z.
    "maskN": [],
    "wrap": [r"natV \(Z\.(logand|logor) i \(maskN n\)\)"],
    "extend": [r"when z = Z.of_int ([0-9]+) -> V128"],
    "ibytes": [r"bits land of_int (0x[0-9a-f]+)", r"shift_right bits ([0-9]+)"],
    "inv_ibytes": [r"b < Z.of_int ([0-9]+)", r"Z.shift_left acc ([0-9]+)"],
    "numerics_list": [],
    "strip_suffix": [],
    "call_numerics": [],
    "mem": [],
}


def parameters(text):
    registry = definition(text, "numerics_list")
    skeleton = []
    params = []
    for name, patterns in FIELDS.items():
        source = definition(text, name)
        if name in {"extend", "wrap", "ibytes", "inv_ibytes"}:
            require(
                registry.count("\n  " + name + ";") == 1
                and text.count('name = "' + name + '";') == 1,
                "builtin binding " + name,
            )
        for expr in patterns:
            (hit,) = re.finditer(expr, source)
            params.append(hit[1])
            source = source[: hit.start(1)] + "@" + source[hit.end(1) :]
        skeleton.append((name, source))
    digest = hashlib.sha256(
        "\n".join(k + " " + s for k, s in skeleton).encode()
    ).hexdigest()
    require(
        digest == "38b54fb44c61e217051b57da7487434f748789f1301d6f1c0cd32199653b9ec5",
        "changed numeric interpreter " + digest,
    )
    return params


def dispatch(src):
    values, types, config, steps = (
        active(src[k]) for k in ("3.1", "1.2", "4.0", "4.3")
    )
    equations(types, "def $sizenn1(nt) = $size(nt)", "def $sizenn2(nt) = $size(nt)")
    equations(
        active(src["1.1"]),
        'syntax byte hint(desc "byte") = 0x00 | ... | 0xFF',
        'syntax uN(N) hint(desc "unsigned integer") hint(show u#%) hint(macro "uNX") = 0 | ... | $nat$(2^N-1)',
        'syntax iN(N) hint(desc "integer") hint(show i#%) hint(macro "iNX") = uN(N)',
        "syntax u8 = uN(`8)",
        "syntax u32 = uN(`32)",
        "syntax u64 = uN(`64)",
        "syntax i32 = iN(`32)",
        "syntax i64 = iN(`64)",
    )
    equations(
        values,
        "def $ibytes_ hint(builtin)",
        "def $inv_ibytes_ hint(builtin)",
        "def $wrap__ hint(builtin)",
        "def $extend__ hint(builtin)",
        "def $wrap__(N, N', iN(N)) : iN(N')",
        "def $extend__(N, N', sx, iN(N)) : iN(N') hint(show $extend_((%,%))^(%)#((%)))",
        "def $inv_ibytes_(N, byte*) : iN(N) hint(show $bytes_($IN(%))^$(-1)#((%)))",
        "def $cvtop__(Inn_1, Inn_2, WRAP, i_1) = $wrap__($sizenn1(Inn_1), $sizenn2(Inn_2), i_1)",
        "def $cvtop__(Inn_1, Inn_2, EXTEND sx, i_1) = $extend__($sizenn1(Inn_1), $sizenn2(Inn_2), sx, i_1)",
        "def $ibytes_(N, iN(N)) : byte* hint(show $bytes_($IN(%),%)) hint(inverse $inv_ibytes_)",
    )
    equations(config, "def $mem(z, x) = $sof(z).MEMS[$fof(z).MODULE.MEMS[x]]")
    check(
        steps, "Step/pure", "z; instr* ~> z; instr'*", "-- Step_pure: instr* ~> instr'*"
    )
    head = "(CONST nt_1 c_1) (CVTOP nt_2 nt_1 cvtop) ~> "
    call = "$cvtop__(nt_1, nt_2, cvtop, c_1)"
    check(steps, "Step_pure/cvtop-val", head + "(CONST nt_2 c)", "-- if c <- " + call)
    check(steps, "Step_pure/cvtop-trap", head + "TRAP", "-- if " + call + " = eps")
    head = "z; (CONST at i) (LOAD Inn (n _ sx) x ao) ~> "
    result, bar, clause = read(steps, "Step_read/load-pack-oob")
    require(result == head + "TRAP" and bar == "----", "packed load bounds")
    div, rel = pattern(
        "-- if $(i + ao.OFFSET + n/@ @ |$mem(z, x).BYTES|)",
        clause,
        "[1-9][0-9]*",
        ">=?",
    )
    value, bar, clause = read(steps, "Step_read/load-pack-val")
    require(
        value == head + "(CONST Inn $extend__(n, $size(Inn), sx, c))" and bar == "----",
        "packed load result",
    )
    width = pattern(
        "-- if $ibytes_(n, c) = $mem(z, x).BYTES[i + ao.OFFSET : n/@]",
        clause,
        "[1-9][0-9]*",
    )
    return int(div), rel, int(width)


def extract(src):
    div, rel, width = dispatch(src)
    op, exception, mask, down, limit, up = parameters(src["numerics"])
    bitop = {"logand": "&&&", "logor": "|||"}[op]
    return [
        "namespace Builtin",
        "def mask (n : Nat) := (1 <<< n) - 1",
        f"def wrap (n i : Nat) := i {bitop} mask n",
        f"def vectorBits : Nat := {int(exception)}",
        "def extendU (n v : Nat) (_ : n \u2260 vectorBits) := v",
        f"def low (bits : Nat) := bits &&& {int(mask, 16)}",
        f"def rest (bits : Nat) := bits >>> {int(down)}",
        f"def byteLimit : Nat := {int(limit)}",
        f"def combine (b acc : Nat) := b + (acc <<< {int(up)})",
        f"def exceeds (i offset bits size : Nat) := decide (i + offset + bits / {div} {rel} size)",
        f"def width (bits : Nat) := bits / {width}",
        "end Builtin",
    ]
