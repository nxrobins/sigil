"""Recheck the two pre-LT-01 parser failures and the 32 historical hypotheses.

The historical issuer is an experimental compiler. Never substitute the current
compiler identity for it. These records are offline inputs to Lean, carry no
authority and cannot be used to issue or approve certificates.
"""

import base64
import json
import lzma
import os
from pathlib import Path

import families
import model
import observations
import witnesses
from baseline import digest, require

ISSUER = "sha256:2a70ecf5dd6c5bce60b0a93e7036a9d9c657d9a8586bc3d09e196cb91018d7c0"
# The 32 historical hypotheses bind the original checker in both orders.
FIXTURE_CHECKER = "044f61caceae49d5e83167ab56b4acf2edd8a8f835a60ad22172f9b04559a938"
CHECKER = "1275f214fe3b76b10eac96cb3eda81a5a6314b2add7cad47b0d8fc3d12c61e77"
ORDERS = ("libraryFirst", "toolFirst")
LABELS = (b"tool.sigil", b"<inline>")
LIBRARY = Path("stdlib/sigil/result.sigil")
FIXTURES = model.LEAN / "CompilationIdentity/fixtures"

# Pin the encoded files before decompression as well as the original streams.
RECORDS = {
    "carrier": (
        "270b3b09876bb8b80476fdcd8b617690c18859b46c42b0ac5aadda42ed45e9db",
        1013668,
        "9a431d28a90c1beb4f232bbbad289dc6d682bbacd8f1f92dc7a5c0e263de3784",
    ),
    "identity": (
        "b258e312797fca4cc49486be8f6f02eee19577172e5658d3a0f8f434ee86e049",
        239456,
        "120d9ad47742ac3c2f4003f59c9fbaa7d045e46dc4e24ecbed5c809a0f121a1f",
    ),
}
INPUTS = {
    "Together.lean": "63200aa97862521cf0ef8fa492e3718642f0f6766ce1b6f19b06dd7d8ba26663",
    "Protected.lean": "ca3520ce4abd60ab907d398842baa0dae41468dc5b08c155aed2ef1acbe5a9d0",
}
RESULTS = {
    "Together.lean": "16c3f395bbdfcb6f45fd3453e382ba0e17be6eca2f5f88c655b9eff4a3a631a3",
    "Protected.lean": "026df7c7f0eb5ce4b1abfad6b9e80986b3c6aa0f68c7bd2622ae7ec19a3a397a",
}
# Ordered manifest of the 96 candidate files plus two ordinary v9 files.
FILES = "af0fa856f0238d7095bd87c956763a98296bc20299eb70ee02f170084d673aae"


def record(name):
    pin, size, original = RECORDS[name]
    with (FIXTURES / f"{name}.xz.b64").open("rb") as src:
        encoded = src.read(16385)
    require(len(encoded) <= 16384 and digest(encoded) == pin, f"changed {name} fixture")
    compressed = base64.b64decode(encoded.replace(b"\n", b""), validate=True)
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=16 << 20)
    data = decoder.decompress(compressed, max_length=size + 1)
    require(
        decoder.eof
        and not decoder.unused_data
        and len(data) == size
        and digest(data) == original,
        f"changed historical {name} stream",
    )
    return data


def source(template, mask):
    for i, expr in enumerate(
        (
            b"Err(1)",
            b"Err(2)",
            b"Ok(x - 48)",
            b"Ok(identity::<i64>(high) * 10 + low)",
        )
    ):
        site = b"return " + expr + b";"
        require(template.count(site) == 1, "source site drift")
        if mask & (1 << i):
            template = template.replace(site, b"return Result::" + expr + b";")
    return template


def matrix(template):
    header, rest = record("carrier").split(b"\n", 1)
    require(header == ISSUER.encode(), "historical parser issuer")

    def frame(size):
        nonlocal rest
        require(
            len(rest) >= size + 4 and int.from_bytes(rest[:4], "little") == size,
            "parser frame size",
        )
        value, rest = rest[4 : 4 + size], rest[4 + size :]
        return value

    subjects = []
    for mask in range(16):
        text = source(template, mask)
        keys = int(bool(mask & 3)) + int(bool(mask & 12))
        typed = 169 + 3 * (mask.bit_count() + keys)
        for label in LABELS:
            head, rest = rest.split(b"\n", 1)
            require(frame(len(text)) == text, "changed parser source")
            rows = []
            for count in (6 + 3 * keys, typed, typed, 356, 404, 412):
                line, rest = rest.split(b"\n", 1)
                require(len(line) <= 22 * count + 2, "parser row size")
                row = json.loads(line)
                require(
                    type(row) is list
                    and len(row) == count
                    and all(type(x) is int and 0 <= x < 2**64 for x in row),
                    "invalid parser projection",
                )
                rows.append(row)
            wire, guest = frame(24588), frame(983)
            require(
                head == label + f" {mask} {digest(wire)}".encode(), "parser subject"
            )
            require(rows[1] == rows[2], "parser desugaring drift")
            subjects.append((rows, wire, guest))
    require(
        not rest
        and len({wire for _, wire, _ in subjects}) == 32
        and len({guest for _, _, guest in subjects}) == 2,
        "changed parser matrix",
    )
    return subjects


def fingerprint(data):
    return dict(algorithm="sha2-256", bytes=len(data), hash=digest(data))


def certificate(label, text, v9, wasm, checker):
    names = ["result", "tool"] if label == b"tool.sigil" else ["tool", "result"]
    value = dict(
        schema_version=9,
        compiler_version="0.1.0",
        source_name=label.decode(),
        source_fingerprint=fingerprint(b"\0" + label + b"\0" + text),
        wasm_inner_fingerprint=fingerprint(wasm),
        wasm_outer_fingerprint=None,
        primary_module=None,
        module_names=names,
        capability=dict(
            verified_functions=5,
            checked_blocks=19,
            checked_sites=4,
            z3_rlimit_consumed=None,
            z3_cache_hits=0,
            z3_cache_misses=0,
            solver_verified=True,
        ),
        ownership=dict(verified_functions=5, move_sites=0, linear_values_checked=0),
        formal=dict(
            model_version=9,
            lean_toolchain="leanprover/lean4:v4.32.0-rc1",
            checker_source_fingerprint=checker,
            csir_fingerprint=digest(v9),
            checked_functions=5,
            checked_nodes=768,
            checked_capabilities=27,
            checked_flows=217,
            checked_releases=0,
            checked_ct_operations=47,
        ),
        effects_required=["Alloc"],
    )
    return json.dumps(value, separators=(",", ":")).encode()


def subjects(matrix, records, template, stdlib, host, checker, old):
    records = memoryview(records)

    def frame(expected):
        nonlocal records
        n = len(expected)
        require(
            len(records) >= 4 + n
            and records[:4] == n.to_bytes(4, "little")
            and records[4 : 4 + n] == expected,
            "incorrect identity frame",
        )
        records = records[4 + n :]

    out = []
    aligned = []
    require(len(matrix) == 32 and len(old) == 2, "incomplete subjects")
    for j, (rows, v9, wasm) in enumerate(matrix):
        mask, ix = divmod(j, 2)
        name = LABELS[ix]
        text = source(template, mask)
        lib = [LIBRARY.as_posix().encode(), stdlib]
        for value in [name, text, *lib] if ix else [*lib, name, text]:
            frame(value)
        frame(host)
        require(
            wasm.endswith(
                b"sigil.host-profile\x01\0\0\0" + bytes.fromhex(digest(host))
            ),
            "host requirement",
        )
        cert = certificate(name, text, v9, wasm, checker)
        frame(cert)
        frame(cert)
        # A bare row adds the empty registry suffix to the old T/D grammar.
        if not mask:
            prefix = old[ix][0][:2]
            require(rows[1:3] == [[*r, 40, 0] for r in prefix], "typed bare prefix")
            aligned.append((prefix + rows[3:], v9, wasm))
        image, base, binary = aligned[ix]
        require(
            rows[1] == rows[2] and image[2:] == rows[3:] and binary == wasm,
            "stage or guest drift",
        )
        expected = bytearray(base)
        offsets = [p - 160 * ix for p in (416, 640, 736, 1248)]
        for bit, pos in enumerate(offsets):
            require(base[pos] == 205, "baseline syntax")
            expected[pos] += (mask >> bit) & 1
        require(expected == v9, "unexpected change to v9")
        out.append(
            (name, text, cert, rows[0], rows[1], v9, wasm, [v9[p] for p in offsets])
        )
    require(
        not records and len({row[2] for row in out}) == 32, "certificate bundle drift"
    )
    return aligned, out


def projection_controls(matrix, records, *args):
    """Exercise the binding itself after checking the outer fixture hashes."""

    def reject(rows, frames):
        try:
            subjects(rows, frames, *args)
        except ValueError:
            return
        raise ValueError("accepted an altered parser association")

    # For every field, change its length and then its contents independently.
    at = 0
    for _ in range(32 * 7):
        size = int.from_bytes(records[at : at + 4], "little")
        for pos in (at, at + 4):
            changed = bytearray(records)
            changed[pos] ^= 1
            reject(matrix, changed)
        at += 4 + size
    require(at == len(records), "parser identity frame count")
    reject(matrix, records[:-1])
    reject(matrix, records + b"x")

    # Change T, D and each AIR projection independently. Exchange the raw
    # record and guest separately with the opposite logical source order.
    for j, (rows, wire, guest) in enumerate(matrix):
        altered = matrix.copy()
        for k in range(1, 6):
            changed = rows.copy()
            changed[k] = [rows[k][0] ^ 1, *rows[k][1:]]
            altered[j] = changed, wire, guest
            reject(altered, records)
        _, other_wire, other_guest = matrix[j ^ 1]
        altered[j] = rows, other_wire, guest
        reject(altered, records)
        altered[j] = rows, wire, other_guest
        reject(altered, records)


def check_lower(lower, old, aligned, checked):
    # Use the exact reviewed M3 definitions that the joint witness imports.
    manifest = families.manifest()["inputs"]
    files = {}
    for name in ("New", "Guests", "All", "Observed"):
        key = f"{name}.lean"
        expected = (
            witnesses.INPUTS["Fallible/Observed.lean"]
            if name == "Observed"
            else manifest[f"ResultLowering/fixtures/{key}.in"]
        )
        with (lower / key).open("rb") as src:
            data = src.read(65537)
        require(len(data) <= 65536 and digest(data) == expected, f"changed M3 {key}")
        require((lower / f"{name}.olean").is_file(), f"missing M3 {name} object")
        files[name] = data.decode().splitlines()

    def literal(module, line):
        require(files[module].count(line) == 1, f"M3 parser mismatch in {module}")

    literal("All", f'def recorded := "{ISSUER}"')
    for i, order in enumerate(ORDERS):
        ordinary, _, before = old[i]
        revised, _, after = aligned[i]
        literal("Observed", f"def {order} : Rows := {ordinary}")
        literal("New", f"def {order}New : Rows := {revised}")
        for suffix, guest in (("", before), ("New", after)):
            blocks = witnesses.chunks(list(guest))
            literal(
                "Guests",
                f"def {order}{suffix}Guest := ({blocks} : List Functional.Wasm.Bytes).flatten",
            )
    for j, (_, _, _, owner, typed, _, _, codes) in enumerate(checked):
        mask, ix = divmod(j, 2)
        order = ORDERS[ix]
        key = f"{order}_{mask}"
        literal("All", f"def {key}Typed : List Nat := {typed}")
        literal(
            "All", f"    accepts .{order} {key} recorded {owner} {key}Typed {key}Typed"
        )
        literal(
            "All",
            f"      {codes} {codes} {order}New {order}NewGuest (dependencies .{order} .aligned) = true :=",
        )


def string(b):
    return json.dumps(b.decode(), ensure_ascii=False)


def wire_definition(name, data, ix):
    # Keep the four structural code positions explicit. Pack long runs of
    # constant bytes into little-endian natural literals for Lean.
    chunks = []
    start = 0
    for arg, at in zip("abcd", (416, 640, 736, 1248), strict=True):
        pos = at - 160 * ix
        chunks.extend(
            str(list(data[j : min(pos, j + 32)])) for j in range(start, pos, 32)
        )
        chunks.append(f"[{arg}]")
        start = pos + 1
    end = len(data) - (len(data) - start) % 32
    tail = [int.from_bytes(data[i : i + 32], "little") for i in range(start, end, 32)]
    return (
        f"def {name}Wire (a b c d : UInt8) : Bytes := "
        f"([{','.join(chunks)}] : List Bytes).flatten ++ "
        f"(({tail} : List Nat).flatMap (fun n => (little 32 n).map UInt8.ofNat)) ++ "
        f"{list(data[end:])}"
    )


def witness(compiler, orders, subjects, stdlib, old):
    lines = [
        "import Guests",
        "import CompilationIdentity.Controls",
        "import CompilationIdentity.Audit",
        "open Fallible CompilationIdentity",
        "open Functional.Wasm (Bytes)",
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 5000000",
        f"def libraryText := {string(stdlib)}",
        f'def issuer := "{compiler}"',
    ]
    tests = ["def main : IO Unit := do"]
    files = {}
    for j, (label, text, cert, owner, typed, v9, wasm, codes) in enumerate(subjects):
        mask, ix = divmod(j, 2)
        name = orders[ix]
        key = f"case{j}"
        if not mask:
            lines.append(wire_definition(name, v9, ix))
            files[key + ".old"] = old[ix][1]
        for ext, raw in [("v9", v9), ("json", cert), ("wasm", wasm)]:
            files[key + "." + ext] = raw
        bits = ",".join("true" if mask & (1 << i) else "false" for i in range(4))
        data = f"{name}Wire " + " ".join(map(str, codes))
        graph = [
            '("stdlib/sigil/result.sigil",libraryText)',
            f"({string(label)},{key}Source)",
        ]
        if ix:
            graph.reverse()
        lines.append(f"""def {key}Source := {string(text)}
def {key}Cert := {string(cert)}
def {key}Policy : Policy := ⟨.{name},⟨{bits}⟩,{key}Source,libraryText,
    fixedHost,{data},{key}Cert⟩
def {key}Typed : List Nat := {typed}
def {key}Record : Snapshot := ⟨issuer,[{",".join(graph)}],fixedHost,
    {data},{key}Cert,true,["Alloc"],{owner},
    {key}Typed,{key}Typed,{name}New,{name}NewGuest,none,{12 - 2 * ix}⟩
theorem {key}_function : functionCheck {key}Policy {key}Record = true := by
  unfold functionCheck ResultCarrier.accepts
  rw [Bool.and_eq_true]
  constructor
  · decide +kernel
  · exact Bool.and_eq_true_iff.mpr ⟨{name}NewGuest_literal,{name}_checked.checked⟩
theorem {key}_joined
    (verified : verify .{name} fixedHost ({data}).toByteArray = true) :
    Joined {key}Policy {key}Record {key}Record :=
  join (checked.mpr ⟨⟨⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
    {key}_function⟩,verified⟩)
#print axioms {key}_function
#print axioms {key}_joined""")
        tests.append(f'  exercise "{key}" {key}Policy {key}Record')
        if not mask:
            tests.append(f'  original "{key}" .{name} {key}Record {key}Policy')
    return ("\n".join(lines + tests) + "\n").encode(), files


def cases():
    # Reuse the exact 32 definitions and raw premises in the kernel
    # module created and checked by the previous replay.
    head = """import Together
import ParserSecurity.Audit

open CompilationIdentity ParserSecurity

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
"""
    body = "".join(
        f"""
theorem concrete{i} : Certified case{i}Policy case{i}Record ∧
    case{i}Record.entry = entryIndex case{i}Policy.order :=
  ⟨guest case{i}_function,rfl⟩
theorem linked{i} (verified : verify case{i}Policy.order case{i}Policy.host
    case{i}Policy.wire.toByteArray = true) :
    Joined case{i}Policy case{i}Record case{i}Record ∧ Certified case{i}Policy case{i}Record ∧
      case{i}Record.entry = entryIndex case{i}Policy.order :=
  combined (checked.mpr ⟨⟨⟨rfl,(case{i}_joined verified).policy⟩,case{i}_function⟩,verified⟩)
#print axioms concrete{i}
#print axioms linked{i}
"""
        for i in range(32)
    )
    return (head + body).encode()


def generate(out, compiler, checker):
    require(checker == CHECKER and compiler != ISSUER, "parser checker or issuer drift")
    template = (model.LEAN / "Fallible/pair.sigil").read_bytes()
    stdlib = LIBRARY.read_bytes()
    host = bytes.fromhex(model.HOST.read_text())
    with (out / "pair.capture").open("rb") as src:
        current = observations.decode("pair", src.read((1 << 20) + 1), compiler)
    old = observations.historical_pair(current)
    inputs = (
        matrix(template),
        record("identity"),
        template,
        stdlib,
        host,
        FIXTURE_CHECKER,
        old,
    )
    aligned, checked = subjects(*inputs)
    projection_controls(*inputs)
    check_lower(out / "examples/Fallible", old, aligned, checked)
    joint, files = witness(ISSUER, ORDERS, checked, stdlib, old)
    entries = "".join(f"{digest(raw)}  {name}\n" for name, raw in sorted(files.items()))
    require(
        len(files) == 98 and digest(entries.encode()) == FILES,
        "changed parser case files",
    )
    modules = {"Together.lean": joint, "Protected.lean": cases()}
    require(
        {name: digest(raw) for name, raw in modules.items()} == INPUTS,
        "changed parser proofs",
    )
    return {**modules, **files}


def run(out: Path, objects, compiler: str):
    """Use only this run's rebuilt M3 prerequisites and the supplied Lean object path."""
    import raw_claims

    out = out.resolve()
    files = generate(out, compiler, raw_claims.checker_identity())
    root = out / "parser"
    root.mkdir(mode=0o700)
    families.snapshot(
        root, {"lean-toolchain": (model.LEAN / "lean-toolchain").read_bytes(), **files}
    )
    search = os.pathsep.join([str(root), str(out / "examples/Fallible"), str(objects)])
    logs = {}
    for name, expected in RESULTS.items():
        args = ["-o", Path(name).with_suffix(".olean")]
        if name == "Together.lean":
            args.append("--run")
        log = families.invoke(root, search, [*args, name], timeout=600)
        (root / name).with_suffix(".log").write_bytes(log)
        require(digest(log) == expected, f"changed parser assertions in {name}")
        if name == "Together.lean":
            require(
                log.count(b"Joined case") == 32
                and log.count(b"substitutions 30") == 32
                and log.count(b"ordinary guest despite valid raw verification") == 2,
                "incomplete parser controls",
            )
        require(
            families.closure(root, search, name, log) == 64,
            f"parser proof inventory {name}",
        )
        logs[name] = digest(log)
    require(
        all((root / name).read_bytes() == data for name, data in files.items()),
        "parser input drift",
    )
    return logs
