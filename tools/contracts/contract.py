"""Bounded, data-only companions for the offline Public core. No execution path."""

import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIMIT = 65536
WORD = 2**63
INT_OPS = {"+", "-", "*"}
CMP = {"==", "!=", "<", "<=", ">", ">="}
LOGIC = {"&&", "||"}
KEYS = {"stop", "hit", "next", "finish"}
FIXED = {"p", "n", "i", "a", "b", "key", "result"}


class Refused(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Refused(reason)


def exact(data, names):
    need(type(data) is dict and data.keys() == set(names), "unknown or missing fields")


def read(path):
    # Refuse special files before the first read, including a FIFO with no writer.
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as f:
        info = os.fstat(fd)
        need(stat.S_ISREG(info.st_mode) and info.st_size <= LIMIT, "file type or size")
        data = f.read(LIMIT + 1)
        need(0 < len(data) <= LIMIT, "empty or oversized file")
        return data


def decode(data):
    def fields(pairs):
        item = dict(pairs)
        need(len(item) == len(pairs), "duplicate key")
        return item

    def reject(_):
        raise Refused("non-integral literal")

    need(0 < len(data) <= LIMIT, "invalid length")
    try:
        value = json.loads(
            data.decode("ascii"),
            object_pairs_hook=fields,
            parse_constant=reject,
            parse_float=reject,
        )
    except (ValueError, RecursionError) as exc:
        raise Refused("malformed JSON") from exc
    check_size(value, 0, [1024])
    return value


def check_size(value, depth, budget):
    budget[0] -= 1
    need(depth <= 24 and budget[0] >= 0, "structure limit")
    if type(value) is str:
        need(value.isascii() and len(value) <= 128, "invalid text")
    elif type(value) is int:
        need(-WORD <= value < WORD, "integer limit")
    elif type(value) is list:
        for item in value:
            check_size(item, depth + 1, budget)
    elif type(value) is dict:
        for key, item in value.items():
            check_size(key, depth + 1, budget)
            check_size(item, depth + 1, budget)
    else:
        raise Refused("unsupported value")


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def identifier(name):
    need(
        type(name) is str
        and re.fullmatch(r"[a-z][a-z0-9_]{0,30}", name)
        and name != "result"
        and not name.startswith("contractfn_"),
        "invalid or reserved identifier",
    )


def signature(params):
    need(type(params) is list and 1 <= len(params) <= 4, "parameter count")
    for name in params:
        identifier(name)
    need(len(set(params)) == len(params), "parameter shadowing")


def term(e, scope, funcs, predicate=False, branch=False):
    """Typecheck the tree and bound the fully expanded call graph."""
    if type(e) is int:
        need(not predicate and -WORD < e < WORD, "bad literal")
        return 1
    if type(e) is str:
        need(not predicate and e in scope, "unknown variable")
        return 1
    need(type(e) is list and len(e) >= 2 and type(e[0]) is str, "bad expression")
    op, *args = e
    size = 1
    if op == "call":
        need(
            not predicate and type(args[0]) is str and args[0] in funcs,
            "unresolved, forward or recursive call",
        )
        params, weight = funcs[args[0]]
        need(len(args) == len(params) + 1, "call arity")
        # Count substitution as well as evaluation of unused call arguments.
        size += (weight + 1) * (1 + sum(term(x, scope, funcs) for x in args[1:]))
    elif op == "if":
        need(
            not predicate and branch and len(args) == 3,
            "conditional must produce a result",
        )
        size += term(args[0], scope, funcs, True)
        size += sum(term(x, scope, funcs, branch=True) for x in args[1:])
    elif op == "!":
        need(predicate and len(args) == 1, "negation")
        size += term(args[0], scope, funcs, True)
    else:
        need(
            len(args) == 2 and op in (CMP | LOGIC if predicate else INT_OPS), "operator"
        )
        if op == "*":
            need(any(type(x) is int for x in args), "nonlinear product")
        size += sum(term(x, scope, funcs, op in LOGIC) for x in args)
    need(size <= 512, "expanded expression limit")
    return size


def fold_check(fold, funcs):
    exact(fold, KEYS)
    for key in sorted(KEYS):
        scope = {"i", "a", "key", "n"} | (set() if key == "finish" else {"b"})
        term(fold[key], scope, funcs, predicate=key == "stop", branch=key != "stop")


def concrete(e, env):
    if type(e) is int:
        return e
    if type(e) is str:
        return env[e]
    op = e[0]
    x = concrete(e[1], env)
    if op == "!":
        return not x
    y = concrete(e[2], env)
    return {
        "+": x + y,
        "-": x - y,
        "*": x * y,
        "==": x == y,
        "!=": x != y,
        "<": x < y,
        "<=": x <= y,
        ">": x > y,
        ">=": x >= y,
        "&&": x and y,
        "||": x or y,
    }[op]


def check_header(obj):
    need(
        type(obj) is dict and type(obj.get("version")) is int and obj["version"] == 1,
        "unknown version",
    )
    need(obj.get("kind") in ("scalar", "scan"), "unknown kind")
    identifier(obj.get("entry"))
    if obj["kind"] == "scalar":
        need(obj["entry"] != "tool_main", "tool entry requires the slice ABI")
        signature(obj.get("params"))
    else:
        need(
            obj.get("input") in ("keyed", "plain")
            and obj.get("output") in ("prefix", "value"),
            "slice interface",
        )
        need(obj["entry"] not in FIXED | {"size"}, "scan entry shadows a binding")
        need((obj["entry"] == "tool_main") == (obj["output"] == "prefix"), "result ABI")


def specification(s):
    check_header(s)
    common = {"version", "entry", "kind", "revision"}
    need(type(s.get("revision")) is int and s["revision"] > 0, "missing revision")
    if s["kind"] == "scalar":
        exact(s, common | {"params", "requires", "ensures", "witness"})
        domain = set(s["params"])
        term(s["requires"], domain, {}, True)
        term(s["ensures"], domain | {"result"}, {}, True)
        need('"result"' in json.dumps(s["ensures"]), "unconstrained output")
        witness = s["witness"]
        exact(witness, domain)
        need(
            all(type(x) is int and -WORD <= x < WORD for x in witness.values())
            and concrete(s["requires"], witness),
            "invalid domain witness",
        )
    else:
        exact(s, common | {"input", "output", "fold"})
        fold_check(s["fold"], {})


def implementation(p):
    check_header(p)
    common = {"version", "entry", "kind", "helpers"}
    need(type(p.get("helpers")) is list and len(p["helpers"]) <= 8, "helper limit")
    funcs = {}
    for helper in p["helpers"]:
        exact(helper, {"name", "params", "body", "requires"})
        name, params = helper["name"], helper["params"]
        identifier(name)
        signature(params)
        need(
            name != p["entry"]
            and name not in funcs
            and name not in params
            and name not in FIXED | {"size"}
            and not set(params).intersection(funcs),
            "duplicate declaration",
        )
        req = term(helper["requires"], set(params), {}, True)
        weight = term(helper["body"], set(params), funcs, branch=True)
        funcs[name] = params, req + weight
    need(
        not any(
            x in funcs or x == p["entry"]
            for x in (p["params"] if p["kind"] == "scalar" else [])
        ),
        "shadowed function",
    )
    if p["kind"] == "scalar":
        exact(p, common | {"params", "body"})
        term(p["body"], set(p["params"]), funcs, branch=True)
    else:
        exact(p, common | {"input", "output", "fold", "width", "stride"})
        need(type(p["width"]) is int and p["width"] in (1, 2), "unsupported group")
        need(
            type(p["stride"]) is int and p["stride"] == 1,
            "non-decreasing or skipped cursor",
        )
        fold_check(p["fold"], funcs)


def show(e):
    if type(e) is int:
        return f"({e})" if e < 0 else str(e)
    if type(e) is str:
        return e
    op, *args = e
    if op == "call":
        return f"contractfn_{args[0]}({', '.join(map(show, args[1:]))})"
    if op == "!":
        return f"(!{show(args[0])})"
    return f"({show(args[0])} {op} {show(args[1])})"


def result(expr, prefix="return ", level=1):
    indent = "    " * level
    if type(expr) is list and expr[0] == "if":
        _, cond, yes, no = expr
        return (
            f"{indent}if {show(cond)} {{\n"
            + result(yes, prefix, level + 1)
            + f"{indent}}} else {{\n"
            + result(no, prefix, level + 1)
            + f"{indent}}}\n"
        )
    return f"{indent}{prefix}{show(expr)};\n"


def definition(name, params, body):
    return (
        f"fn {name}({', '.join(x + ': i64' for x in params)}) -> i64 {{\n"
        + body
        + "}\n"
    )


def scan(p):
    keyed = p["input"] == "keyed"
    base = "(p + 1)" if keyed else "p"
    end = "(size - 1)" if keyed else "size"
    key = "load8(p)" if keyed else "0"
    out = f"return {base} * 4294967296 + " if p["output"] == "prefix" else "return "
    # n denotes the data length inside the fold. Give the raw argument its own name.
    fold = p["fold"]
    head = "    if size < 1 { return 0; }\n" if keyed else ""
    head += f"    let n = {end};\n    let key = {key};\n"
    head += "    let mut i = 0;\n    let mut a = 0;\n    while i < n {\n"

    def byte(indent):
        pre = "    " * indent
        return (
            f"{pre}let b = load8({base} + i);\n"
            + f"{pre}if {show(fold['stop'])} {{\n"
            + result(fold["hit"], out, indent + 1)
            + pre
            + "}\n"
            + result(fold["next"], "a = ", indent)
            + pre
            + "i += 1;\n"
        )

    head += byte(2)
    if p["width"] == 2:
        head += "        if i < n {\n" + byte(3) + "        }\n"
    return head + "    }\n" + result(fold["finish"], out)


def render(p):
    implementation(p)
    text = "module tool;\n\n"
    for f in p["helpers"]:
        text += (
            definition("contractfn_" + f["name"], f["params"], result(f["body"])) + "\n"
        )
    if p["kind"] == "scalar":
        text += "pub " + definition(p["entry"], p["params"], result(p["body"]))
    else:
        text += "pub " + definition(p["entry"], ["p", "size"], scan(p))
    data = text.encode("ascii")
    need(len(data) <= LIMIT, "erasure exceeds limit")
    return data


def bind(s, p, src):
    specification(s)
    need(render(p) == src, "source differs from canonical erasure")
    for field in ("kind", "entry", "params", "input", "output"):
        need(s.get(field) == p.get(field), "different entry or signature")
    return {
        "format": 1,
        "entry": s["entry"],
        "spec": sha(canonical(s)),
        "program": sha(canonical(p)),
        "source": sha(src),
    }


def checked(binding, s, p, src):
    expected = bind(s, p, src)
    need(canonical(expected) == canonical(binding), "unreviewed statement or program")
    return expected


def compile_ordinary(src, cli):
    # Stage the very bytes compared at bind time. No submitted path, environment,
    # plugin, contract or proof is passed to the compiler.
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "subject.sigil"
        path.write_bytes(src)
        run = subprocess.run(
            [cli, "check", path, "--host-profile", "ephemeral", "--json"],
            cwd=ROOT,
            timeout=45,
            capture_output=True,
        )
        need(
            run.returncode == 0 and len(run.stdout) <= LIMIT,
            "ordinary security check failed",
        )
        payload = json.loads(run.stdout)
        need(
            payload["status"] == "ok" and payload["command"] == "check",
            "compiler refusal",
        )
        d = payload["data"]
        c = d["certificate"]
        # Schema 9 retains the v7 framing for a single ordinary source file.
        framed = b"\x00" + str(path).encode() + b"\x00" + src
        need(
            c["source_name"] == d["source_name"] == str(path)
            and c["source_fingerprint"]
            == {"algorithm": "sha2-256", "bytes": len(framed), "hash": sha(framed)},
            "ordinary certificate source mismatch",
        )
        need(
            d["solver_verified"] is True
            and c["capability"]["solver_verified"] is True
            and c["schema_version"] == 9
            and c["formal"]["model_version"] == 9
            and c["module_names"] == ["tool"]
            and c["effects_required"] == []
            and c["wasm_outer_fingerprint"] is None
            and d["entry_caps"] in (None, [])
            and c["formal"]["checked_releases"] == 0,
            "unsupported security profile",
        )
        return {
            "inner": c["wasm_inner_fingerprint"]["hash"],
            "csir": c["formal"]["csir_fingerprint"],
            "security_checker": c["formal"]["checker_source_fingerprint"],
        }


def load_files(args):
    s, p, src = decode(read(args.spec)), decode(read(args.program)), read(args.source)
    evidence = checked(decode(read(args.review)), s, p, src)
    evidence.update(compile_ordinary(src, args.cli.resolve()))
    return s, p, evidence


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    for action in ("render", "propose", "bind"):
        sub = commands.add_parser(action)
        sub.add_argument("program", type=Path)
        if action != "render":
            sub.add_argument("spec", type=Path)
            sub.add_argument("source", type=Path)
        if action == "bind":
            sub.add_argument("review", type=Path)
            sub.add_argument("--cli", type=Path, default=ROOT / "target/release/sigil")
    args = cli.parse_args()
    if args.action == "render":
        print(render(decode(read(args.program))).decode(), end="")
    elif args.action == "propose":
        print(
            json.dumps(
                bind(
                    decode(read(args.spec)),
                    decode(read(args.program)),
                    read(args.source),
                ),
                sort_keys=True,
                indent=2,
            )
        )
    else:
        _, _, evidence = load_files(args)
        print(
            json.dumps(
                {"authority": False, "claim": "binding-only", "evidence": evidence},
                sort_keys=True,
            )
        )


if __name__ == "__main__":
    try:
        main()
    except Refused as exc:
        raise SystemExit(str(exc)) from None
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
        raise SystemExit("contract binding refused") from None
