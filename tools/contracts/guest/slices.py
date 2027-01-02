"""Review both sides of a bounded cut without changing the frozen Stage C checker."""

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import contract as c


def cut(obj):
    # A prefix of length v witnesses precisely the split point 0 <= v <= n.
    # The guest theorem handles the selected side and its actual packed result.
    c.need(type(obj) is dict, "expected object")
    if obj.get("output") == "suffix":
        c.need(obj.get("kind") == "scan", "slice interface")
        return dict(obj, output="prefix")
    return obj


def render(p):
    q = cut(p)
    if q is p:
        return c.render(p)
    c.implementation(q)
    base = ["+", "p", 1] if p["input"] == "keyed" else "p"

    def packed(v):
        if isinstance(v, list) and v[0] == "if":
            return ["if", v[1], packed(v[2]), packed(v[3])]
        return ["+", ["*", ["+", base, v], 4294967296], ["-", "n", v]]

    fold = dict(p["fold"])
    for k in ("hit", "finish"):
        fold[k] = packed(fold[k])
    prelude = "".join(
        c.definition("contractfn_" + f["name"], f["params"], c.result(f["body"])) + "\n"
        for f in p["helpers"]
    )
    body = c.scan(dict(p, output="value", fold=fold))
    entry = c.definition(p["entry"], ["p", "size"], body)
    source = ("module tool;\n\n" + prelude + "pub " + entry).encode("ascii")
    c.need(len(source) <= c.LIMIT, "erasure exceeds limit")
    return source


def bind(s, p, src):
    spec, program = cut(s), cut(p)
    c.need(s.get("output") == p.get("output"), "different slice side")
    if program is p:
        return c.bind(s, p, src)
    record = c.bind(spec, program, c.render(program))
    c.need(render(p) == src, "source differs from canonical erasure")
    return dict(
        record,
        spec=c.sha(c.canonical(s)),
        program=c.sha(c.canonical(p)),
        source=c.sha(src),
    )


def load_files(args):
    s, p = c.decode(c.read(args.spec)), c.decode(c.read(args.program))
    source = c.read(args.source)
    record = bind(s, p, source)
    c.need(
        c.canonical(record) == c.canonical(c.decode(c.read(args.review))),
        "unreviewed statement or program",
    )
    record.update(c.compile_ordinary(source, args.cli.resolve()))
    return s, p, record


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    commands.add_parser("render").add_argument("program", type=Path)
    propose = commands.add_parser("propose")
    for key in ("program", "spec", "source"):
        propose.add_argument(key, type=Path)
    args = cli.parse_args()
    p = c.decode(c.read(args.program))
    if args.action == "render":
        sys.stdout.buffer.write(render(p))
    else:
        print(
            c.canonical(
                bind(c.decode(c.read(args.spec)), p, c.read(args.source))
            ).decode()
        )


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError, OverflowError) as exc:
        raise SystemExit("refused slice companion") from exc
