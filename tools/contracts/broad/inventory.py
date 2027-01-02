"""Reprove the development corpus and emit one coverage row per frozen item."""

import argparse
import collections
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import freeze
import prove
from prove import HERE, c

DEV = HERE / "examples"
CASES = json.loads((DEV / "cases.json").read_bytes())
# Source and AIR links are observations, never a source proof. A row for a
# visited opcode is conditional on the documented instruction and path model.
OBSERVATIONS = {
    "loop": "Expr::ArrayLit Expr::Index Stmt::ForRange AirStmt::StoreDynamic AirStmt::LoadDynamic",
    "reverse": "Stmt::While AirStmt::IntrinsicLoad8 AirStmt::IntrinsicStore8 AirStmt::IntrinsicAlloc AirStmt::FuelDecrement",
    "closure": "Expr::Closure AirStmt::CallIndirect",
    "buffer": "Expr::Call Stmt::Return AirStmt::Call AirTerminator::Return",
    "records": "Expr::RecordConstruct Expr::FieldAccess Stmt::If AirStmt::LoadField AirStmt::StoreField",
    "propagate": "Expr::Tuple Expr::ResultCtor Expr::Try Stmt::Match",
    "enum": "Expr::EnumConstruct",
    "region": "Expr::Region AirStmt::RegionBegin AirStmt::RegionEnd",
    "handler": "Expr::Perform Expr::Resume",
}


def case(name):
    spec, entry = CASES[name]
    pkg = name in ("limited", "specialized")
    file = HERE / "packages" / (name + ".json") if pkg else DEV / (name + ".source")
    return argparse.Namespace(
        program=file,
        entry=entry,
        contract=DEV / (spec + ".contract.json"),
        hints=DEV / (name + ".hints.json"),
        review=DEV / (name + ".review.json"),
        package=pkg,
        inspect=False,
        wasm=None,
        propose=False,
        evidence=None,
        emit=False,
        statement=False,
    )


def survey():
    rows = list(freeze.inventory())
    c.need(len(rows) == 1235, "unexpected inventory")
    index = collections.defaultdict(set)
    by_spec = collections.defaultdict(set)
    for name in CASES:
        args = case(name)
        verdict = json.loads(prove.process(args))
        c.need(
            verdict["authority"] is False
            and verdict["scope"] == "conditional-guest-paths",
            "claim scope",
        )
        by_spec[verdict["review"]["contract"]].add(verdict["review"]["guest"])
        for op in verdict["summary"]["opcodes"]:
            index["opcode", op].add(name)
            emitter = "".join(
                part.capitalize() for part in op.replace(".", "_").split("_")
            )
            index["emitter", emitter].add(name)
        for key in OBSERVATIONS.get(name, "").split():
            index["enum", key].add(name)
    c.need(
        len(by_spec) == 5 and sum(len(v) >= 2 for v in by_spec.values()) == 4,
        "reference diversity",
    )
    for key in ("alloc", "fuel_decrement"):
        index["abi-import", key].add("reverse")
        index["import", "sigil." + key].add("reverse")
    c.need(
        set(k for t, k in index if t == "enum")
        <= {k for _, t, k, *_ in rows if t == "enum"},
        "unknown feature",
    )
    for layer, kind, key, owner, witness, _ in rows:
        cases = sorted(index[kind, key])
        level = (
            ("conditional" if kind == "opcode" else "tested-only")
            if cases
            else "unsupported"
        )
        yield (layer, kind, key, owner, witness, level, ",".join(cases) or "-")


if __name__ == "__main__":
    items = list(survey())
    print("layer\tkind\tkey\towner\toriginal witness\tstage E\tdevelopment inputs")
    for row in items:
        print("\t".join(row))
    print(dict(collections.Counter(r[5] for r in items)), file=sys.stderr)
