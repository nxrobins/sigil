"""Locked local packages. Exercise the actual resolver, solver, compiler and observer."""

import copy
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import packages as p
from packages import c


def document(name="limited"):
    return p.load(Path(__file__).resolve().with_name("packages") / (name + ".json"))


def review(doc):
    source, binding = p.check(doc)
    observed = p.observe(source)
    p.match(binding, observed)
    return binding, observed


def repin(doc):
    fresh = copy.deepcopy(doc)
    del fresh["lock"]
    helper, tool = fresh["nodes"]
    tool["manifest"]["dependencies"][0]["content_hash"] = p.content(helper)
    return p.lock(fresh)


class Packages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original, cls.seen = review(document())

    def test_ordinary_solver_and_project(self):
        doc = document()
        before = copy.deepcopy(doc)
        actual, seen = review(doc)
        self.assertEqual(before, doc)
        self.assertEqual(repin(doc), doc)
        self.assertEqual(actual, self.original)
        self.assertEqual(actual["document"], c.sha(c.canonical(doc)))
        self.assertEqual(actual["graph"], doc["lock"]["graph_hash"])
        self.assertFalse(actual["authority"])
        self.assertEqual(actual["exports"], ["helper__limit", "tool__tool_main"])
        self.assertEqual(actual["effects"], [])
        self.assertEqual(seen["interfaces"][1]["uses"], [["trial::helper", False]])

    def test_caller_unchanged_dependency_replaced(self):
        changed = document()
        helper, tool = changed["nodes"]
        helper["sources"]["helper"] = helper["sources"]["helper"].replace(
            "return 4;", "return 3;"
        )
        with self.assertRaises(c.Refused):
            p.check(changed)
        pinned = repin(changed)
        self.assertEqual(tool["sources"], pinned["nodes"][1]["sources"])
        with self.assertRaises(c.Refused):
            p.check(dict(pinned, lock=changed["lock"]))
        current, observed = review(pinned)
        self.assertEqual(current["api"], self.original["api"])
        for k in (
            "document",
            "artifact",
            "graph",
            "lock",
            "source",
            "sources",
            "csir",
            "inner",
            "evidence",
        ):
            self.assertNotEqual(current[k], self.original[k], k)
        with self.assertRaises(c.Refused):
            p.match(self.original, observed)
        with self.assertRaises(c.Refused):
            p.match(current, self.seen)

    def test_metadata_only_repin(self):
        changed = document()
        changed["nodes"][0]["manifest"]["description"] += " Revised description."
        current, _ = review(repin(changed))
        for k in ("api", "source", "sources", "csir", "inner"):
            self.assertEqual(current[k], self.original[k], k)
        for k in ("document", "artifact", "graph", "lock", "evidence"):
            self.assertNotEqual(current[k], self.original[k], k)

    def test_transitive_package_membership(self):
        doc = document()
        del doc["lock"]
        helper, tool = doc["nodes"]
        aux = copy.deepcopy(helper)
        aux["manifest"].update(name="aux", modules=["aux"])
        aux["manifest"]["declared"]["taint_contracts"] = [
            "aux::passer(x:Public)->Public"
        ]
        aux["sources"] = {
            "aux": "module aux;\npub fn passer(x:i64) -> i64 { return x; }\n"
        }
        doc["nodes"].insert(0, aux)
        edge = tool["manifest"]["dependencies"][0]
        helper["manifest"]["dependencies"] = [
            dict(edge, package="trial/aux", content_hash=p.content(aux))
        ]
        helper["sources"]["helper"] = (
            helper["sources"]["helper"]
            .replace("module helper;", "module helper;\nuse trial::aux;")
            .replace("return x;", "return aux::passer(x);")
        )
        edge["content_hash"] = p.content(helper)
        binding, _ = review(p.lock(doc))
        self.assertEqual(
            binding["edges"],
            [
                ["trial/aux", ["aux"], []],
                ["trial/helper", ["helper"], ["trial/aux"]],
                ["trial/tool", ["tool"], ["trial/helper"]],
            ],
        )
        # Presence in the closure does not grant the root a direct edge.
        tool["sources"]["tool"] = (
            tool["sources"]["tool"]
            .replace("module tool;", "module tool;\nuse trial::aux;")
            .replace("helper::limit(n)", "helper::limit(aux::passer(n))")
        )
        with self.assertRaises(c.Refused):
            review(p.lock(doc))

    def test_compiler_selected_specializations(self):
        doc = document("specialized")
        first, _ = review(doc)
        self.assertIn("id__i64", first["exports"])
        tool = doc["nodes"][1]["sources"]
        tool["tool"] = tool["tool"].replace(
            "return p * 4294967296 + helper::limit(helper::id(n));",
            "if helper::id(n < 4) { return p * 4294967296 + helper::limit(n); } return p * 4294967296 + 4;",
        )
        second, capture = review(repin(doc))
        self.assertIn("id__bool", second["exports"])
        self.assertNotIn("id__i64", second["exports"])
        self.assertNotEqual(first["api"], second["api"])
        with self.assertRaises(c.Refused):
            p.match(dict(second, exports=first["exports"]), capture)

    def test_imports_and_visibility(self):
        for original, replacement in (
            ("trial::helper", "trial::missing"),
            ("trial::helper", "other::helper"),
            ("trial::helper", "helper"),
            ("use trial::helper;\n", ""),
            ("helper::limit", "helper::missing"),
            ("pub fn tool_main", "fn tool_main"),
        ):
            doc = document()
            tool = doc["nodes"][1]["sources"]
            tool["tool"] = tool["tool"].replace(original, replacement)
            with self.subTest(replacement=replacement), self.assertRaises(c.Refused):
                review(repin(doc))
        doc = document()
        helper = doc["nodes"][0]["sources"]
        helper["helper"] = helper["helper"].replace("pub fn limit", "fn limit")
        with self.assertRaises(c.Refused):
            review(repin(doc))

    def test_fresh_lock_and_closure(self):
        doc = document()
        for altered in (
            dict(doc, lock={}),
            dict(doc, lock=dict(doc["lock"], stdlib_hash=p.tag(b"foreign"))),
            dict(doc, lock=dict(doc["lock"], graph_hash=p.tag(b"changed"))),
            dict(doc, nodes=list(reversed(doc["nodes"]))),
            dict(doc, nodes=doc["nodes"][1:]),
            dict(doc, nodes=doc["nodes"] * 2),
            dict(doc, nodes=[]),
            dict(doc, version=True),
            dict(doc, root="../../elsewhere"),
            dict(doc, certificate={"solver_verified": True}),
        ):
            with self.assertRaises(c.Refused):
                p.check(altered)
        # A supplied lock locator is never opened. It must equal the fresh resolver output.
        doc["lock"]["nodes"][0]["source"]["locator"] = "/outside"
        with self.assertRaises(c.Refused):
            p.check(doc)
        with self.assertRaises(c.Refused):
            p.lock(doc)

    def test_data_only(self):
        for invalid in (
            b'{"x":1,"x":1}',
            b"null",
            b"1.1",
            b"NaN",
            b'"\xff"',
            b'"\\u0000"',
            b"[" * 30 + b"]" * 30,
            b" " * 65537,
        ):
            with self.assertRaises(c.Refused):
                p.decode(invalid)
        with tempfile.TemporaryDirectory() as tmp:
            link, fifo = Path(tmp) / "link", Path(tmp) / "fifo"
            link.symlink_to(Path(__file__).resolve())
            os.mkfifo(fifo)
            for path in (link, fifo):
                with self.assertRaises((c.Refused, OSError)):
                    p.load(path)
        for field, value in (
            ("module", "../../elsewhere"),
            ("identity", "trial/other"),
            ("authority", ["read"]),
            ("feature", ["unsafe-choice"]),
            ("source", "registry"),
            ("secret", "n:i64@Secret"),
        ):
            doc = document()
            tool = doc["nodes"][1]
            m, src = tool["manifest"], tool["sources"]
            if field == "module":
                # Keep tool present so this specifically exercises path rejection.
                src[value] = "module extra;\n"
                m["modules"] = sorted(src)
            elif field == "identity":
                m["name"] = value
            elif field == "authority":
                m["declared"]["grant_categories"] = value
            elif field == "feature":
                m["features"]["default"] = value
            elif field == "source":
                m["dependencies"][0]["source"] = value
            else:
                src["tool"] = src["tool"].replace("n:i64", value)
            with (
                self.subTest(field=field),
                patch.object(p, "command", side_effect=AssertionError("late refusal")),
                self.assertRaises(c.Refused),
            ):
                p.check(doc)

    def test_mutated_captures(self):
        for field, value in (
            ("inner", "00"),
            ("csir", "00"),
            ("outer", "00"),
            ("modules", ["tool"]),
            ("checker", "changed"),
            ("effects", ["Alloc"]),
            ("interfaces", []),
            ("fuel_budget", 1),
        ):
            with self.subTest(field=field), self.assertRaises(c.Refused):
                p.match(self.original, dict(self.seen, **{field: value}))
        for field, value in (
            ("authority", True),
            ("entry", "helper__limit"),
            ("exports", ["tool__tool_main"]),
            ("root", "trial/helper"),
            ("edges", []),
        ):
            with self.subTest(field=field), self.assertRaises(c.Refused):
                p.match(dict(self.original, **{field: value}), self.seen)
        observed = copy.deepcopy(self.seen)
        observed["wasm"]["exports"][-1][-1] -= 1
        with self.assertRaises(c.Refused):
            p.match(self.original, observed)

    def test_fixed_stage_and_solver_tier(self):
        command = p.command
        for mode in ("add", "change", "unsolved", "grants"):

            def changed(folder, op, *args, mode=mode):
                data = command(folder, op, *args)
                if op == "check" and args[0] == "--package":
                    path = folder / "app" / "src" / "tool.sigil"
                    self.assertEqual(path.stat().st_mode & 0o777, 0o400)
                    if mode == "add":
                        path.with_name("extra.sigil").write_text("module extra;\n")
                    if mode == "change":
                        path.chmod(0o600)
                        path.write_bytes(path.read_bytes() + b"\n")
                    if mode == "unsolved":
                        data["certificate"]["solver_verified"] = False
                    if mode == "grants":
                        data["certificate"]["packages"][0]["derived"][
                            "grant_categories"
                        ] = ["read"]
                return data

            with (
                self.subTest(mode=mode),
                patch.object(p, "command", changed),
                self.assertRaises(c.Refused),
            ):
                p.check(document())

    def test_relabelled_evidence(self):
        # Even a consistent new file digest must agree with the original compilation.
        command = p.command

        def changed(folder, op, *args):
            data = command(folder, op, *args)
            if op == "package-evidence":
                out = folder / "evidence"
                name = "compiler-artifact.preimage"
                raw = (out / name).read_bytes() + b"altered"
                (out / name).write_bytes(raw)
                path = out / "evidence-manifest.json"
                manifest = json.loads(path.read_bytes())
                manifest["files"][name] = {"sha256": p.tag(raw), "bytes": len(raw)}
                path.write_bytes(c.canonical(manifest))
            return data

        with (
            patch.object(p, "command", changed),
            self.assertRaisesRegex(c.Refused, "certificate digest"),
        ):
            p.check(document())


if __name__ == "__main__":
    unittest.main()
