"""Offline checks of source selection and rejection of broken dependency traces."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("liu_build", HERE / "build.py")
build = importlib.util.module_from_spec(spec)
spec.loader.exec_module(build)
audit = build.shared.load("liu_audit", HERE / "audit.py")


class SourceTests(unittest.TestCase):
    def test_coverage(self):
        roots = build.lf(HERE / "targets.txt").decode().splitlines()
        outside = build.lf(build.TARGETS / "outside.tsv").decode().splitlines()
        self.assertEqual(len(roots), 14)
        self.assertCountEqual(roots, [x.split("\t", 1)[0] for x in outside if x.startswith("Liu")])
        raw = list(build.inventory())
        result = json.loads(build.lf(HERE / "result.json"))
        self.assertEqual(build.digest(("\n".join(raw) + "\n").encode()), result["inventory"])
        rows = dict((x[0], x[1:]) for x in (line.split("\t") for line in raw))
        self.assertEqual(len(rows), len(raw))
        self.assertEqual(len(rows), result["modules"])
        recipes = json.loads(build.lf(HERE / "support.json"))
        self.assertEqual(set(recipes), {name for name, row in rows.items() if row[1] == "extract"})
        self.assertEqual(len(recipes), result["selections"])
        for name in roots:
            src = HERE.parent / f"{name}.lean"
            digest = build.digest(build.lf(src))
            self.assertEqual(rows[name], [f"verification/liu-cylinder/{src.name}", "-", digest, digest])

    def test_selection(self):
        src = b"a\nb\nc\nd\n"
        out = build.extract(src, [["A.B"], [1, 1], "open Foo Bar\n", [3, None], "end Foo\n"])
        self.assertEqual(out, b"import A.B\na\nopen Foo Bar\nc\nd\nend Foo\n")

    def test_bad_recipe(self):
        for recipe in (
            [[], [0, 1]], [[], [1, 3]], [[], [2, 1]], [[], [1, 1], [1, 2]],
            [[], [True, 1]], [[], "axiom bad : False\n"], [[], "open X\n#check X\n"],
            [["X\nimport Y"]], [["A", "A"]], [[], "end X"], [[], "open X; #check X\n"],
        ):
            with self.subTest(recipe=recipe), self.assertRaises(ValueError):
                build.extract(b"a\nb\n", recipe)

    def test_matrix(self):
        source = build.lf(HERE.parent / "LiuAudit.lean")
        matrix = audit.matrix_source(source)
        old, new = source.splitlines(), matrix.splitlines()
        self.assertEqual(len(old), len(new))
        self.assertEqual(sum(a != b for a, b in zip(old, new)), 3)
        self.assertIn(b"FieldTarget.LiuWindows.criterion", matrix)
        with self.assertRaises(ValueError):
            audit.matrix_source(source + b"\nimport LiuCylinder\n")


class JointTests(unittest.TestCase):
    def test_combination(self):
        joint = build.shared.load("liu_joint", HERE / "coexist.py")
        roots, inputs, expected = joint.plan()
        self.assertEqual((len(roots), len(inputs), expected["shared"]), (140, 2726, 1451))

    def test_links(self):
        joint = build.shared.load("liu_joint", HERE / "coexist.py")
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder).resolve()
            old, new = out / "old", out / "new"
            files = {"A.First": old, "A.Second": new}
            inputs = {}
            for name, origin in files.items():
                source = origin / build.base.module_path(name)
                source.parent.mkdir(parents=True)
                source.write_bytes(name.encode())
                source.with_suffix(".olean").write_bytes(b"fixture")
                inputs[name] = build.digest(name.encode())
            source.with_suffix(".olean.private").write_bytes(b"additional fixture")
            paths, linked = joint.link(out / "lib", old, new, inputs, {"A.First"})
            self.assertEqual(len(paths), 2)
            self.assertEqual(len(linked), 3)
            for dst, (src, h) in linked.items():
                self.assertTrue(dst.samefile(src))
                self.assertEqual(joint.file_hash(dst), h)
            with self.assertRaises(FileExistsError):
                joint.link(out / "lib", old, new, inputs, {"A.First"})
            source.write_bytes(b"changed fixture")
            with self.assertRaisesRegex(ValueError, "Wrong source"):
                joint.link(out / "mismatch", old, new, inputs, {"A.First"})


class TraceTests(unittest.TestCase):
    def reject(self, rows, message, imports=None):
        history = {"conditional": {"root": "root"}}
        content = [sorted(audit.legacy.ALLOWED), imports or ["M"], *rows]
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "trace.ndjson"
            path.write_text("".join(json.dumps(line) + "\n" for line in content), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, message):
                audit.inspect_graph(path, "conditional", history)

    def test_incomplete_or_unreachable(self):
        self.reject([["root", "M", "theorem", [1], [1]]], "Incomplete")
        self.reject([["root", "M", "theorem", [], []], ["extra", "M", "", [], []]], "Invalid row")
        self.reject([["root", "M", "theorem", [2], []]], "Invalid dependency")
        self.reject([["root", "M", "theorem", [1], [2]]], "Invalid proof edges")

    def test_bad_origin(self):
        self.reject([["wrong", "M", "theorem", [], []]], "Wrong entry")
        self.reject([["root", "N", "theorem", [], []]], "Invalid row")
        self.reject([["root", "M", "theorem", [1], [1]], ["sorryAx", "M", "axiom", [], []]],
                    "Unexpected axioms")
        self.reject([], "Repeated import", ["M", "M"])
        for prefix in audit.legacy.BANNED:
            self.reject([], "Unexpected comparison import", ["M", prefix + "Hidden"])


if __name__ == "__main__":
    unittest.main()
