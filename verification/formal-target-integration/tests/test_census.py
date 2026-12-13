"""First-pass source controls. These are not mathematical proof checks."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys
import unittest

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(HERE))
import census
import intake

class SourceControls(unittest.TestCase):
    def test_exact_inventory(self):
        source=(HERE/"target_inventory.md").read_bytes()
        pin=json.loads((HERE/"inputs.json").read_text())["inventory"]
        self.assertEqual(hashlib.sha256(source).hexdigest(),pin["sha256"])
        rows=census.read_targets(source.decode())
        self.assertEqual(len(rows),111)
        self.assertEqual(len({r["targetId"] for r in rows}),111)
        self.assertTrue(all(not r["proofAccepted"] for r in rows))
        self.assertEqual(len(intake.target_ids(source.decode())),110)
    def test_nested_comment_not_declaration(self):
        source="namespace A\n/- theorem fake : True := by trivial /- nested -/ -/\nsection\n-- lemma bad : True\n theorem good : True := by trivial\nend\nend A\n"
        imports,decls=census.lexical(source)
        self.assertEqual(imports,[])
        self.assertEqual([(d["line"],d["lexicalQualifiedHint"]) for d in decls],[(5,"A.good")])
    def test_import_and_declaration_hints(self):
        source="public import Mathlib Foo.Bar\nnamespace T\n@[simp] theorem actual : True := by trivial\nend T\n"
        imports,decls=census.lexical(source)
        self.assertEqual([x["module"] for x in imports],["Mathlib","Foo.Bar"])
        self.assertEqual(decls[0]["lexicalQualifiedHint"],"T.actual")
    def test_incomplete_target_list_fails_closed(self):
        with self.assertRaises(ValueError):
            census.read_targets("#### Missing.01\n")
    def test_placeholder_pattern(self):
        self.assertIsNotNone(intake.PLACEHOLDER.search(b"theorem statement : Statement := sorry\n"))
        self.assertIsNone(intake.PLACEHOLDER.search(b"def Statement : Prop := True\n"))
if __name__=="__main__":
    unittest.main()
