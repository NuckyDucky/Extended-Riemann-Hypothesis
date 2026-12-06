"""Rejection tests for actual declaration inventory and diagnostic-only semantics."""

import copy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import frontier


class FrontierTests(unittest.TestCase):
    roots = ("fixture.main", "fixture.quantitative")

    def fixture(self):
        declarations = []
        for name, owner in ((frontier.ARCHIVED, frontier.CANDIDATE), (frontier.FRONTIER, "Fixture.Native")):
            def record(n, kind, details=None):
                return {"name": n, "present": True, "owner": owner, "kind": kind,
                        "unsafe": False, "partial": False, "levelParameters": ["u"],
                        "typeExpr": "exact fixture type", "valueExpr": None,
                        "typeConstants": ["Fixture.Type"], "valueConstants": [], "kindDetails": details}
            declarations.extend([
                record(name, "inductive", {"constructors": [name + ".mk"]}),
                record(name + ".mk", "constructor", {"inductive": name}),
                record(name + ".rec", "recursor", {"rules": [{"constructor": name + ".mk",
                    "rhsExpr": "exact fixture recursor rhs", "rhsConstants": ["Fixture.Elim"]}]}),
            ])
        comparisons = []
        for category in ("frontier-type", "frontier-constant"):
            comparisons.append({"index": len(comparisons), "category": category,
                "label": frontier.FRONTIER, "levelParameters": ["u"],
                "leftExpr": "actual fixture archived expression", "rightExpr": "actual fixture native expression",
                "origin": {"candidateDeclaration": frontier.ARCHIVED, "nativeDeclaration": frontier.FRONTIER,
                    "candidateKind": "inductive", "nativeKind": "inductive",
                    "universeAlignment": "same positional arguments, with native parameter names"}})
        return {"accepted": False, "providerIssued": False,
                "candidateAxiomReports": [{"name": n, "axioms": sorted(frontier.STANDARD)} for n in self.roots],
                "frontierInspection": {"frontierName": frontier.FRONTIER, "candidateKind": "inductive",
                    "nativeKind": "inductive", "maxRecordedDeclarations": 32,
                    "completeTransitiveGraphClaimed": False,
                    "actualDeclarationNames": [x["name"] for x in declarations], "declarations": declarations,
                    "omittedComparisons": [{"category": "frontier-value", "candidateKind": "inductive",
                        "nativeKind": "inductive",
                        "reason": "body comparison requires two safe total definition/opaque values"}]},
                "comparisons": comparisons}

    def test_actual_inductive_inventory_is_recorded_without_invented_body(self):
        value = self.fixture()
        self.assertEqual(len(frontier.validate_plan(value, self.roots)), 2)

    def test_missing_constructor_is_rejected(self):
        value = self.fixture()
        value["frontierInspection"]["declarations"][1]["present"] = False
        with self.assertRaises(ValueError):
            frontier.validate_plan(value, self.roots)

    def test_recursor_rule_omission_is_rejected(self):
        value = self.fixture()
        value["frontierInspection"]["declarations"][2]["kindDetails"]["rules"] = []
        with self.assertRaisesRegex(ValueError, "recursor"):
            frontier.validate_plan(value, self.roots)

    def test_actual_kind_required_not_omission_reason(self):
        value = self.fixture()
        del value["frontierInspection"]["declarations"][0]["kind"]
        with self.assertRaisesRegex(ValueError, "kind"):
            frontier.validate_plan(value, self.roots)

    def test_absent_optional_declaration_has_no_invented_type(self):
        value = self.fixture()
        report = value["frontierInspection"]
        report["actualDeclarationNames"].append("Fixture.Absent")
        report["declarations"].append({"name": "Fixture.Absent", "present": False})
        frontier.validate_plan(value, self.roots)
        report["declarations"][-1]["typeExpr"] = "guessed"
        with self.assertRaisesRegex(ValueError, "guessed"):
            frontier.validate_plan(value, self.roots)

    def test_old_comparisons_cannot_be_repeated(self):
        value = self.fixture()
        value["comparisons"][0]["category"] = "definition-value"
        with self.assertRaisesRegex(ValueError, "old comparisons"):
            frontier.validate_plan(value, self.roots)

    def test_frontier_owner_and_origin_must_agree(self):
        for key, wrong in (("candidateDeclaration", "AxiomMainArchived.DifferentiableOn"),
                           ("nativeKind", "definition"), ("nativeDeclaration", frontier.ARCHIVED)):
            value = self.fixture()
            value["comparisons"][0]["origin"][key] = wrong
            with self.subTest(key=key), self.assertRaises(ValueError):
                frontier.validate_plan(value, self.roots)

    def test_unbounded_or_unconditional_claim_is_rejected(self):
        for key, wrong in (("maxRecordedDeclarations", 1000), ("completeTransitiveGraphClaimed", True)):
            value = self.fixture()
            value["frontierInspection"][key] = wrong
            with self.subTest(key=key), self.assertRaises(ValueError):
                frontier.validate_plan(value, self.roots)
        for key in ("accepted", "providerIssued"):
            value = self.fixture()
            value[key] = True
            with self.subTest(key=key), self.assertRaises(ValueError):
                frontier.validate_plan(value, self.roots)

    def test_original_axiom_boundary_is_retained(self):
        value = self.fixture()
        value["candidateAxiomReports"][0]["axioms"] = ["sorryAx"]
        with self.assertRaisesRegex(ValueError, "axiom"):
            frontier.validate_plan(value, self.roots)

    def test_no_body_comparison_for_inductive_or_theorem(self):
        value = self.fixture()
        extra = copy.deepcopy(value["comparisons"][0])
        extra.update(index=2, category="frontier-value")
        value["comparisons"].append(extra)
        with self.assertRaises(ValueError):
            frontier.validate_plan(value, self.roots)

    def test_changed_previous_component_checker_rejected_before_import(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaisesRegex(ValueError, "Protected previous"):
            frontier.load_original(Path(directory))

    def test_duplicate_json_key_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            frontier.unique_object([("kind", "inductive"), ("kind", "definition")])


if __name__ == "__main__":
    unittest.main()
