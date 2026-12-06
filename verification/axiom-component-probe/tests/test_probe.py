"""Integrity and result semantics only; no synthetic proof is executed by Lean."""

import copy
from hashlib import sha256
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import probe


class RootTests(unittest.TestCase):
    def fixture(self):
        return {
            "accepted": False, "providerIssued": False, "transportedName": probe.ROOT,
            "quantitativeName": probe.QUANTITATIVE, "expectedStatementName": probe.STATEMENT,
            "rootTypesIdentical": True, "privateImportsRequested": True, "importedModuleCount": 5211,
            "transportedTypeExpr": "fixture actual archived expression",
            "expectedExpandedExpr": "fixture actual native expression",
        }

    def test_exact_root_anchor(self):
        value = self.fixture()
        pins = {key: sha256(value[key].encode()).hexdigest() for key in probe.ROOT_EXPR_HASHES}
        with patch.object(probe, "ROOT_EXPR_HASHES", pins):
            probe.validate_roots(value)

    def test_plausible_reconstructed_root_is_rejected(self):
        value = self.fixture()
        pins = {key: sha256(value[key].encode()).hexdigest() for key in probe.ROOT_EXPR_HASHES}
        value["transportedTypeExpr"] += " reconstructed topology"
        with patch.object(probe, "ROOT_EXPR_HASHES", pins), self.assertRaisesRegex(ValueError, "root expression differs"):
            probe.validate_roots(value)

    def test_changed_scope_or_private_imports_rejected(self):
        for key, wrong in (("accepted", True), ("providerIssued", True),
                           ("transportedName", "Another.Root"), ("expectedStatementName", "Weaker.Statement"),
                           ("privateImportsRequested", False), ("importedModuleCount", 1),
                           ("rootTypesIdentical", False)):
            value = self.fixture()
            value[key] = wrong
            with self.subTest(key=key), self.assertRaises(ValueError):
                probe.validate_roots(value)

    def test_missing_protected_checker_is_rejected_before_import(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaisesRegex(ValueError, "Protected original"):
            probe.load_original(Path(directory))


class PlanTests(unittest.TestCase):
    def fixture(self):
        items = []
        for slot in (5, 9):
            items.append({"index": len(items), "category": "actual-root-topology",
                          "label": f"DifferentiableOn.argument[{slot}]", "levelParameters": [],
                          "leftExpr": "actual extracted left", "rightExpr": "actual extracted right",
                          "origin": {"extractedDirectlyFromRootTypes": True,
                                     "candidateHead": "AxiomMainArchived.DifferentiableOn",
                                     "nativeHead": "DifferentiableOn", "argumentIndex": slot, "argumentCount": 12}})
        names = ["DifferentiableOn", "DifferentiableWithinAt", "HasFDerivWithinAt"]
        for name in names:
            for category in ("definition-type", "definition-value"):
                items.append({"index": len(items), "category": category, "label": name,
                              "levelParameters": ["u_1"], "leftExpr": "archived body", "rightExpr": "native body",
                              "origin": {"candidateDeclaration": "AxiomMainArchived." + name,
                                         "nativeDeclaration": name}})
        return {"accepted": False, "providerIssued": False,
                "candidateAxiomReports": [{"name": n, "axioms": sorted(probe.STANDARD)}
                                          for n in (probe.ROOT, probe.QUANTITATIVE)],
                "definitionInspection": {"definitionNames": names, "maxDefinitionPairs": 7,
                                         "maxDependencyDepth": 2, "completeTransitiveGraphClaimed": False},
                "comparisons": items}

    def test_exact_bounded_plan(self):
        self.assertEqual(len(probe.validate_plan(self.fixture())), 8)

    def test_not_actual_extracted_topology_is_rejected(self):
        value = self.fixture()
        value["comparisons"][0]["origin"]["extractedDirectlyFromRootTypes"] = False
        with self.assertRaisesRegex(ValueError, "reconstructed"):
            probe.validate_plan(value)

    def test_changed_topology_argument_is_rejected(self):
        value = self.fixture()
        value["comparisons"][0]["origin"]["argumentIndex"] = 4
        with self.assertRaises(ValueError):
            probe.validate_plan(value)

    def test_renamed_native_component_is_rejected(self):
        value = self.fixture()
        value["comparisons"][2]["origin"]["nativeDeclaration"] = "AxiomMainArchived.DifferentiableOn"
        with self.assertRaises(ValueError):
            probe.validate_plan(value)

    def test_unbounded_or_claimed_complete_graph_is_rejected(self):
        for key, wrong in (("maxDefinitionPairs", 100), ("maxDependencyDepth", 10),
                           ("completeTransitiveGraphClaimed", True)):
            value = self.fixture()
            value["definitionInspection"][key] = wrong
            with self.subTest(key=key), self.assertRaises(ValueError):
                probe.validate_plan(value)

    def test_changed_axiom_boundary_is_rejected(self):
        value = self.fixture()
        value["candidateAxiomReports"][0]["axioms"] = ["sorryAx"]
        with self.assertRaises(ValueError):
            probe.validate_plan(value)


class OutcomeTests(unittest.TestCase):
    def report(self, mode, result):
        return {"accepted": False, "providerIssued": False, "fullNativeInterfaceProved": False,
                "independentReplayPerformed": False, "index": 2, "mode": mode, "result": result}

    def test_completed_mismatch_is_a_completed_false(self):
        result = {"status": "mismatch", "comparisonCompleted": True, "matches": False}
        self.assertEqual(probe.classify("compare", 2, {"exitCode": 0, "timedOut": False},
                                        self.report("compare", result)), result)

    def test_kernel_error_remains_unknown(self):
        result = {"status": "kernel-comparison-error", "comparisonCompleted": False,
                  "matches": None, "error": "fixture kernel exception"}
        self.assertIsNone(probe.classify("compare", 2, {"exitCode": 0, "timedOut": False},
                                        self.report("compare", result))["matches"])

    def test_kernel_error_cannot_disguise_itself_as_false(self):
        result = {"status": "kernel-comparison-error", "comparisonCompleted": False,
                  "matches": False, "error": "fixture error"}
        with self.assertRaises(ValueError):
            probe.classify("compare", 2, {"exitCode": 0, "timedOut": False}, self.report("compare", result))

    def test_timeout_never_reuses_a_stale_boolean(self):
        stale = self.report("compare", {"status": "match", "comparisonCompleted": True, "matches": True})
        value = probe.classify("compare", 2, {"exitCode": 124, "timedOut": True}, stale)
        self.assertEqual(value["status"], "process-timeout")
        self.assertIsNone(value["matches"])
        self.assertFalse(value["comparisonCompleted"])

    def test_import_process_failure_is_not_a_mismatch(self):
        value = probe.classify("compare", 2, {"exitCode": 1, "timedOut": False}, {})
        self.assertEqual(value["status"], "process-error")
        self.assertIsNone(value["matches"])

    def test_diagnostic_cannot_issue_provider_or_full_interface(self):
        value = self.report("compare", {"status": "match", "comparisonCompleted": True, "matches": True})
        for key in ("accepted", "providerIssued", "fullNativeInterfaceProved", "independentReplayPerformed"):
            changed = dict(value, **{key: True})
            with self.subTest(key=key), self.assertRaises(ValueError):
                probe.classify("compare", 2, {"exitCode": 0, "timedOut": False}, changed)

    def test_checked_witness_retains_axiom_gate(self):
        result = {"status": "kernel-checked-equality", "kernelChecked": True,
                  "standardAxiomsOnly": True, "axioms": ["propext"], "exportedProviderObject": False,
                  "typeExpr": "exact equality type", "proofExpr": "checked reflexivity"}
        self.assertTrue(probe.classify("witness", 2, {"exitCode": 0, "timedOut": False},
                                      self.report("witness", result))["kernelChecked"])
        result["axioms"] = ["sorryAx"]
        with self.assertRaises(ValueError):
            probe.classify("witness", 2, {"exitCode": 0, "timedOut": False}, self.report("witness", result))

    def test_witness_selection_excludes_false_error_and_timeout(self):
        items = []
        for index, status in enumerate(["mismatch", "kernel-comparison-error", "process-timeout", "match"]):
            items.append({"input": {"index": index, "category": "actual-root-topology", "label": "actual"},
                          "outcome": {"status": status, "comparisonCompleted": status in {"match", "mismatch"},
                                      "matches": True if status == "match" else False if status == "mismatch" else None}})
        self.assertEqual([x["input"]["index"] for x in probe.select_witnesses(items)], [3])


if __name__ == "__main__":
    unittest.main()
