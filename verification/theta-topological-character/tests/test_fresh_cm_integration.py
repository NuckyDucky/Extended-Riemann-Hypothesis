"""Exercise seven-stage selection and final receipt gates without running Lean."""

from __future__ import annotations

from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
SPEC = importlib.util.spec_from_file_location("theta_fresh_cm_integration", HERE / "run_fresh.py")
assert SPEC is not None and SPEC.loader is not None
runner = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(runner)
TOPOLOGICAL = json.loads((HERE / "stage.json").read_text())
CM = json.loads((HERE.parent / "theta-cm-character/stage.json").read_text())
CONJUGATION = json.loads((HERE.parent / "theta-conjugation-character/stage.json").read_text())


class SevenStageIntegrationTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name)

    def prepared_audit(self):
        audit = object.__new__(runner.FreshThetaAudit)
        audit.selected, audit.adapter_sources = runner.stage_plan(TOPOLOGICAL, CM, CONJUGATION)
        audit.roots = runner.EXPECTED_ROOTS
        audit.evidence = self.directory
        audit.changes = self.directory / "controls"
        audit.repo = self.directory / "original"
        targets = {stage: list(names) for stage, _, names, _ in audit.selected}
        audit.axioms = {name: [] for names in targets.values() for name in names}
        self.topological_report = {"sourceChecksPassed": True, "source": "original topology"}
        self.cm_report = {"sourceChecksPassed": True, "source": "original CM"}
        self.conjugation_report = {"sourceChecksPassed": True, "source": "original conjugation"}
        for name, data in (("source-boundary-checks.json", self.topological_report),
                           ("cm-source-boundary-checks.json", self.cm_report),
                           ("conjugation-source-boundary-checks.json", self.conjugation_report)):
            runner.serial.save(self.directory / name, data)
        audit.context = {
            "freshFoundation": {"receiptSha256": "a" * 64},
            "sourceBoundaryReportSha256": runner.serial.digest(self.directory / "source-boundary-checks.json"),
            "cmSourceBoundaryReportSha256": runner.serial.digest(self.directory / "cm-source-boundary-checks.json"),
            "conjugationSourceBoundaryReportSha256": runner.serial.digest(self.directory / "conjugation-source-boundary-checks.json"),
        }
        self.receipt = {
            "accepted": True, "selectedStage": "all-seven-fresh",
            "independentReplayRoots": list(audit.roots), "targets": targets,
            "axioms": audit.axioms,
        }
        self.write_receipt()
        return audit

    def write_receipt(self):
        runner.serial.save(self.directory / "accepted.json", self.receipt)

    def final_gate(self, audit, *, topological_report=None, cm_report=None, conjugation_report=None):
        # The inherited run is mocked explicitly: no command, source compiler,
        # or Lean process may execute in these receipt-integration fixtures.
        with patch.object(runner.base.ThetaAudit, "run", return_value=None), \
                patch.object(runner, "validate", return_value=(
                    self.topological_report if topological_report is None else topological_report)), \
                patch.object(runner.cm_guard, "validate", return_value=(
                    self.cm_report if cm_report is None else cm_report)), \
                patch.object(runner.conjugation_guard, "validate", return_value=(
                    self.conjugation_report if conjugation_report is None else conjugation_report)), \
                patch.dict(runner.os.environ, {
                    "GITHUB_RUN_ID": "new-run", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": "b" * 40,
                }):
            audit.run()

    def test_prior_69_targets_are_retained_before_the_18_new_targets(self):
        selected, owners = runner.stage_plan(TOPOLOGICAL, CM, CONJUGATION)
        self.assertEqual(selected[:3], runner.base.STAGES)
        self.assertEqual(selected[3][2], tuple(TOPOLOGICAL["targets"]))
        self.assertEqual(selected[4][2], tuple(CM["targets"]))
        self.assertEqual(sum(len(names) for _, _, names, _ in selected[:5]), 69)
        self.assertEqual(selected[5][2], tuple(CONJUGATION["stages"][0]["targets"]))
        self.assertEqual(selected[6][2], tuple(CONJUGATION["stages"][1]["targets"]))
        self.assertEqual(sum(len(names) for _, _, names, _ in selected), 87)
        self.assertEqual(tuple(module for _, module, _, _ in selected), runner.EXPECTED_ROOTS)
        self.assertEqual(owners, runner.EXPECTED_ADAPTER_SOURCES)

    def test_cross_stage_duplicate_target_is_rejected(self):
        conjugation = deepcopy(CONJUGATION)
        conjugation["stages"][0]["targets"][0] = CM["targets"][0]
        with self.assertRaisesRegex(ValueError, "18 unique conjugation/character targets"):
            runner.stage_plan(TOPOLOGICAL, CM, conjugation)

    def test_substituted_source_owner_is_rejected(self):
        conjugation = deepcopy(CONJUGATION)
        module = conjugation["roots"][0]
        conjugation["newModuleSources"][module] = "verification/unreviewed/source.lean"
        with self.assertRaisesRegex(ValueError, "exact reviewed source owner"):
            runner.stage_plan(TOPOLOGICAL, CM, conjugation)

    def test_missing_original_target_is_rejected(self):
        topological = deepcopy(TOPOLOGICAL)
        topological["targets"].pop()
        with self.assertRaisesRegex(ValueError, "All preceding 69 targets"):
            runner.stage_plan(topological, CM, CONJUGATION)

    def test_reordered_new_stages_are_rejected(self):
        conjugation = deepcopy(CONJUGATION)
        conjugation["stages"].reverse()
        with self.assertRaisesRegex(ValueError, "seven exact theta roots"):
            runner.stage_plan(TOPOLOGICAL, CM, conjugation)

    def test_inherited_compiler_type_and_replay_gates_are_unchanged(self):
        for method in ("compile", "type_audit", "stage", "replay", "accept_stage", "closure", "owner"):
            with self.subTest(method=method):
                self.assertIs(getattr(runner.FreshThetaAudit, method), getattr(runner.base.ThetaAudit, method))

    def test_complete_seven_stage_receipt_retains_exact_scope_and_source_hashes(self):
        audit = self.prepared_audit()
        self.final_gate(audit)
        result = json.loads((self.directory / "accepted-full-clean-theta.json").read_text())
        self.assertEqual(result["targets"], self.receipt["targets"])
        self.assertEqual(result["independentReplayRoots"], list(runner.EXPECTED_ROOTS))
        self.assertEqual(result["freshNamedTargetCount"], 87)
        self.assertEqual(result["freshIndependentRootReplayCount"], 7)
        self.assertEqual(result["cmSourceBoundaryReportSha256"], audit.context["cmSourceBoundaryReportSha256"])
        self.assertEqual(result["conjugationSourceBoundaryReportSha256"], audit.context["conjugationSourceBoundaryReportSha256"])

    def test_missing_seventh_replay_prevents_final_acceptance(self):
        audit = self.prepared_audit()
        self.receipt["independentReplayRoots"].pop()
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "exact-root acceptance gates"):
            self.final_gate(audit)
        self.assertFalse((self.directory / "accepted-full-clean-theta.json").exists())

    def test_old_five_stage_receipt_cannot_accept_the_new_scope(self):
        audit = self.prepared_audit()
        self.receipt["selectedStage"] = "all-five-fresh"
        self.receipt["independentReplayRoots"] = list(audit.roots[:5])
        self.receipt["targets"] = {stage: list(names) for stage, _, names, _ in audit.selected[:5]}
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "exact-root acceptance gates"):
            self.final_gate(audit)
        self.assertFalse((self.directory / "accepted-full-clean-theta.json").exists())

    def test_same_count_axiom_name_substitution_prevents_final_acceptance(self):
        audit = self.prepared_audit()
        del audit.axioms[CONJUGATION["stages"][-1]["targets"][-1]]
        audit.axioms["FieldTarget.unrequestedSubstitute"] = []
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "missing named axiom reports"):
            self.final_gate(audit)
        self.assertFalse((self.directory / "accepted-full-clean-theta.json").exists())

    def test_changed_source_boundary_prevents_final_acceptance(self):
        for name in ("topological_report", "cm_report", "conjugation_report"):
            with self.subTest(boundary=name):
                audit = self.prepared_audit()
                with self.assertRaisesRegex(ValueError, "reviewed theta source boundary changed"):
                    self.final_gate(audit, **{name: {"sourceChecksPassed": True, "source": "altered"}})

    def test_rewritten_initial_report_prevents_final_acceptance(self):
        audit = self.prepared_audit()
        changed = {"sourceChecksPassed": True, "source": "altered conjugation"}
        runner.serial.save(self.directory / "conjugation-source-boundary-checks.json", changed)
        with self.assertRaisesRegex(ValueError, "initial theta source-boundary report changed"):
            self.final_gate(audit, conjugation_report=changed)


if __name__ == "__main__":
    unittest.main()
