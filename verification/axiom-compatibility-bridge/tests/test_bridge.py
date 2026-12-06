"""Reject weakened wrappers, stale replay evidence, or changed inspected premises."""

import copy
from hashlib import sha256
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bridge


class AuditTests(unittest.TestCase):
    def fixture(self):
        report = {"accepted": False, "providerIssued": False, "compatibilityAuditCompleted": True,
                  "independentReplayPerformed": False, "originalProviderGatesRun": False,
                  "originalCandidateUnchanged": True, "adapterModule": bridge.MODULE,
                  "expectedStatementName": "AxiomDedekindStableChallenge.statement", "targets": bridge.TARGETS}
        theorems = []
        for name in bridge.TARGETS:
            wrapper = name in bridge.ORIGINALS
            theorems.append({"name": name, "owner": bridge.MODULE, "standardAxiomsOnly": True,
                "axioms": sorted(bridge.STANDARD) if wrapper else [], "typeExpr": "exact fixture type",
                "proofExpr": "exact fixture proof", "nativeWrapper": wrapper,
                "proofConstants": [bridge.ORIGINALS[name]] if wrapper else [],
                "exactNativeComparison": dict(bridge.EXACT_MATCH) if wrapper else None})
        theorems[0]["proofConstants"] = ["AxiomMainArchived.hasFDerivAtFilter_iff_isLittleO",
                                          "hasFDerivAtFilter_iff_isLittleO"]
        return report, theorems

    def test_exact_scoped_audit(self):
        bridge.validate_audit(*self.fixture())

    def test_both_wrappers_are_required(self):
        report, theorems = self.fixture()
        with self.assertRaisesRegex(ValueError, "six"):
            bridge.validate_audit(report, theorems[:-1])

    def test_wrong_original_root_is_rejected(self):
        report, theorems = self.fixture()
        theorems[-1]["proofConstants"] = [bridge.ORIGINALS[bridge.TARGETS[-2]]]
        with self.assertRaisesRegex(ValueError, "own source proof"):
            bridge.validate_audit(report, theorems)

    def test_native_mismatch_or_error_blocks_replay_acceptance(self):
        for comparison in ({"status": "mismatch", "comparisonCompleted": True, "matches": False},
                           {"status": "kernel-comparison-error", "comparisonCompleted": False, "matches": None}):
            report, theorems = self.fixture()
            theorems[-1]["exactNativeComparison"] = comparison
            with self.subTest(status=comparison["status"]), self.assertRaises(ValueError):
                bridge.validate_audit(report, theorems)

    def test_helper_new_axiom_is_rejected(self):
        report, theorems = self.fixture()
        theorems[0]["axioms"] = ["sorryAx"]
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            bridge.validate_audit(report, theorems)

    def test_two_inspected_equivalences_are_required(self):
        report, theorems = self.fixture()
        theorems[0]["proofConstants"].pop()
        with self.assertRaisesRegex(ValueError, "Both actually inspected"):
            bridge.validate_audit(report, theorems)

    def test_wrong_module_owner_rejected(self):
        report, theorems = self.fixture()
        theorems[-1]["owner"] = "AxiomDedekindTransportedCandidate"
        with self.assertRaises(ValueError):
            bridge.validate_audit(report, theorems)

    def test_no_provider_or_original_gate_claim(self):
        for key in ("accepted", "providerIssued", "independentReplayPerformed", "originalProviderGatesRun"):
            report, theorems = self.fixture()
            report[key] = True
            with self.subTest(key=key), self.assertRaises(ValueError):
                bridge.validate_audit(report, theorems)


class PrerequisiteTests(unittest.TestCase):
    def test_raw_kind_type_and_value_are_bound(self):
        records = [{"name": "Fixture.P", "kind": "theorem", "typeExpr": "exact type", "valueExpr": "exact proof"}]
        pins = {"Fixture.P": ("theorem", bridge.string_hash("exact type"), bridge.string_hash("exact proof"))}
        with patch.object(bridge, "PREREQUISITES", pins):
            bridge.validate_prerequisites(records)
            for key, wrong in (("kind", "axiom"), ("typeExpr", "weaker type"), ("valueExpr", "replacement")):
                changed = copy.deepcopy(records)
                changed[0][key] = wrong
                with self.subTest(key=key), self.assertRaises(ValueError):
                    bridge.validate_prerequisites(changed)

    def test_missing_inspected_pair_is_rejected(self):
        with self.assertRaises(ValueError):
            bridge.validate_prerequisites([])

    def test_protected_checker_failure_precedes_import(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaisesRegex(ValueError, "Protected frontier"):
            bridge.load_original(Path(directory))


class ReplayTests(unittest.TestCase):
    def test_fresh_exact_module_marker(self):
        bridge.validate_replay({"exitCode": 0, "timedOut": False}, "KERNEL_REPLAY " + bridge.MODULE + "\n")

    def test_timeout_and_stale_marker_are_rejected(self):
        marker = "KERNEL_REPLAY " + bridge.MODULE + "\n"
        for execution, log in (({"exitCode": 124, "timedOut": True}, marker),
                               ({"exitCode": 1, "timedOut": False}, marker),
                               ({"exitCode": 0, "timedOut": False}, marker * 2),
                               ({"exitCode": 0, "timedOut": False}, "KERNEL_REPLAY AxiomDedekindTransportedCandidate\n")):
            with self.subTest(execution=execution, log=log), self.assertRaises(ValueError):
                bridge.validate_replay(execution, log)


if __name__ == "__main__":
    unittest.main()
