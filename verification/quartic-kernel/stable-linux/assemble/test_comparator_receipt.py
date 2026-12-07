"""Parser/control regression tests; fixture receipts are not mathematical evidence.

Import the production comparator_receipt implementation unchanged. Only its
authenticated export/archive acquisition boundary is stubbed: these small local
fixtures cannot authenticate an archive, invoke Lean, or establish a theorem.
"""

import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


SOURCE = Path(__file__).with_name("assemble_recovered.py")
SPEC = importlib.util.spec_from_file_location("quartic_assembly_under_test", SOURCE)
ASSEMBLY = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ASSEMBLY)

ALIASES = ("OriginalQuarticChallenge", "PortedQuarticSolution")
TARGETS = [f"Fixture.theorem_{index:02d}" for index in range(1, 15)]
# This is the actual multiline Lean report layout, without GitHub timestamps.
# See original quartic-orders job 137312294776, address_collision_iff_ring_clear.
MULTILINE_AXIOMS = "propext,\n Classical.choice,\n Quot.sound"


def axiom_report(name, axioms=MULTILINE_AXIOMS):
    if axioms is None:
        return f"'{name}' does not depend on any axioms\n"
    return f"'{name}' depends on axioms: [{axioms}]\n"


class ComparatorReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="quartic-parser-fixtures-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.compared = self.root / "compared"
        self.compared.mkdir()
        self.final = self.root / "fixture-final-archive"
        self.producer = self.root / "fixture-producer-receipt.json"
        self.plan = {"fixtureOnly": True}
        self.accepted = self.compared / "accepted-comparison.json"
        self.exports = {}
        for name in ASSEMBLY.EXPORT_FILES:
            path = self.compared / name
            path.write_text('{"fixtureOnly": true}\n', encoding="utf-8")
            self.exports[name] = {
                "bytes": path.stat().st_size, "sha256": ASSEMBLY.digest(path)
            }
        self.seal = {"theoremTargets": TARGETS, "exports": self.exports}
        (self.compared / ASSEMBLY.EXPORT_SEAL).write_text(
            json.dumps(self.seal) + "\n", encoding="utf-8"
        )
        self.archive = {"fixtureOnly": True, "archiveAcceptedSha256": "a" * 64}

        # Explicitly bypass expensive/authenticated input acquisition, not the
        # production parser, target/report-count/whitelist checks, or log gates.
        self.checked_exports = self.start_patch(
            "check_exports", autospec=True, return_value=self.seal
        )
        self.checked_archive = self.start_patch(
            "comparison_archive", autospec=True, return_value=self.archive
        )
        self.start_patch(
            "request_github", side_effect=AssertionError("Network access is forbidden in fixtures")
        )
        blocked_process = patch.object(
            ASSEMBLY.subprocess, "run",
            side_effect=AssertionError("No Lean or external processes are permitted in these tests"),
        )
        blocked_process.start()
        self.addCleanup(blocked_process.stop)
        self.write_valid_logs()

    def start_patch(self, name, **kwargs):
        item = patch.object(ASSEMBLY, name, **kwargs)
        result = item.start()
        self.addCleanup(item.stop)
        return result

    def write_log(self, name, content):
        (self.compared / name).write_text(content, encoding="utf-8")

    def write_axioms(self, alias, reports):
        self.write_log(f"{alias}.axioms.log", "".join(reports))

    def write_valid_logs(self):
        for alias in ALIASES:
            self.write_axioms(alias, [axiom_report(name) for name in TARGETS])
        self.write_log(
            ASSEMBLY.COMPARISON_LOG,
            f"QUARTIC_EXPORT_STATEMENTS_AND_AXIOMS_OK {len(TARGETS)}\n",
        )
        self.write_log(ASSEMBLY.KERNEL_LOG, "QUARTIC_SOLUTION_EXPORT_KERNEL_OK\n")

    def run_receipt(self):
        ASSEMBLY.comparator_receipt(self.plan, self.final, self.compared, self.producer)

    def assert_rejected(self, message):
        self.assertFalse(self.accepted.exists())
        with self.assertRaisesRegex(ValueError, message):
            self.run_receipt()
        self.assertFalse(self.accepted.exists(), "A rejected fixture must never issue a receipt")
        self.checked_archive.assert_not_called()

    def test_multiline_standard_axioms_are_accepted_and_bound_to_logs(self):
        self.run_receipt()
        receipt = json.loads(self.accepted.read_text(encoding="utf-8"))
        expected = sorted(ASSEMBLY.STANDARD_AXIOMS)
        for alias in ALIASES:
            self.assertEqual(receipt["theorems"][alias], {name: expected for name in TARGETS})
            name = f"{alias}.axioms.log"
            self.assertEqual(receipt["proofFileSha256"][name], ASSEMBLY.digest(self.compared / name))
        self.assertEqual(
            receipt["dataVerification"]["solutionKernelReplay"]["solutionExportSha256"],
            self.exports[ASSEMBLY.EXPORT_FILES[1]]["sha256"],
        )
        self.checked_exports.assert_called_once_with(
            self.plan, self.final, self.compared, self.producer
        )
        self.checked_archive.assert_called_once_with(self.final, self.producer)

    def test_no_axioms_reports_are_accepted(self):
        for alias in ALIASES:
            self.write_axioms(alias, [axiom_report(name, None) for name in TARGETS])
        self.run_receipt()
        receipt = json.loads(self.accepted.read_text(encoding="utf-8"))
        for alias in ALIASES:
            self.assertEqual(receipt["theorems"][alias], {name: [] for name in TARGETS})

    def test_forbidden_axioms_are_rejected_in_either_export(self):
        for alias in ALIASES:
            for forbidden in ("sorryAx", "Lean.ofReduceBool"):
                with self.subTest(alias=alias, forbidden=forbidden):
                    self.write_valid_logs()
                    reports = [axiom_report(name) for name in TARGETS]
                    reports[0] = axiom_report(TARGETS[0], MULTILINE_AXIOMS + ",\n " + forbidden)
                    self.write_axioms(alias, reports)
                    self.assert_rejected(f"Missing or nonstandard transitive axioms for {alias}")

    def test_empty_axiom_tokens_are_rejected_in_either_export(self):
        malformed_lists = (
            ", " + MULTILINE_AXIOMS,
            MULTILINE_AXIOMS + ",",
            "propext, \n , Classical.choice, Quot.sound",
            ", ,",
        )
        for alias in ALIASES:
            for malformed in malformed_lists:
                with self.subTest(alias=alias, malformed=malformed):
                    self.write_valid_logs()
                    reports = [axiom_report(name) for name in TARGETS]
                    reports[0] = axiom_report(TARGETS[0], malformed)
                    self.write_axioms(alias, reports)
                    self.assert_rejected(f"Missing or nonstandard transitive axioms for {alias}")

    def test_duplicate_declaration_reports_are_rejected(self):
        # The target set still matches: only the independent report-count gate
        # catches this additional otherwise valid report.
        for alias in ALIASES:
            with self.subTest(alias=alias):
                self.write_valid_logs()
                self.write_axioms(alias, [axiom_report(name) for name in [*TARGETS, TARGETS[0]]])
                self.assert_rejected(f"Missing or nonstandard transitive axioms for {alias}")

    def test_missing_declaration_reports_are_rejected(self):
        for alias in ALIASES:
            with self.subTest(alias=alias):
                self.write_valid_logs()
                self.write_axioms(alias, [axiom_report(name) for name in TARGETS[:-1]])
                self.assert_rejected(f"Missing or nonstandard transitive axioms for {alias}")

    def test_wrong_declaration_at_matching_report_count_is_rejected(self):
        for alias in ALIASES:
            with self.subTest(alias=alias):
                self.write_valid_logs()
                names = [*TARGETS[:-1], "Fixture.unrequested_theorem"]
                self.write_axioms(alias, [axiom_report(name) for name in names])
                self.assert_rejected(f"Missing or nonstandard transitive axioms for {alias}")

    def test_absent_whole_export_kernel_marker_is_rejected(self):
        self.write_log(ASSEMBLY.KERNEL_LOG, "Replay started; completion was not recorded.\n")
        self.assert_rejected("exact successful data-check marker is missing: solutionKernelReplay")

    def test_duplicate_whole_export_kernel_marker_is_rejected(self):
        self.write_log(ASSEMBLY.KERNEL_LOG, "QUARTIC_SOLUTION_EXPORT_KERNEL_OK\n" * 2)
        self.assert_rejected("exact successful data-check marker is missing: solutionKernelReplay")

    def test_absent_statement_comparison_marker_is_rejected(self):
        self.write_log(ASSEMBLY.COMPARISON_LOG, "Comparison did not complete.\n")
        self.assert_rejected("exact successful data-check marker is missing: statementAndAxiomComparison")

    def test_wrong_statement_comparison_target_count_is_rejected(self):
        self.write_log(ASSEMBLY.COMPARISON_LOG, "QUARTIC_EXPORT_STATEMENTS_AND_AXIOMS_OK 13\n")
        self.assert_rejected("exact successful data-check marker is missing: statementAndAxiomComparison")

    def test_duplicate_statement_comparison_marker_is_rejected(self):
        marker = f"QUARTIC_EXPORT_STATEMENTS_AND_AXIOMS_OK {len(TARGETS)}\n"
        self.write_log(ASSEMBLY.COMPARISON_LOG, marker * 2)
        self.assert_rejected("exact successful data-check marker is missing: statementAndAxiomComparison")

    def test_input_authentication_rejection_cannot_issue_receipt(self):
        self.checked_exports.side_effect = ValueError("Fixture export authentication failed")
        self.assert_rejected("Fixture export authentication failed")


if __name__ == "__main__":
    unittest.main(verbosity=2)
