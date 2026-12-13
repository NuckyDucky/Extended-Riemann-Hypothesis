"""Regression tests for the global verification registry and fail-closed runner."""
from __future__ import annotations

from hashlib import sha256
import importlib.util
from pathlib import Path
import tempfile
import unittest

DRIVER = Path(__file__).resolve().parents[1] / "run_suite.py"
spec = importlib.util.spec_from_file_location("global_python_suite", DRIVER)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class VerificationSuiteTest(unittest.TestCase):
    def test_unit_paths_and_original_drivers_are_distinct(self):
        self.assertEqual(runner.role("verification/hu-native/tests/test_hygiene_checkpoint.py"),
                         "unit-test")
        self.assertEqual(runner.role("verification/hu-native/native_gate.py"),
                         "verification-driver")
        self.assertEqual(runner.role(
            "verification/bridge-status-20261206/evidence/hu-compatibility-verified/"
            "verify-retained-evidence.py"), "retained-evidence")

    def test_parser_never_accepts_zero_skipped_or_failed_suites(self):
        self.assertEqual(runner.evaluate_unittest_result(
            0, "Ran 24 tests in 0.002s\n\nOK\n"), (24, 0, True))
        self.assertEqual(runner.evaluate_unittest_result(
            0, "Ran 0 tests in 0.002s\n\nOK\n"), (0, 0, False))
        self.assertEqual(runner.evaluate_unittest_result(
            0, "Ran 4 tests in 0.002s\n\nOK (skipped=4)\n"), (4, 4, False))
        self.assertEqual(runner.evaluate_unittest_result(
            1, "Ran 7 tests in 0.002s\n\nFAILED (errors=1)\n"), (7, 0, False))
        self.assertEqual(runner.evaluate_unittest_result(
            0, "Ran 3 tests in 0.001s\n\nOK\n", timed_out=True), (3, 0, False))

    def test_syntax_failure_is_recorded_without_exec(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            relative = "verification/hu-native/fake.py"
            file = root / relative
            file.parent.mkdir(parents=True)
            file.write_text("def broken(:\n", encoding="utf-8")
            row = runner.classify_and_compile(root, relative)
            self.assertEqual(row["role"], "verification-driver")
            self.assertFalse(row["syntaxChecked"])
            self.assertIn("SyntaxError", row["syntaxError"])

    def test_registry_missing_historical_script_is_fatal(self):
        record = {"schema": "erh-python-verification-inventory-v1",
                  "initialTrackedCount": 2,
                  "initialUnitSuiteCount": 1,
                  "initialExecutableAndControlCount": 1,
                  "initialRetainedEvidenceCount": 0,
                  "files": [
                      {"path": "verification/X/tests/test_a.py", "gitBlob": "a" * 40},
                      {"path": "verification/X/native_gate.py", "gitBlob": "b" * 40},
                  ]}
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaisesRegex(ValueError, "were removed"):
                runner.validate_registry(
                    Path(td), ["verification/X/tests/test_a.py"], record)

    def test_registry_accepts_new_files_and_retains_all_previous(self):
        record = {"schema": "erh-python-verification-inventory-v1",
                  "initialTrackedCount": 2,
                  "initialUnitSuiteCount": 1,
                  "initialExecutableAndControlCount": 1,
                  "initialRetainedEvidenceCount": 0,
                  "files": [
                      {"path": "verification/X/tests/test_a.py", "gitBlob": "a" * 40},
                      {"path": "verification/X/native_gate.py", "gitBlob": "b" * 40},
                  ]}
        paths = [entry["path"] for entry in record["files"]]
        paths.append("verification/X/tests/test_new.py")
        matched = runner.validate_registry(Path("."), paths, record)
        self.assertEqual(matched["newlyDiscovered"], ["verification/X/tests/test_new.py"])

    def test_old_receipt_cannot_certify_lean_theorem(self):
        content = DRIVER.read_text(encoding="utf-8")
        self.assertIn('"leanProofAccepted": False', content)
        self.assertIn('"fullERHAccepted": False', content)
        self.assertIn('"workflowsAndProofRunnersExecuted": False', content)
        self.assertIn('if not receipt["accepted"]:', content)


if __name__ == "__main__":
    unittest.main()
