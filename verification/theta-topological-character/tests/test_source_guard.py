"""Reject source-boundary and cache-policy changes before expensive Lean work."""

import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest


HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("theta_source_guard", HERE / "source_guard.py")
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)


class SourceBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.repo = Path(self.temp.name)
        self.directory = self.repo / guard.RELATIVE_STAGE
        shutil.copytree(HERE, self.directory)
        self.manifest_path = self.directory / "stage.json"
        self.manifest = json.loads(self.manifest_path.read_text())
        original_repo = HERE.parent.parent
        for key in ("protectedAcceptedSources", "protectedAuditImplementation"):
            for relative in self.manifest[key]:
                target = self.repo / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original_repo / relative, target)

    def tearDown(self):
        self.temp.cleanup()

    def update_manifest(self):
        self.manifest_path.write_text(json.dumps(self.manifest))

    def test_pristine_stage_reports_source_only(self):
        report = guard.validate(self.repo)
        self.assertTrue(report["sourceChecksPassed"])
        self.assertFalse(report["kernelVerificationPerformed"])
        self.assertFalse(report["theoremAcceptanceIssued"])
        self.assertEqual(len(report["targets"]), 24)

    def test_changed_accepted_adapter_rejected(self):
        relative = next(iter(self.manifest["protectedAcceptedSources"]))
        with (self.repo / relative).open("a") as stream:
            stream.write("\n-- altered accepted source\n")
        with self.assertRaisesRegex(ValueError, "accepted input"):
            guard.validate(self.repo)

    def test_changed_inherited_axiom_auditor_rejected(self):
        relative = "verification/dottie-certificate-reinforcement/run_audit.py"
        (self.repo / relative).write_text("# substituted old checker\n")
        with self.assertRaisesRegex(ValueError, "audit implementation"):
            guard.validate(self.repo)

    def test_missing_exact_target_rejected(self):
        self.manifest["targets"].pop()
        self.update_manifest()
        with self.assertRaisesRegex(ValueError, "Every public"):
            guard.validate(self.repo)

    def test_checkpoint_permission_rejected(self):
        self.manifest["rebuildPolicy"]["restoreAcceptedProjectObjects"] = True
        self.update_manifest()
        with self.assertRaisesRegex(ValueError, "full clean"):
            guard.validate(self.repo)

    def test_weakened_axiom_allowlist_rejected(self):
        self.manifest["allowedAxioms"].append("sorryAx")
        self.update_manifest()
        with self.assertRaisesRegex(ValueError, "axiom policy"):
            guard.validate(self.repo)

    def test_new_undeclared_import_rejected(self):
        path = self.repo / self.manifest["newModuleSources"][guard.ROOT]
        path.write_text("import Main\n" + path.read_text())
        with self.assertRaisesRegex(ValueError, "character imports"):
            guard.validate(self.repo)


if __name__ == "__main__":
    unittest.main()
