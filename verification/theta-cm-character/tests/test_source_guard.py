from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest


DIRECTORY = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("theta_cm_source_guard", DIRECTORY / "source_guard.py")
assert SPEC is not None and SPEC.loader is not None
guard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(guard)


class SourceBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.changes = self.root / "changes"
        self.original = self.root / "original"
        self.controls = self.root / "controls"
        self.stage = self.changes / guard.STAGE
        self.stage.mkdir(parents=True)
        shutil.copytree(DIRECTORY / "source", self.stage / "source")
        self.manifest = json.loads((DIRECTORY / "stage.json").read_text())
        for entry in self.manifest["protectedInputs"]:
            owner = self.original if entry["owner"] == "original" else self.controls
            path = owner / entry["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("Pinned fixture for " + entry["path"] + "\n")
            entry["fingerprint"] = guard.fingerprint(path)
        self.save()

    def save(self):
        (self.stage / "stage.json").write_text(json.dumps(self.manifest))

    def validate(self):
        return guard.validate(self.changes, self.original, self.controls)

    def test_source_check_explicitly_withholds_kernel_acceptance(self):
        result = self.validate()
        self.assertTrue(result["sourceChecksPassed"])
        self.assertFalse(result["kernelVerificationPerformed"])
        self.assertFalse(result["theoremAcceptanceIssued"])
        self.assertEqual(len(result["targets"]), 11)
        self.assertEqual(len(result["protectedSources"]), 6)

    def test_changed_prior_topological_source_is_rejected(self):
        entry = self.manifest["protectedInputs"][-1]
        path = self.controls / entry["path"]
        path.write_text(path.read_text() + "-- changed source\n")
        with self.assertRaisesRegex(ValueError, "pinned arithmetic or adapter source changed"):
            self.validate()

    def test_omitted_arithmetic_input_is_rejected(self):
        self.manifest["protectedInputs"].pop(0)
        self.save()
        with self.assertRaisesRegex(ValueError, "Every original arithmetic"):
            self.validate()

    def test_unlisted_target_is_rejected(self):
        self.manifest["targets"].pop()
        self.save()
        with self.assertRaisesRegex(ValueError, "Every declaration"):
            self.validate()

    def test_global_cm_assumption_is_rejected_even_with_updated_source_hash(self):
        path = self.changes / guard.SOURCE
        path.write_text(path.read_text().replace("namespace FieldTarget\n",
                                                "namespace FieldTarget\nvariable [CMType F23]\n"))
        self.manifest["newSourceFingerprint"] = guard.fingerprint(path)
        self.save()
        with self.assertRaisesRegex(ValueError, "global assumptions"):
            self.validate()

    def test_running_campaign_artifacts_cannot_be_consumed(self):
        self.manifest["rebuildPolicy"]["consumeRunningCampaignArtifacts"] = True
        self.save()
        with self.assertRaisesRegex(ValueError, "separate full clean source rebuild"):
            self.validate()

    def test_source_symlink_and_parent_symlink_are_rejected(self):
        source = self.changes / guard.SOURCE
        saved = self.root / "saved.lean"
        source.rename(saved)
        source.symlink_to(saved)
        with self.assertRaisesRegex(ValueError, "Symlinked"):
            self.validate()
        source.unlink()
        saved.rename(source)
        directory = source.parent
        moved = self.root / "moved-source"
        directory.rename(moved)
        directory.symlink_to(moved, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "Symlinked"):
            self.validate()

    def test_source_only_stage_cannot_claim_acceptance(self):
        self.manifest["status"] = "accepted"
        self.save()
        with self.assertRaisesRegex(ValueError, "cannot claim theorem acceptance"):
            self.validate()


if __name__ == "__main__":
    unittest.main()
