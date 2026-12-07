"""Rejection fixtures for the new exact checkpoint and unchanged gate boundary."""

import copy
from contextlib import ExitStack
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import checkpoint
import checkpoint_inputs as inputs
import source_guard


class CompletedCheckpointTests(unittest.TestCase):
    def fixture(self):
        manifest = {
            "auditBranchCommit": inputs.COMMIT, "auditedCommit": inputs.SOURCE_COMMIT,
            "mode": "with-application", "requestedRoots": list(inputs.ROOTS),
            "status": "incomplete", "plannedProjectModules": 838,
            "completedStages": ["OriginalProofRoots"], "memoryMiBPerProcess": 11000,
            "lean": inputs.VERSION, "mathlib": inputs.MATHLIB_COMMIT,
            "GRH": inputs.GRH_COMMIT, "theoremBodiesDropped": False,
        }
        records = {"Fixture" + str(i): {} for i in range(838)}
        return manifest, records

    def check(self, manifest, records, receipt_change=None):
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            path = Path(directory) / "fixture.zip"
            mb, rb = checkpoint.json_bytes(manifest), checkpoint.json_bytes(records)
            mh, rh = checkpoint.sha256(mb).hexdigest(), checkpoint.sha256(rb).hexdigest()
            receipt = {"schema_version": 1, "kind": "compiled-dependencies-only",
                       "acceptedTheoremClaim": False, "completedModules": 838,
                       "manifestSha256": mh, "recordsSha256": rh}
            receipt.update(receipt_change or {})
            with zipfile.ZipFile(path, "w") as archive:
                archive.writestr("manifest.json", mb)
                archive.writestr("build-records.json", rb)
                archive.writestr("checkpoint.json", checkpoint.json_bytes(receipt))
            for name, value in (("CHECKPOINT_BYTES", path.stat().st_size),
                                ("CHECKPOINT_SHA256", checkpoint.digest(path)),
                                ("MANIFEST_SHA256", mh), ("RECORDS_SHA256", rh)):
                stack.enter_context(patch.object(inputs, name, value))
            return inputs.verify_archive_metadata(path)

    def test_exact838_metadata_is_compilation_input_only(self):
        manifest, records = self.fixture()
        self.assertEqual(self.check(manifest, records), (manifest, records))
        self.assertFalse(inputs.expected_receipt()["accepted"])
        self.assertEqual(inputs.expected_receipt()["recordedCompletedModules"], 838)
        self.assertNotEqual(inputs.ARTIFACT_SHA256, inputs.CHECKPOINT_SHA256)

    def test_incomplete_or_wrong_scope_is_rejected(self):
        manifest, records = self.fixture()
        for key, value in (("completedStages", []), ("mode", "core"),
                           ("requestedRoots", list(inputs.ROOTS[:2])),
                           ("memoryMiBPerProcess", 13000), ("theoremBodiesDropped", True),
                           ("auditBranchCommit", "0" * 40), ("status", "accepted")):
            with self.subTest(key=key), self.assertRaises(checkpoint.CheckpointError):
                self.check({**manifest, key: value}, records)
        with self.assertRaises(checkpoint.CheckpointError):
            self.check(manifest, dict(list(records.items())[:-1]))

    def test_checkpoint_cannot_promote_prior_application_acceptance(self):
        for change in ({"acceptedTheoremClaim": True}, {"completedModules": 837},
                       {"kind": "proof-receipt"}, {"recordsSha256": "0" * 64}):
            with self.subTest(change=change), self.assertRaises(checkpoint.CheckpointError):
                self.check(*self.fixture(), change)

    def test_original_policy_and_restorer_are_unchanged(self):
        result = source_guard.verify(HERE.parents[1])
        self.assertTrue(result["targetAndEdgePolicyUnchanged"])
        self.assertTrue(result["reachabilityAndAcceptancePolicyUnchanged"])
        self.assertTrue(result["originalCheckpointVerifierUnchanged"])


if __name__ == "__main__":
    unittest.main()
