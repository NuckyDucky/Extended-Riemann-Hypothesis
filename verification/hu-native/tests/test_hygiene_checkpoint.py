"""Checkpoint integrity tests using inert bytes, never Lean proof fixtures.

These tests exercise bookkeeping rejection gates only. Their synthetic .olean
files are not compiler output and establish no mathematical acceptance.
"""

import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

CONTROL = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("hu_checkpoint_under_test", CONTROL / "hygiene_checkpoint.py")
CHECKPOINT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKPOINT)


class CandidateIntegrityTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.repo, self.work = self.root / "repo", self.root / "work"
        self.repo.mkdir()
        self.work.mkdir()
        self.record = {
            "schema": "hu-quarantined-candidate-v1", "accepted": False,
            "candidateModule": CHECKPOINT.CANDIDATE,
            "expectedStatementName": CHECKPOINT.STATEMENT,
            "kernelReplayCompleted": True, "sourceIdentityChecksPassed": True,
            "postReplayHelperAndAnchorChecksPassed": True, "exactTargetChecked": False,
            "axiomCheckCompleted": False, "independentReplayCompleted": False,
            "savedDeclarations": 1,
        }
        self.put("quarantine/candidate-checkpoint.json", json.dumps(self.record))
        self.put("quarantine/original-statement.json", json.dumps({"accepted": False,
                 "expectedStatementName": CHECKPOINT.STATEMENT, "fixture": True}))
        self.put("quarantine/HuTransportedCandidate.olean", "INERT TEST BYTES; NOT A LEAN OBJECT")
        self.put("objects/HeckeStableChallenge.olean", "INERT TEST BYTES; NOT A LEAN OBJECT")
        self.put("input/authenticated.json", json.dumps({"originalExportSha256": CHECKPOINT.EXPORT_SHA,
                 "stableKernelReceipt": {"accepted": True}, "fixture": True}))
        self.put("lean-version.txt", CHECKPOINT.VERSION + "\n")
        for name in ["interface.log", "transport.log", "phase.txt"]:
            self.put(name, "INERT TEST LOG; NO LEAN ACCEPTANCE\n")
        for name in CHECKPOINT.CONFIGS:
            (self.repo / name).write_text(f"fixture {name}\n")
        with patch.object(CHECKPOINT, "capture", side_effect=lambda args, repo:
                          CHECKPOINT.MATHLIB_COMMIT if "rev-parse" in args and "HEAD" in args
                          and "-C" in args else "0" * 40):
            CHECKPOINT.seal(self.repo, self.work)
        self.manifest_path = self.work / "quarantine/hygiene-manifest.json"
        self.manifest = CHECKPOINT.read(self.manifest_path)

    def tearDown(self):
        self.temporary.cleanup()

    def put(self, name, content):
        path = self.work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
        return path

    def set_manifest(self, manifest):
        self.manifest_path.write_text(json.dumps(manifest))

    def test_hash_consistent_fixture_is_still_explicitly_unaccepted(self):
        value = CHECKPOINT.verify(self.repo, self.work)
        self.assertIs(value["accepted"], False)
        self.assertIs(value["automaticPromotionToAcceptedProvider"], False)

    def test_checkpoint_rejects_missing_prior_gate(self):
        for name in ["kernelReplayCompleted", "sourceIdentityChecksPassed",
                     "postReplayHelperAndAnchorChecksPassed"]:
            with self.subTest(name=name):
                value = dict(self.record, **{name: False})
                with self.assertRaises(ValueError):
                    CHECKPOINT.validate_checkpoint(value)

    def test_checkpoint_rejects_false_acceptance(self):
        with self.assertRaises(ValueError):
            CHECKPOINT.validate_checkpoint(dict(self.record, accepted=True))

    def test_checkpoint_rejects_different_public_statement(self):
        with self.assertRaises(ValueError):
            CHECKPOINT.validate_checkpoint(dict(self.record, expectedStatementName="DifferentStatement"))

    def test_candidate_byte_change_is_rejected(self):
        self.put("quarantine/HuTransportedCandidate.olean", "CHANGED INERT BYTES")
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)

    def test_required_hash_cannot_be_omitted(self):
        del self.manifest["files"]["quarantine/HuTransportedCandidate.olean"]
        self.set_manifest(self.manifest)
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)

    def test_wrong_compiler_pin_is_rejected(self):
        self.manifest["lean"] = "another compiler"
        self.set_manifest(self.manifest)
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)

    def test_config_change_is_rejected(self):
        (self.repo / "lake-manifest.json").write_text("changed fixture config")
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)

    def test_extra_quarantined_object_is_rejected(self):
        self.put("quarantine/Unrelated.olean", "INERT EXTRA OBJECT")
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)

    def test_path_traversal_is_rejected(self):
        value = self.work.parent / "outside"
        value.write_text("outside fixture")
        self.manifest["files"]["../outside"] = CHECKPOINT.digest(value)
        self.set_manifest(self.manifest)
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)

    def test_symlink_replacement_is_rejected(self):
        candidate = self.work / "quarantine/HuTransportedCandidate.olean"
        outside = self.work.parent / "candidate-copy"
        outside.write_bytes(candidate.read_bytes())
        candidate.unlink()
        candidate.symlink_to(outside)
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)

    def test_accepted_manifest_cannot_be_used_as_candidate(self):
        self.manifest["accepted"] = True
        self.set_manifest(self.manifest)
        with self.assertRaises(ValueError):
            CHECKPOINT.verify(self.repo, self.work)


if __name__ == "__main__":
    unittest.main()
