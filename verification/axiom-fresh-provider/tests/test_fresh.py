"""Receipt/source-identity rejection tests only; these never execute Lean."""

import copy
import importlib.util
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest


CONTROL = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("fresh_axiom_tested", CONTROL / "fresh.py")
fresh = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fresh)

EV = SimpleNamespace(
    CANDIDATE="AxiomDedekindTransportedCandidate",
    STATEMENT="AxiomDedekindStableChallenge.statement",
    STANDARD={"propext", "Classical.choice", "Quot.sound"},
    EXACT_MATCH={"status": "match", "comparisonCompleted": True, "matches": True},
    EXACT_MISMATCH={"status": "mismatch", "comparisonCompleted": True, "matches": False},
)


class SameCampaignEvidence(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name)
        (self.directory / "objects").mkdir()
        # Synthetic bytes exercise artifact integrity, never a Lean proof claim.
        self.object = self.directory / "objects/candidate.olean"
        self.object.write_bytes(b"synthetic object inventory fixture")
        self.current = {"runId": "101", "runAttempt": "1", "workflowSha": "a" * 40,
                        "receiptSha256": "b" * 64}
        self.sources = {"verification/source.lean": "c" * 64}
        self.record = {
            "schema": fresh.CANDIDATE_SCHEMA,
            "accepted": False, "providerIssued": False, "candidateReady": True,
            "freshOriginalSourceReplayPassed": True, "independentCandidateReplayPassed": True,
            "previousCompiledProofObjectsUsed": False,
            "originalSourceReceiptsUsedForInputAuthenticationOnly": True,
            **{key: self.current[key] for key in fresh.CAMPAIGN_KEYS},
            "foundationReceiptSha256": self.current["receiptSha256"], "sourceManifest": self.sources,
            "originalSourceExport": {
                "originalExportSha256": "0b5d603685aa6785090d5cd192cc658f36910579b30da7d9bf787737059603ee",
                "originalExportBytes": 4154021888, "officialRun": 47328804222,
                "officialJob": 145026803859, "checkpointArtifact": 15839238982,
                "verdictArtifact": 15843690701,
            },
            "sourceTransport": {"sourceStreamExitCode": 0},
            "files": fresh.inventory(self.directory),
        }
        self.receipt_path = self.directory / "fresh-candidate-receipt.json"
        self.seal()

    def seal(self):
        fresh.write(self.receipt_path, self.record)
        self.expected = fresh.digest(self.receipt_path)

    def verify(self):
        return fresh.verify_candidate_bundle(self.directory, self.expected, self.current, self.sources)

    def test_same_campaign_artifact_inventory(self):
        self.assertEqual(self.verify(), self.record)

    def test_different_run_attempt_or_commit_rejected(self):
        for key in fresh.CAMPAIGN_KEYS:
            with self.subTest(key=key):
                changed = dict(self.current, **{key: "different"})
                with self.assertRaisesRegex(ValueError, "campaign"):
                    fresh.verify_candidate_bundle(self.directory, self.expected, changed, self.sources)

    def test_different_foundation_or_source_rejected(self):
        for current, sources in ((dict(self.current, receiptSha256="f" * 64), self.sources),
                                 (self.current, {"verification/source.lean": "d" * 64})):
            with self.assertRaisesRegex(ValueError, "foundation"):
                fresh.verify_candidate_bundle(self.directory, self.expected, current, sources)

    def test_output_digest_cannot_be_replaced(self):
        with self.assertRaisesRegex(ValueError, "producing job"):
            fresh.verify_candidate_bundle(self.directory, "0" * 64, self.current, self.sources)

    def test_old_compiled_input_or_missing_fresh_replay_rejected(self):
        for key, value in (("previousCompiledProofObjectsUsed", True),
                           ("freshOriginalSourceReplayPassed", False),
                           ("independentCandidateReplayPassed", False), ("accepted", True)):
            with self.subTest(key=key):
                changed = dict(self.record, **{key: value})
                with self.assertRaises(ValueError):
                    fresh.validate_candidate_receipt(changed, self.current, self.sources)

    def test_original_textual_source_or_failed_checksum_rejected(self):
        changed = copy.deepcopy(self.record)
        changed["originalSourceExport"]["originalExportSha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "textual source"):
            fresh.validate_candidate_receipt(changed, self.current, self.sources)
        changed = copy.deepcopy(self.record)
        changed["sourceTransport"]["sourceStreamExitCode"] = 1
        with self.assertRaisesRegex(ValueError, "checksums"):
            fresh.validate_candidate_receipt(changed, self.current, self.sources)

    def test_modified_or_missing_object_rejected(self):
        self.object.write_bytes(b"different fixture")
        with self.assertRaisesRegex(ValueError, "bytes changed"):
            self.verify()
        self.object.unlink()
        with self.assertRaisesRegex(ValueError, "disappeared"):
            self.verify()

    def test_extra_old_object_rejected(self):
        (self.directory / "objects/old.olean").write_bytes(b"old object")
        with self.assertRaisesRegex(ValueError, "extra files"):
            self.verify()

    def test_symlink_rejected(self):
        (self.directory / "objects/shadow.olean").symlink_to(self.object)
        with self.assertRaisesRegex(ValueError, "Symlink"):
            self.verify()

    def test_unsafe_inventory_path_rejected(self):
        self.record["files"]["../outside.olean"] = "0" * 64
        self.seal()
        with self.assertRaisesRegex(ValueError, "Unsafe"):
            self.verify()

    def test_duplicate_json_keys_rejected(self):
        self.receipt_path.write_text('{"accepted":false,"accepted":true}')
        self.expected = fresh.digest(self.receipt_path)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            self.verify()


class ExactSourceAndInterface(unittest.TestCase):
    def test_incomplete_or_weakened_candidate_checkpoint_rejected(self):
        record = {"schemaVersion": 1, "accepted": False, "candidateModule": EV.CANDIDATE,
                  "sourceIdentityChecksPassed": True, "kernelReplayCompleted": True,
                  "independentReplayCompleted": False, "exactTargetChecked": False,
                  "expectedStatementName": EV.STATEMENT,
                  "selectedDeclarations": 113343, "relocatedDeclarations": 113343,
                  "savedDeclarations": 113343}
        fresh.validate_candidate_checkpoint(record, EV)
        for key, value in (("sourceIdentityChecksPassed", False), ("kernelReplayCompleted", False),
                           ("expectedStatementName", "weaker"), ("savedDeclarations", 113342),
                           ("exactTargetChecked", True), ("accepted", True)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                fresh.validate_candidate_checkpoint(dict(record, **{key: value}), EV)

    def fixture(self, verdict):
        target = "AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero"
        comparison = {"target": target, "expectedStatement": EV.STATEMENT,
                      "standardAxiomsOnly": True, "accepted": False, "providerIssued": False,
                      "kernelExactComparison": verdict}
        axioms = {"target": target, "standardAxiomsOnly": True, "axioms": sorted(EV.STANDARD)}
        execution = {"timedOut": False, "exitCode": 0 if verdict == EV.EXACT_MATCH else 1}
        return target, comparison, axioms, execution

    def test_completed_mismatch_is_preserved_as_diagnostic(self):
        values = self.fixture(EV.EXACT_MISMATCH)
        self.assertEqual(fresh.validate_interface(*values, EV), EV.EXACT_MISMATCH)

    def test_timeout_and_kernel_error_are_not_mismatch(self):
        target, comparison, axioms, execution = self.fixture(EV.EXACT_MISMATCH)
        with self.assertRaises(ValueError):
            fresh.validate_interface(target, comparison, axioms, dict(execution, timedOut=True), EV)
        comparison["kernelExactComparison"] = {"status": "kernel-comparison-error",
                                                "comparisonCompleted": False, "matches": None}
        with self.assertRaises(ValueError):
            fresh.validate_interface(target, comparison, axioms, execution, EV)

    def test_changed_target_and_extra_axiom_rejected(self):
        target, comparison, axioms, execution = self.fixture(EV.EXACT_MATCH)
        with self.assertRaises(ValueError):
            fresh.validate_interface(target, dict(comparison, expectedStatement="weaker"), axioms, execution, EV)
        axioms["axioms"].append("sorryAx")
        with self.assertRaises(ValueError):
            fresh.validate_interface(target, comparison, axioms, execution, EV)


if __name__ == "__main__":
    unittest.main()
