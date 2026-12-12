"""Rejection fixtures for the fresh Hu campaign boundary; no Lean execution."""

from copy import deepcopy
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("hu_fresh_tested", HERE / "run_fresh.py")
fresh = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = fresh
spec.loader.exec_module(fresh)

IDENTITY = {"repository": "NuckyDucky/Extended-Riemann-Hypothesis", "runId": 123, "runAttempt": 1,
            "workflowSha": "a" * 40, "sourceCommit": "388230f992d2b49255e26b648716bc497be9a781"}
FOUNDATION = {"receiptSha256": "b" * 64, "packageRevisions": {"mathlib": "c" * 40}}
PHASES = ("driver-smoke", "fetch-original-source", "compile-challenge", "replay-challenge", "unpack-original-source",
          "decode-helper-source", "interface", "decode-full-source", "transport", "seal-candidate",
          "inspect-candidate", "replay-candidate")


def candidate_receipt():
    return {"schema": "hu-fresh-candidate-v1", "accepted": False, "providerIssued": False,
            "candidateStageCompleted": True, "priorHuObjectsImported": False,
            "originalExportUsedAsSource": True, "historicalProviderUsedForAcceptance": False,
            "executionIdentity": deepcopy(IDENTITY), "foundation": deepcopy(FOUNDATION),
            **{name: True for name in fresh.CANDIDATE_GATES},
            "executions": {name: {"executionIdentity": deepcopy(IDENTITY), "timedOut": False,
                                   "exitCode": 1 if name in {"transport", "inspect-candidate"} else 0}
                           for name in PHASES},
            "objects": {name: {name + ".olean": {"sha256": "d" * 64, "bytes": 4}}
                        for name in fresh.FAMILIES[:2]}}


def transport_record():
    report = {"schema": "hu-exact-statement-v1", "status": "mismatch", "comparisonCompleted": True,
              "matches": False, "accepted": False, "transportedTheorem": fresh.ROOT,
              "expectedStatementName": fresh.STATEMENT}
    execution = {"timedOut": False, "exitCode": 1}
    checkpoint = {"schema": "hu-quarantined-candidate-v1", "accepted": False, "kernelReplayCompleted": True,
                  "sourceIdentityChecksPassed": True, "postReplayHelperAndAnchorChecksPassed": True,
                  "candidateModule": fresh.FAMILIES[1], "expectedStatementName": fresh.STATEMENT,
                  "selectedDeclarations": 139353, "savedDeclarations": 139392, "relocatedDeclarations": 139392,
                  "exactTargetChecked": False, "axiomCheckCompleted": False, "independentReplayCompleted": False}
    return report, execution, checkpoint


def provider_receipt():
    names = ("preflight", "compile-adapter", "audit-adapter", "replay-adapter", "compile-entry", "audit-entry", "replay-entry")
    return {"schema": "hu-fresh-provider-v1", "accepted": True, "providerIssued": True,
            "priorHuObjectsImported": False, "historicalProviderUsedForAcceptance": False, "originalExportUsedAsSource": True,
            "freshCandidateIndependentReplayPassed": True, "executionIdentity": deepcopy(IDENTITY),
            "candidateExecutionIdentity": deepcopy(IDENTITY), "foundation": deepcopy(FOUNDATION),
            **{name: True for name in fresh.PROVIDER_GATES},
            "candidateGateRecords": {name: True for name in fresh.CANDIDATE_GATES},
            **{name: False for name in ("originalIssuerPassed", "originalIssuerInvoked", "originalRelocatedRootDefinitionallyEqual", "downstreamConsumerUpdated")},
            "nativeStatement": fresh.STATEMENT, "canonicalEntry": fresh.ENTRY,
            "checkedCompatibilityTheorem": fresh.WRAPPER, "originalArchivedTheorem": fresh.ROOT,
            "objects": {module: {module + ".olean": {"sha256": "d" * 64, "bytes": 3}} for module in fresh.FAMILIES},
            "executions": {name: {"executionIdentity": deepcopy(IDENTITY), "exitCode": 0, "timedOut": False} for name in names}}


class ProviderBoundary(unittest.TestCase):
    def test_complete_provider_is_valid(self):
        fresh.validate_provider_receipt(provider_receipt(), IDENTITY, FOUNDATION)

    def test_every_provider_and_candidate_gate_is_required(self):
        for key in fresh.PROVIDER_GATES:
            receipt = provider_receipt()
            receipt[key] = False
            with self.subTest(key=key), self.assertRaises(ValueError):
                fresh.validate_provider_receipt(receipt, IDENTITY, FOUNDATION)
        receipt = provider_receipt()
        receipt["candidateGateRecords"]["freshOriginalRootTypeAndProofIdentityPassed"] = False
        with self.assertRaises(ValueError):
            fresh.validate_provider_receipt(receipt, IDENTITY, FOUNDATION)

    def test_original_issuer_or_downstream_status_cannot_be_invented(self):
        for key in ("originalIssuerPassed", "originalRelocatedRootDefinitionallyEqual", "downstreamConsumerUpdated"):
            receipt = provider_receipt()
            receipt[key] = True
            with self.subTest(key=key), self.assertRaises(ValueError):
                fresh.validate_provider_receipt(receipt, IDENTITY, FOUNDATION)

    def test_stale_or_incomplete_provider_replay_is_rejected(self):
        for field, value in (("exitCode", 1), ("timedOut", True)):
            receipt = provider_receipt()
            receipt["executions"]["replay-entry"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                fresh.validate_provider_receipt(receipt, IDENTITY, FOUNDATION)
        receipt = provider_receipt()
        receipt["candidateExecutionIdentity"]["runId"] = 47652015879
        with self.assertRaises(ValueError):
            fresh.validate_provider_receipt(receipt, IDENTITY, FOUNDATION)

    def test_native_statement_and_exact_families_cannot_change(self):
        receipt = provider_receipt()
        receipt["nativeStatement"] = "weaker theorem"
        with self.assertRaises(ValueError):
            fresh.validate_provider_receipt(receipt, IDENTITY, FOUNDATION)
        receipt = provider_receipt()
        receipt["objects"]["HuTransportedProof"] = receipt["objects"].pop("HuTransportedCandidate")
        with self.assertRaises(ValueError):
            fresh.validate_provider_receipt(receipt, IDENTITY, FOUNDATION)

    def test_single_object_storage_reconstitutes_exact_evidence_paths(self):
        with tempfile.TemporaryDirectory() as temporary:
            bundle = Path(temporary)
            (bundle / "objects").mkdir()
            (bundle / "fresh-candidate-evidence/commands").mkdir(parents=True)
            (bundle / "fresh-candidate-evidence/commands/log").write_bytes(b"fresh command")
            receipt = candidate_receipt()
            for module, objects in receipt["objects"].items():
                for filename in objects:
                    (bundle / "objects" / filename).write_bytes(module.encode())
            locations = fresh.candidate_object_relocations(receipt)
            with fresh.complete_candidate_evidence(bundle, locations) as complete:
                self.assertEqual((complete / "commands/log").read_bytes(), b"fresh command")
                for path, origin in locations.items():
                    self.assertEqual((complete / path).read_bytes(), (bundle / origin).read_bytes())
            self.assertTrue(all((bundle / origin).exists() for origin in locations.values()))

    def test_evidence_relocation_cannot_escape_with_a_fake_object_name(self):
        receipt = candidate_receipt()
        receipt["objects"][fresh.FAMILIES[1]]["../../other"] = {}
        with self.assertRaises(ValueError):
            fresh.candidate_object_relocations(receipt)


class CampaignBoundary(unittest.TestCase):
    def test_complete_current_candidate_is_a_handoff_only(self):
        receipt = candidate_receipt()
        fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)
        self.assertIs(receipt["accepted"], False)
        self.assertIs(receipt["providerIssued"], False)

    def test_every_fresh_gate_is_required(self):
        for name in fresh.CANDIDATE_GATES:
            with self.subTest(name=name):
                receipt = candidate_receipt()
                receipt[name] = False
                with self.assertRaises(ValueError):
                    fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)

    def test_prior_campaign_or_attempt_is_rejected(self):
        for name, value in (("runId", 122), ("runAttempt", 2), ("workflowSha", "0" * 40),
                            ("sourceCommit", "1" * 40)):
            with self.subTest(name=name):
                receipt = candidate_receipt()
                receipt["executionIdentity"][name] = value
                with self.assertRaises(ValueError):
                    fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)

    def test_old_kernel_success_in_new_receipt_is_rejected(self):
        receipt = candidate_receipt()
        receipt["executions"]["transport"]["executionIdentity"]["runId"] = 47652015879
        with self.assertRaises(ValueError):
            fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)

    def test_old_provider_or_candidate_reuse_flags_are_rejected(self):
        for name in ("priorHuObjectsImported", "historicalProviderUsedForAcceptance"):
            receipt = candidate_receipt()
            receipt[name] = True
            with self.subTest(name=name), self.assertRaises(ValueError):
                fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)

    def test_another_foundation_is_rejected(self):
        receipt = candidate_receipt()
        receipt["foundation"]["receiptSha256"] = "e" * 64
        with self.assertRaises(ValueError):
            fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)

    def test_missing_extra_or_timed_out_phase_is_rejected(self):
        receipt = candidate_receipt()
        del receipt["executions"]["replay-candidate"]
        with self.assertRaises(ValueError):
            fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)
        receipt = candidate_receipt()
        receipt["executions"]["fake-replay"] = {}
        with self.assertRaises(ValueError):
            fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)
        receipt = candidate_receipt()
        receipt["executions"]["replay-candidate"]["timedOut"] = True
        with self.assertRaises(ValueError):
            fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)

    def test_unissued_candidate_cannot_be_labeled_a_provider(self):
        for name in ("accepted", "providerIssued"):
            receipt = candidate_receipt()
            receipt[name] = True
            with self.subTest(name=name), self.assertRaises(ValueError):
                fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)

    def test_old_three_family_layout_is_rejected(self):
        receipt = candidate_receipt()
        receipt["objects"]["HuTransportedProof"] = receipt["objects"].pop("HuTransportedCandidate")
        with self.assertRaises(ValueError):
            fresh.validate_candidate_receipt(receipt, IDENTITY, FOUNDATION)


class RealFailureBoundary(unittest.TestCase):
    def test_completed_mismatch_after_kernel_identity_is_allowed(self):
        fresh.validate_transport_report(*transport_record())

    def test_memory_timeout_or_kernel_error_is_not_a_mismatch(self):
        for update in ({"timedOut": True, "exitCode": 124}, {"timedOut": False, "exitCode": 137},
                       {"timedOut": False, "exitCode": -9}):
            report, execution, checkpoint = transport_record()
            execution.update(update)
            with self.subTest(update=update), self.assertRaises(ValueError):
                fresh.validate_transport_report(report, execution, checkpoint)

    def test_incomplete_or_different_exact_statement_is_rejected(self):
        for name, value in (("comparisonCompleted", False), ("status", "error"), ("matches", None),
                            ("expectedStatementName", "WeakenedStatement"), ("transportedTheorem", "Other.root")):
            report, execution, checkpoint = transport_record()
            report[name] = value
            with self.subTest(name=name), self.assertRaises(ValueError):
                fresh.validate_transport_report(report, execution, checkpoint)

    def test_candidate_cannot_skip_root_identity_helpers_or_full_scope(self):
        for name, value in (("sourceIdentityChecksPassed", False), ("postReplayHelperAndAnchorChecksPassed", False),
                            ("kernelReplayCompleted", False), ("selectedDeclarations", 2),
                            ("savedDeclarations", 139391), ("independentReplayCompleted", True)):
            report, execution, checkpoint = transport_record()
            checkpoint[name] = value
            with self.subTest(name=name), self.assertRaises(ValueError):
                fresh.validate_transport_report(report, execution, checkpoint)


class ObjectAndEvidenceBoundary(unittest.TestCase):
    def test_all_four_families_and_sidecars_are_hash_bound(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for module in fresh.FAMILIES:
                (root / (module + ".olean")).write_bytes(module.encode())
            (root / "HeckeStableChallenge.olean.private").write_bytes(b"private")
            manifest = fresh.object_manifest(root)
            self.assertEqual(set(manifest), set(fresh.FAMILIES))
            self.assertIn("HeckeStableChallenge.olean.private", manifest["HeckeStableChallenge"])
            (root / "HuTransportedCandidate.olean").write_bytes(b"changed")
            self.assertNotEqual(fresh.object_manifest(root), manifest)

    def test_compiler_metadata_does_not_become_a_proof_family(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for module in fresh.FAMILIES:
                (root / (module + ".olean")).write_bytes(module.encode())
            expected = fresh.object_manifest(root)
            for filename in ("HeckeStableChallenge.olean.hash",
                             "HuTransportedCandidate.ilean",
                             "HuTransportedProof.olean.hash"):
                (root / filename).write_text("compiler metadata, not an olean")
            self.assertEqual(fresh.object_manifest(root), expected)
            self.assertNotIn("HuTransportedProof", fresh.object_manifest(root))
            # Metadata is still included in the immutable exported byte manifest.
            payload = fresh.file_manifest(root)
            self.assertIn("HuTransportedProof.olean.hash", payload)
            (root / "HuTransportedProof.olean").write_bytes(b"unaccepted proof")
            with self.assertRaisesRegex(ValueError, "unexpected entries"):
                fresh.object_manifest(root)

    def test_unknown_hash_metadata_and_unsafe_metadata_are_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for module in fresh.FAMILIES:
                (root / (module + ".olean")).write_bytes(module.encode())
            (root / "Unrecognized.olean.hash").write_text("not a known module")
            with self.assertRaisesRegex(ValueError, "unexpected entries"):
                fresh.object_manifest(root)
            (root / "Unrecognized.olean.hash").unlink()
            (root / "HeckeStableChallenge.olean.hash").symlink_to(root / "HeckeStableChallenge.olean")
            with self.assertRaisesRegex(ValueError, "Unsafe fresh object"):
                fresh.object_manifest(root)

    def test_unknown_sidecar_or_extra_module_is_rejected(self):
        for filename in ("HuTransportedProof.olean", "HeckeStableChallenge.olean.fake", "unexplained.json"):
            with self.subTest(filename=filename), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                for module in fresh.FAMILIES:
                    (root / (module + ".olean")).write_bytes(b"new")
                (root / filename).write_bytes(b"unexpected")
                with self.assertRaises(ValueError):
                    fresh.object_manifest(root)

    def test_symlink_object_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "target").write_bytes(b"not a fresh module")
            (root / "HeckeStableChallenge.olean").symlink_to(root / "target")
            with self.assertRaises(ValueError):
                fresh.object_family(root, "HeckeStableChallenge")

    def test_bundle_root_symlinks_are_rejected_before_resolution(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            target = root / "target"
            target.mkdir()
            (target / "candidate-receipt.json").write_text("{}")
            linked = root / "linked"
            linked.symlink_to(target, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "unsafe candidate bundle root"):
                fresh.verify_candidate_bundle(root, linked, "a" * 64, {}, {})
            with self.assertRaisesRegex(ValueError, "unsafe provider bundle root"):
                fresh.verify_provider_bundle(root, linked, "a" * 64, {}, {})
            with self.assertRaisesRegex(ValueError, "unsafe fresh evidence root"):
                fresh.checked_file(linked, "candidate-receipt.json")

    def test_extra_evidence_and_changed_bytes_are_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "record.json").write_text('{"accepted": false}\n')
            manifest = fresh.file_manifest(root)
            fresh.verify_manifest(root, manifest)
            (root / "extra.log").write_text("old result")
            with self.assertRaises(ValueError):
                fresh.verify_manifest(root, manifest)
            (root / "extra.log").unlink()
            (root / "record.json").write_text('{"accepted": true}\n')
            with self.assertRaises(ValueError):
                fresh.verify_manifest(root, manifest)

    def test_duplicate_json_key_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "receipt.json"
            path.write_text('{"accepted":false,"accepted":true}')
            with self.assertRaises(ValueError):
                fresh.read(path)

    def test_reviewed_source_pins_parse_and_are_not_object_receipts(self):
        fixed = fresh.pins()
        self.assertEqual(fixed["schema"], "hu-fresh-source-pins-v1")
        self.assertFalse(fixed["historicalProviderForComparisonOnly"]["objectsImported"])
        self.assertNotIn("objects", fixed)


if __name__ == "__main__":
    unittest.main()
