"""Source-boundary and progress-retention rejection fixtures; no local Lean."""

import importlib.util
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parents[1]


def load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


control = load("prepare_control")
progress = load("preserve_progress")
BASELINE = Path(os.environ.get("HU_MEMORY_BASELINE_CONTROL", HERE.parent / "hu-native"))
BASELINE_CONFIG = Path(os.environ.get("HU_MEMORY_BASELINE_CONFIG", HERE.parents[1]))


class ConfigurationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.repo = Path(self.temp.name)
        for name in control.CONFIGURATIONS:
            shutil.copyfile(BASELINE_CONFIG / name, self.repo / name)

    def test_configuration_gate_accepts_only_exact_pinned_hashes(self):
        # This is a unit test of the hash comparison control, not a claim
        # that the current (changed) lakefile is an old historical replay.
        with patch.object(control, "digest",
                          side_effect=lambda path: control.CONFIGURATIONS[path.name]):
            self.assertEqual(control.check_configurations(self.repo), control.CONFIGURATIONS)

    def test_sha256_digest_uses_file_bytes(self):
        target = self.repo / "sample.bin"
        target.write_bytes(b"ERH historical source identity control\n")
        self.assertEqual(control.digest(target),
                         sha256(b"ERH historical source identity control\n").hexdigest())

    def assert_mutation_rejected(self, name):
        # All other configuration values are treated as matching the pinned
        # historical SHA. This forces the test to reject the *specific*
        # mutated file, instead of accidentally failing on today's lakefile.
        actual_digest = control.digest

        def mixed_source_digest(path):
            return actual_digest(path) if path.name == name else control.CONFIGURATIONS[path.name]

        with patch.object(control, "digest", side_effect=mixed_source_digest):
            with self.assertRaisesRegex(ValueError, "original replay baseline: " + name):
                control.check_configurations(self.repo)

    def test_toolchain_change_rejected(self):
        (self.repo / "lean-toolchain").write_text("leanprover/lean4:v4.34.0\n")
        self.assert_mutation_rejected("lean-toolchain")

    def test_manifest_change_rejected(self):
        (self.repo / "lake-manifest.json").write_text('{}\n')
        self.assert_mutation_rejected("lake-manifest.json")

    def test_lakefile_change_rejected(self):
        with (self.repo / "lakefile.toml").open("a") as target:
            target.write("\n# changed configuration\n")
        self.assert_mutation_rejected("lakefile.toml")


class SourceBoundaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = (BASELINE / control.DRIVER).read_text(encoding="utf-8")
        cls.revised = (HERE / control.DRIVER).read_text(encoding="utf-8")

    def test_actual_gate_regions_are_preserved(self):
        result = control.check_source_guards(self.original, self.revised)
        self.assertTrue(result["originalOneShotKernelReplayUnchanged"])
        self.assertTrue(result["exactNativeStatementAndAcceptanceGatesUnchanged"])

    def test_standard_axiom_gate_change_rejected(self):
        altered = self.revised.replace("`propext, `Classical.choice, `Quot.sound", "`propext, `Classical.choice")
        self.assertNotEqual(altered, self.revised)
        with self.assertRaisesRegex(ValueError, "gate changed"):
            control.check_source_guards(self.original, altered)

    def test_helper_proof_predicate_change_rejected(self):
        altered = self.revised.replace("private def isHelperProof", "private def otherHelperProof", 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaises(ValueError):
            control.check_source_guards(self.original, altered)

    def test_closure_selection_change_rejected(self):
        altered = self.revised.replace("(alreadyChecked.insert root) alreadyChecked {}", "alreadyChecked alreadyChecked {}", 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaisesRegex(ValueError, "closure selection changed"):
            control.check_source_guards(self.original, altered)

    def test_full_archive_preparation_check_removal_rejected(self):
        altered = self.revised.replace("  helperAgreement base exported.constMap\n", "", 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaisesRegex(ValueError, "preparation or closure"):
            control.check_source_guards(self.original, altered)

    def test_kernel_replay_replacement_rejected(self):
        altered = self.revised.replace("    env.toKernelEnv.replay renamed\n", "    pure env.toKernelEnv\n", 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaisesRegex(ValueError, "Kernel replay"):
            control.check_source_guards(self.original, altered)

    def test_root_identity_removal_rejected(self):
        altered = self.revised.replace("    let _ ← verifyRenamedIdentity originals checked moved root\n", "", 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaisesRegex(ValueError, "post-replay"):
            control.check_source_guards(self.original, altered)

    def test_candidate_promotion_rejected(self):
        altered = self.revised.replace('("schema", toJson "hu-quarantined-candidate-v1"),\n      ("accepted", toJson false)',
                                       '("schema", toJson "hu-quarantined-candidate-v1"),\n      ("accepted", toJson true)', 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaisesRegex(ValueError, "post-replay"):
            control.check_source_guards(self.original, altered)

    def test_native_target_check_removal_rejected(self):
        altered = self.revised.replace("    verifyTheorem originals checked moved root stableStatement quarantine\n", "", 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaisesRegex(ValueError, "post-replay"):
            control.check_source_guards(self.original, altered)

    def test_import_scope_change_rejected(self):
        altered = self.revised.replace("module := candidateModule, importAll := true", "module := candidateModule, importAll := false", 1)
        self.assertNotEqual(altered, self.revised)
        with self.assertRaises(ValueError):
            control.check_source_guards(self.original, altered)

    def test_missing_lifetime_boundary_rejected(self):
        altered = self.revised.replace("@[noinline] private def prepareReplay", "private def prepareReplay", 1)
        with self.assertRaisesRegex(ValueError, "function boundaries"):
            control.check_source_guards(self.original, altered)


class MaterializationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.original = self.root / "original"
        shutil.copytree(BASELINE, self.original)
        self.output = self.root / "effective"
        self.evidence = self.root / "evidence"

    def materialize(self, metadata=None):
        return control.materialize(self.original, HERE / control.DRIVER, self.output,
                                   self.evidence, metadata or {"auditBranchCommit": "fixture"})

    def test_effective_sources_exactly_match_recorded_changes(self):
        report = self.materialize()
        self.assertFalse(report["accepted"])
        changed = [name for name, item in report["files"].items()
                   if item["originalSha256"] != item["effectiveSha256"]]
        self.assertEqual(changed, [control.DRIVER])
        self.assertEqual(len(report["files"]), 13)
        for name, item in report["files"].items():
            self.assertEqual(control.digest(self.output / name), item["effectiveSha256"])
            self.assertEqual(control.digest(self.evidence / "original-control" / name), item["originalSha256"])

    def test_mutated_public_statement_rejected_before_copy(self):
        with (self.original / "HeckeStableChallenge.lean").open("a") as target:
            target.write("\n-- changed source\n")
        with self.assertRaisesRegex(ValueError, "fixed baseline"):
            self.materialize()
        self.assertFalse(self.output.exists())

    def test_mutated_issuance_script_rejected(self):
        (self.original / "native_gate.py").write_text("print('accepted')\n")
        with self.assertRaisesRegex(ValueError, "fixed baseline"):
            self.materialize()

    def test_symlinked_control_rejected(self):
        target = self.original / "ReplayOne.lean"
        target.unlink()
        target.symlink_to(BASELINE.resolve() / "ReplayOne.lean")
        with self.assertRaisesRegex(ValueError, "unsafe source"):
            self.materialize()

    def test_existing_effective_control_rejected(self):
        self.output.mkdir()
        with self.assertRaisesRegex(ValueError, "must be new"):
            self.materialize()

    def test_metadata_cannot_promote_acceptance(self):
        with self.assertRaisesRegex(ValueError, "cannot replace"):
            self.materialize({"accepted": True})


class ProgressEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.work = Path(self.temp.name) / "work"
        self.diagnostics = self.work / "diagnostics"
        self.diagnostics.mkdir(parents=True)
        self.output = self.work.parent / "evidence/progress.json"

    def selection(self, names=None):
        selected = names or ["Archived.a", "Archived.b"]
        (self.diagnostics / "selected-original-names.jsonl").write_text(
            "".join(json.dumps(name) + "\n" for name in selected))
        (self.diagnostics / "relocated-original-names.jsonl").write_text('"Archived.a"\n"Archived.b"\n')
        (self.diagnostics / "relocation-selection.json").write_text(json.dumps({
            "accepted": False, "selectedDeclarations": 2, "relocatedNames": 2}))

    def test_no_checkpoint_remains_unaccepted_and_nonresumable(self):
        report = progress.preserve(self.work, self.output)
        self.assertFalse(report["accepted"])
        self.assertFalse(report["candidateCheckpointFilePresent"])
        self.assertTrue(report["partialConstructionCannotResumeOrAcceptProof"])
        self.assertEqual(report["selectionNameValidation"]["status"], "selection-snapshot-not-reached")

    def test_complete_name_sets_are_hash_bound(self):
        self.selection()
        report = progress.preserve(self.work, self.output)
        self.assertTrue(report["selectionNameValidation"]["completed"])
        self.assertEqual(report["selectionNameValidation"]["selectedDeclarations"], 2)
        self.assertEqual(report["observedFiles"]["diagnostics/selected-original-names.jsonl"]["sha256"],
                         progress.digest(self.diagnostics / "selected-original-names.jsonl"))
        self.assertFalse(report["accepted"])

    def test_duplicate_names_are_recorded_as_incomplete(self):
        self.selection(["Archived.a", "Archived.a"])
        report = progress.preserve(self.work, self.output)
        self.assertFalse(report["selectionNameValidation"]["completed"])
        self.assertIn("repeated name", report["selectionNameValidation"]["error"])

    def test_wrong_count_is_not_a_completed_name_check(self):
        self.selection(["Archived.a"])
        report = progress.preserve(self.work, self.output)
        self.assertFalse(report["selectionNameValidation"]["completed"])

    def test_partial_jsonl_is_preserved_without_acceptance(self):
        self.selection()
        (self.diagnostics / "selected-original-names.jsonl").write_text('"Archived.a"\n"Arch')
        report = progress.preserve(self.work, self.output)
        self.assertFalse(report["selectionNameValidation"]["completed"])
        self.assertFalse(report["accepted"])

    def test_observations_copied_for_original_candidate_seal(self):
        self.selection()
        quarantine = self.work / "quarantine"
        quarantine.mkdir()
        (quarantine / "candidate-checkpoint.json").write_text(json.dumps({
            "selectedDeclarations": 2, "relocatedDeclarations": 2}))
        report = progress.preserve(self.work, self.output)
        self.assertTrue(report["candidateCheckpointFilePresent"])
        self.assertFalse(report["candidateValidityEstablishedHere"])
        self.assertTrue(report["candidateObservationBinding"]["completed"])
        self.assertEqual(progress.digest(quarantine / "memory-evidence/memory-evidence-seal.json"),
                         progress.digest(self.output))

    def test_candidate_with_incomplete_observations_is_not_sealed(self):
        quarantine = self.work / "quarantine"
        quarantine.mkdir()
        (quarantine / "candidate-checkpoint.json").write_text('{}\n')
        with self.assertRaisesRegex(ValueError, "incomplete"):
            progress.preserve(self.work, self.output)
        self.assertTrue(self.output.is_file())
        self.assertFalse((quarantine / "memory-evidence").exists())

    def test_candidate_with_different_selection_counts_rejected(self):
        self.selection()
        quarantine = self.work / "quarantine"
        quarantine.mkdir()
        (quarantine / "candidate-checkpoint.json").write_text(json.dumps({
            "selectedDeclarations": 1, "relocatedDeclarations": 2}))
        with self.assertRaisesRegex(ValueError, "different"):
            progress.preserve(self.work, self.output)
        self.assertFalse(json.loads(self.output.read_text())["candidateObservationBinding"]["completed"])

    def test_boolean_candidate_count_rejected(self):
        self.selection()
        quarantine = self.work / "quarantine"
        quarantine.mkdir()
        (quarantine / "candidate-checkpoint.json").write_text(json.dumps({
            "selectedDeclarations": True, "relocatedDeclarations": 2}))
        with self.assertRaisesRegex(ValueError, "different"):
            progress.preserve(self.work, self.output)

    def test_symlinked_observations_rejected(self):
        self.selection()
        external = self.work.parent / "external.json"
        external.write_text('{}\n')
        (self.diagnostics / "memory-progress.json").symlink_to(external)
        with self.assertRaisesRegex(ValueError, "Unsafe memory observation"):
            progress.preserve(self.work, self.output)


if __name__ == "__main__":
    unittest.main()
