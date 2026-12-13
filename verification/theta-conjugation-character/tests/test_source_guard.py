from __future__ import annotations

from contextlib import contextmanager
import copy
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest


DIRECTORY = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "theta_conjugation_source_guard", DIRECTORY / "source_guard.py")
assert SPEC is not None and SPEC.loader is not None
guard = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(guard)


class SourceBoundaryTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.changes = self.root / "changes"
        self.original = self.root / "original"
        self.controls = self.root / "controls"
        self.stage = self.changes / guard.STAGE
        self.stage.mkdir(parents=True)
        shutil.copytree(DIRECTORY / "source", self.stage / "source")
        self.manifest = json.loads((DIRECTORY / "stage.json").read_text())
        self.owners = {"original": self.original, "controls": self.controls}
        # Keep the real new sources and reviewed inventory. Only unavailable
        # historical inputs become synthetic, individually fingerprinted files.
        for entry in self.manifest["protectedInputs"]:
            path = self.owners[entry["owner"]] / entry["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("Protected fixture: " + entry["owner"] + ":" + entry["path"] + "\n")
            entry["fingerprint"] = guard.fingerprint(path)
        self.save()

    def save(self):
        (self.stage / "stage.json").write_text(json.dumps(self.manifest))

    def validate(self):
        return guard.validate(self.changes, self.original, self.controls)

    def source(self, index=1):
        return self.changes / self.manifest["stages"][index]["source"]

    def protected(self, owner):
        return next(entry for entry in self.manifest["protectedInputs"] if entry["owner"] == owner)

    @contextmanager
    def rewritten_source(self, transform, *, index=1, refresh_hash=True):
        path = self.source(index)
        before = path.read_bytes()
        entry = self.manifest["stages"][index]
        fingerprint = copy.deepcopy(entry["sourceFingerprint"])
        path.write_text(transform(before.decode()))
        if refresh_hash:
            entry["sourceFingerprint"] = guard.fingerprint(path)
        self.save()
        try:
            yield
        finally:
            path.write_bytes(before)
            entry["sourceFingerprint"] = fingerprint
            self.save()

    def test_complete_report_retains_eighteen_targets_and_withholds_acceptance(self):
        report = self.validate()
        self.assertIs(report["sourceChecksPassed"], True)
        self.assertIs(report["kernelVerificationPerformed"], False)
        self.assertIs(report["theoremAcceptanceIssued"], False)
        self.assertNotIn("accepted", report)
        self.assertEqual(list(report["sources"]), list(guard.ROOTS))
        self.assertEqual([len(report["sources"][root]["targets"]) for root in guard.ROOTS], [6, 12])
        self.assertEqual(len(report["protectedSources"]), 9)
        self.assertEqual(set(report["protectedSources"]),
                         {owner + ":" + path for owner, path in guard.PROTECTED_INPUTS})
        for index, root in enumerate(guard.ROOTS):
            entry = self.manifest["stages"][index]
            source = report["sources"][root]
            self.assertEqual(source["fingerprint"], guard.fingerprint(self.source(index)))
            self.assertEqual(source["targets"], entry["targets"])
            self.assertEqual(source["imports"], entry["imports"])
            self.assertEqual(source["printDefinitions"], entry["printDefinitions"])
        self.assertEqual(report["manifest"], guard.fingerprint(self.stage / "stage.json"))
        self.assertEqual(report["rebuildPolicy"], self.manifest["rebuildPolicy"])
        integration = report["integration"]
        self.assertEqual(integration["orderedRoots"], [*guard.PRIOR_ROOTS, *guard.ROOTS])
        self.assertEqual((integration["precedingTargetCount"], integration["newTargetCount"],
                          integration["totalTargetCount"], integration["independentRootReplayCount"]),
                         (69, 18, 87, 7))

    def test_changed_protected_arithmetic_or_adapter_is_rejected(self):
        for owner in ("original", "controls"):
            with self.subTest(owner=owner):
                entry = self.protected(owner)
                path = self.owners[owner] / entry["path"]
                before = path.read_bytes()
                path.write_bytes(before + b"Changed protected input.\n")
                try:
                    with self.assertRaisesRegex(ValueError, "pinned arithmetic or adapter source changed"):
                        self.validate()
                finally:
                    path.write_bytes(before)

    def test_missing_protected_file_is_rejected(self):
        entry = self.protected("original")
        (self.original / entry["path"]).unlink()
        with self.assertRaisesRegex(ValueError, "Required source file is missing"):
            self.validate()

    def test_omitted_protected_input_is_rejected(self):
        self.manifest["protectedInputs"].pop()
        self.save()
        with self.assertRaisesRegex(ValueError, "exact original arithmetic and prior adapter inputs"):
            self.validate()

    def test_changed_new_source_is_rejected_without_a_new_fingerprint(self):
        with self.rewritten_source(lambda text: text + "\n-- Changed reviewed source.\n",
                                   refresh_hash=False):
            with self.assertRaisesRegex(ValueError, "reviewed new source changed"):
                self.validate()

    def test_omitted_target_is_rejected(self):
        self.manifest["stages"][1]["targets"].pop()
        self.save()
        with self.assertRaisesRegex(ValueError, "exact target inventory"):
            self.validate()

    def test_omitted_public_construction_print_is_rejected(self):
        self.manifest["stages"][1]["printDefinitions"].clear()
        self.save()
        with self.assertRaisesRegex(ValueError, "public construction must be printed"):
            self.validate()

    def test_global_and_private_assumptions_are_rejected_after_hash_refresh(self):
        additions = [
            "variable (extraCompatibility : True)",
            "private axiom hiddenCompatibility : False",
            "@[simp] private axiom hiddenCompatibility : False",
        ]
        for addition in additions:
            with self.subTest(addition=addition):
                with self.rewritten_source(lambda text: text.replace(
                        "namespace FieldTarget\n", "namespace FieldTarget\n" + addition + "\n", 1)):
                    with self.assertRaisesRegex(ValueError, "admissions or global assumptions"):
                        self.validate()

    def test_admissions_are_rejected_after_hash_refresh(self):
        for tactic in ("sorry", "admit", "native_decide"):
            with self.subTest(tactic=tactic):
                with self.rewritten_source(lambda text: text.replace(
                        "namespace FieldTarget\n", "namespace FieldTarget\n"
                        "private theorem hiddenProof : True := by " + tactic + "\n", 1)):
                    with self.assertRaisesRegex(ValueError, "admissions or global assumptions"):
                        self.validate()

    def test_symlinked_source_parent_is_rejected(self):
        source_directory = self.source().parent
        moved = self.root / "moved-sources"
        source_directory.rename(moved)
        source_directory.symlink_to(moved, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "Symlinked source files or parent"):
            self.validate()

    def test_symlinked_protected_owner_is_rejected(self):
        moved = self.root / "moved-original"
        self.original.rename(moved)
        self.original.symlink_to(moved, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "Symlinked source files or parent"):
            self.validate()

    def test_changed_import_is_rejected_after_hash_refresh(self):
        with self.rewritten_source(lambda text: "import Mathlib.Tactic\n" + text):
            with self.assertRaisesRegex(ValueError, "imports"):
                self.validate()

    def test_import_parser_does_not_silently_drop_valid_extra_imports(self):
        for added_import in ("import Mathlib Mathlib.Tactic\n", "  import Mathlib.Tactic\n"):
            with self.subTest(import_line=added_import.strip()):
                with self.rewritten_source(lambda text: added_import + text):
                    with self.assertRaisesRegex(ValueError, "import"):
                        self.validate()

    def test_import_boundary_survives_refreshing_manifest_imports(self):
        with self.rewritten_source(lambda text: "import Mathlib.Tactic\n" + text):
            self.manifest["stages"][1]["imports"].insert(0, "Mathlib.Tactic")
            self.save()
            with self.assertRaisesRegex(ValueError, "exact reviewed imports changed"):
                self.validate()

    def test_attributed_public_declaration_cannot_escape_target_inventory(self):
        with self.rewritten_source(lambda text: text.replace(
                "namespace FieldTarget\n", "namespace FieldTarget\n"
                "@[simp] theorem unlistedFact : True := by trivial\n", 1)):
            with self.assertRaisesRegex(ValueError, "exact target inventory"):
                self.validate()

    def test_stage_order_is_preserved(self):
        self.manifest["stages"].reverse()
        self.save()
        with self.assertRaisesRegex(ValueError, "stages must retain their exact order"):
            self.validate()

    def test_stage_source_cannot_be_substituted(self):
        self.manifest["stages"][1]["source"] = self.manifest["stages"][0]["source"]
        self.save()
        with self.assertRaisesRegex(ValueError, "substituted source owner or replay root"):
            self.validate()

    def test_source_owner_mapping_cannot_escape_the_stage(self):
        self.manifest["newModuleSources"][guard.ROOTS[1]] = "../other/Character.lean"
        self.save()
        with self.assertRaisesRegex(ValueError, "exact new modules must be owned, built, and replayed"):
            self.validate()

    def test_both_actual_module_replays_are_required(self):
        self.manifest["freshIndependentReplayRoots"].pop()
        self.save()
        with self.assertRaisesRegex(ValueError, "exact new modules must be owned, built, and replayed"):
            self.validate()

    def test_axiom_allowlist_cannot_be_weakened(self):
        self.manifest["allowedAxioms"].append("sorryAx")
        self.save()
        with self.assertRaisesRegex(ValueError, "foundational axiom policy changed"):
            self.validate()

    def test_each_source_and_compiler_pin_is_enforced(self):
        for key in guard.PINS:
            with self.subTest(pin=key):
                original = self.manifest[key]
                self.manifest[key] = "0" * 40
                self.save()
                try:
                    with self.assertRaisesRegex(ValueError, "pinned mathematical source or compiler identity"):
                        self.validate()
                finally:
                    self.manifest[key] = original
                    self.save()

    def test_full_source_rebuild_policy_cannot_be_weakened(self):
        weakening = {
            "mode": "cached-project-continuation",
            "restoreAcceptedProjectObjects": True,
            "reusePriorTheoremAcceptance": True,
            "includeMathlibSourceDependencies": False,
            "consumeRunningCampaignArtifacts": True,
            "executionEnvironment": "local Lean",
        }
        for key, value in weakening.items():
            with self.subTest(policy=key):
                original = self.manifest["rebuildPolicy"][key]
                self.manifest["rebuildPolicy"][key] = value
                self.save()
                try:
                    with self.assertRaisesRegex(ValueError, "separate full clean source rebuild"):
                        self.validate()
                finally:
                    self.manifest["rebuildPolicy"][key] = original
                    self.save()

    def test_prior_targets_and_seven_root_replays_cannot_be_dropped(self):
        baseline = copy.deepcopy(self.manifest["integration"])
        changes = [
            ("orderedRoots", baseline["orderedRoots"][1:]),
            ("precedingTargetCount", 58),
            ("totalTargetCount", 86),
            ("independentRootReplayCount", 6),
        ]
        for key, value in changes:
            with self.subTest(integration=key):
                self.manifest["integration"] = {**baseline, key: value}
                self.save()
                with self.assertRaisesRegex(ValueError, "69 preceding targets and seven exact root replays"):
                    self.validate()

    def test_source_only_manifest_cannot_claim_kernel_or_theorem_acceptance(self):
        for key, value in (("status", "accepted"), ("kernelVerificationPerformed", True),
                           ("theoremAcceptanceIssued", True)):
            with self.subTest(claim=key):
                original = self.manifest[key]
                self.manifest[key] = value
                self.save()
                try:
                    with self.assertRaisesRegex(ValueError, "source check cannot claim theorem acceptance"):
                        self.validate()
                finally:
                    self.manifest[key] = original
                    self.save()


if __name__ == "__main__":
    unittest.main()
