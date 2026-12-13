"""Exercise fresh-foundation acceptance without invoking Lean or network access."""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("fresh_environment_under_test", HERE / "environment.py")
environment = importlib.util.module_from_spec(spec)
spec.loader.exec_module(environment)


class FreshFoundationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.repo = self.root / "repo"
        self.bundle = self.root / "foundation"
        self.objects = self.bundle / "dependency-objects"
        self.prefix = self.root / "compiler"
        self.repo.mkdir()
        self.objects.mkdir(parents=True)
        self.identity = {"runId": "10001", "runAttempt": "1", "workflowSha": "c" * 40}
        self.package_revisions = {
            "batteries": "b" * 40,
            "mathlib": environment.MATHLIB_COMMIT,
            "proofwidgets": "a" * 40,
            "GRH": environment.GRH_COMMIT,
        }
        self.version = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {environment.LEAN_COMMIT})"
        self.files = {
            "package-builds/mathlib/lib/lean/Mathlib.olean": b"fresh mathlib root",
            "package-builds/mathlib/lib/lean/Mathlib.olean.private": b"private proof data",
            "package-builds/mathlib/lib/lean/Mathlib.olean.server": b"server companion",
            "package-builds/mathlib/lib/lean/Mathlib.ir": b"interpreter bytecode",
            "package-builds/mathlib/lib/lean/Mathlib.ir.sig": b"interpreter signature",
            "package-builds/batteries/lib/lean/Batteries.olean": b"fresh support root",
            "package-builds/proofwidgets/lib/lean/ProofWidgets.olean": b"fresh widget root",
            "package-assets/proofwidgets/widget/js/lake.trace": b"same-run source trace",
            "package-assets/proofwidgets/widget/js/widget.js": b"same-run javascript",
        }
        for name, content in self.files.items():
            path = self.objects / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        self.source_files = {
            "mathlib/Mathlib.lean": "module\n",
            "mathlib/lakefile.lean": "import Lake\n",
            "batteries/Batteries.lean": "module\n",
            "proofwidgets/widget/package-lock.json": "{\"lockfileVersion\": 3}\n",
            "proofwidgets/widget/src/widget.tsx": "export const widget = 1;\n",
            "GRH/grh-compact/src/Lib/Fixture.lean": "module\n",
        }
        for name, content in self.source_files.items():
            path = self.repo / ".lake/packages" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        self.inventory = environment.regular_files(self.objects)
        self.sources = {name: environment.digest(self.repo / ".lake/packages" / name)
                        for name in self.source_files}
        environment.save(self.bundle / "foundation-objects.json", self.inventory)
        environment.save(self.bundle / "foundation-sources.json", self.sources)
        self.receipt = {
            "schema": environment.SCHEMA, "accepted": True,
            **self.identity, "repository": environment.REPOSITORY,
            "sourceCommit": environment.SOURCE_COMMIT,
            "configuration": dict(environment.CONFIG),
            "packageRevisions": dict(self.package_revisions),
            "builtPackages": ["batteries", "mathlib", "proofwidgets"],
            "compilerCommit": environment.LEAN_COMMIT,
            "leanVersion": self.version,
            "cacheDownloads": False, "previousObjectsUsed": False,
            "emptyBuildDirectoriesVerified": True, "buildExitCode": 0,
            "buildCommand": ["lake", "--no-cache", "--rehash", "build", "@batteries", "@mathlib", "@proofwidgets"],
            "widgetSourceBuildCommand": ["lake", "--no-cache", "--rehash", "build", "widgetJsAll"],
            "widgetSourceBuildExitCode": 0,
            "widgetSourceBuildLogSha256": "a" * 64,
            "objectCount": len(self.inventory),
            "objectInventorySha256": environment.digest(self.bundle / "foundation-objects.json"),
            "sourceInventorySha256": environment.digest(self.bundle / "foundation-sources.json"),
        }
        self.receipt_path = self.bundle / "foundation-receipt.json"
        self.environ = {
            "GITHUB_REPOSITORY": environment.REPOSITORY,
            "GITHUB_RUN_ID": self.identity["runId"],
            "GITHUB_RUN_ATTEMPT": self.identity["runAttempt"],
            "GITHUB_SHA": self.identity["workflowSha"],
        }
        self.write_receipt()

    def tearDown(self):
        self.temp.cleanup()

    def write_receipt(self):
        environment.save(self.receipt_path, self.receipt)
        self.environ["EXPECTED_FOUNDATION_RECEIPT_SHA256"] = environment.digest(self.receipt_path)

    def fake_capture(self, command, cwd):
        self.assertEqual(Path(cwd), self.repo)
        if command == ["lean", "--version"]:
            return self.version
        if command == ["lean", "--print-prefix"]:
            return str(self.prefix)
        raise AssertionError(f"Unexpected subprocess in pure verifier test: {command}")

    def verify(self, objects=None):
        with patch.dict(os.environ, self.environ, clear=True), \
                patch.object(environment, "source_packages", return_value=self.package_revisions), \
                patch.object(environment, "capture", side_effect=self.fake_capture):
            return environment.verify_fresh_environment(
                self.repo, self.receipt_path, objects or self.objects)

    def test_same_run_complete_inventory_accepted(self):
        result = self.verify()
        self.assertTrue(result["accepted"])
        self.assertEqual(result["runId"], "10001")
        search = result["leanPath"].split(os.pathsep)
        self.assertEqual(search, [
            str(self.objects / "package-builds/batteries/lib/lean"),
            str(self.objects / "package-builds/mathlib/lib/lean"),
            str(self.objects / "package-builds/proofwidgets/lib/lean"),
            str(self.prefix / "lib/lean"),
        ])
        self.assertNotIn("GRH", result["leanPath"])
        self.assertEqual(result["receiptSha256"], environment.digest(self.receipt_path))

    def test_another_run_rejected(self):
        self.environ["GITHUB_RUN_ID"] = "10002"
        with self.assertRaisesRegex(ValueError, "another campaign"):
            self.verify()

    def test_another_attempt_rejected(self):
        self.environ["GITHUB_RUN_ATTEMPT"] = "2"
        with self.assertRaisesRegex(ValueError, "another campaign"):
            self.verify()

    def test_another_source_sha_rejected(self):
        self.environ["GITHUB_SHA"] = "d" * 40
        with self.assertRaisesRegex(ValueError, "another campaign"):
            self.verify()

    def test_missing_producing_job_digest_rejected(self):
        del self.environ["EXPECTED_FOUNDATION_RECEIPT_SHA256"]
        with self.assertRaisesRegex(ValueError, "producing job output"):
            self.verify()

    def test_changed_receipt_bytes_rejected(self):
        with self.receipt_path.open("a") as stream:
            stream.write(" ")
        with self.assertRaisesRegex(ValueError, "producing job output"):
            self.verify()

    def test_previous_object_use_rejected(self):
        self.receipt["previousObjectsUsed"] = True
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "previous compiled cache"):
            self.verify()

    def test_cache_download_permission_rejected(self):
        self.receipt["cacheDownloads"] = True
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "previous compiled cache"):
            self.verify()

    def test_nonempty_initial_build_rejected(self):
        self.receipt["emptyBuildDirectoriesVerified"] = False
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "Incomplete clean"):
            self.verify()

    def test_missing_no_cache_build_flag_rejected(self):
        self.receipt["buildCommand"].remove("--no-cache")
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "build command"):
            self.verify()

    def test_incomplete_package_set_rejected(self):
        self.receipt["builtPackages"].remove("mathlib")
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "package set"):
            self.verify()

    def test_widget_source_build_must_complete_without_cache(self):
        for field, value in (
                ("widgetSourceBuildExitCode", 1),
                ("widgetSourceBuildLogSha256", ""),
                ("widgetSourceBuildCommand", ["lake", "build", "widgetJsAll"])):
            original = self.receipt[field]
            self.receipt[field] = value
            self.write_receipt()
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Widget assets"):
                self.verify()
            self.receipt[field] = original
        self.write_receipt()

    def test_changed_source_revision_rejected(self):
        self.receipt["packageRevisions"]["GRH"] = "d" * 40
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "package revisions"):
            self.verify()

    def test_missing_private_sidecar_rejected(self):
        (self.objects / "package-builds/mathlib/lib/lean/Mathlib.olean.private").unlink()
        with self.assertRaisesRegex(ValueError, "objects changed or incomplete"):
            self.verify()

    def test_changed_ir_signature_rejected(self):
        (self.objects / "package-builds/mathlib/lib/lean/Mathlib.ir.sig").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "objects changed or incomplete"):
            self.verify()

    def test_widget_assets_outside_build_directory_are_authenticated(self):
        (self.objects / "package-assets/proofwidgets/widget/js/widget.js").write_bytes(b"stale widget")
        with self.assertRaisesRegex(ValueError, "objects changed or incomplete"):
            self.verify()

    def test_widget_trace_cannot_be_omitted_during_handoff(self):
        (self.objects / "package-assets/proofwidgets/widget/js/lake.trace").unlink()
        with self.assertRaisesRegex(ValueError, "objects changed or incomplete"):
            self.verify()

    def test_extra_project_object_rejected(self):
        extra = self.objects / "package-builds/mathlib/lib/lean/HeckeSevenEighthsSolution.olean"
        extra.write_bytes(b"unrecorded project object")
        with self.assertRaisesRegex(ValueError, "objects changed or incomplete"):
            self.verify()

    def test_grh_object_family_rejected_even_if_listed(self):
        name = "package-builds/GRH/lib/lean/Main.olean"
        path = self.objects / name
        path.parent.mkdir(parents=True)
        path.write_bytes(b"project proof objects do not belong in the foundation")
        self.inventory[name] = environment.digest(path)
        environment.save(self.bundle / "foundation-objects.json", self.inventory)
        self.receipt["objectCount"] = len(self.inventory)
        self.receipt["objectInventorySha256"] = environment.digest(self.bundle / "foundation-objects.json")
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "object family"):
            self.verify()

    def test_unsafe_inventory_path_rejected(self):
        self.inventory["package-builds/mathlib/../outside.olean"] = "0" * 64
        environment.save(self.bundle / "foundation-objects.json", self.inventory)
        self.receipt["objectCount"] = len(self.inventory)
        self.receipt["objectInventorySha256"] = environment.digest(self.bundle / "foundation-objects.json")
        self.write_receipt()
        with self.assertRaisesRegex(ValueError, "Unsafe object path"):
            self.verify()

    def test_nested_object_symlink_rejected(self):
        target = self.objects / "package-builds/mathlib/lib/lean/Mathlib.olean"
        link = target.with_name("Other.olean")
        link.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "Symlink"):
            self.verify()

    def test_root_object_symlink_rejected(self):
        link = self.root / "linked-objects"
        link.symlink_to(self.objects, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "[Ss]ymlink|unsafe object"):
            self.verify(link)

    def test_changed_actual_source_bytes_rejected(self):
        source = self.repo / ".lake/packages/mathlib/Mathlib.lean"
        source.write_text("module\n-- changed source\n")
        with self.assertRaisesRegex(ValueError, "Source bytes differ"):
            self.verify()

    def test_widget_lockfile_is_bound_as_source(self):
        source = self.repo / ".lake/packages/proofwidgets/widget/package-lock.json"
        source.write_text("{\"lockfileVersion\": 2}\n")
        with self.assertRaisesRegex(ValueError, "Source bytes differ"):
            self.verify()

    def test_changed_source_inventory_rejected(self):
        with (self.bundle / "foundation-sources.json").open("a") as stream:
            stream.write(" ")
        with self.assertRaisesRegex(ValueError, "Source inventory changed"):
            self.verify()

    def test_wrong_consumer_compiler_rejected(self):
        self.version = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit " + "d" * 40 + ")"
        with self.assertRaisesRegex(ValueError, "Consumer compiler differs"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
