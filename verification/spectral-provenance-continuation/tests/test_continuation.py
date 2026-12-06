"""Python rejection fixtures; no fake proof object is ever executed by Lean."""

import copy
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import urllib.request
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import checkpoint
import checkpoint_inputs as inputs
import continue_application


class MetadataTests(unittest.TestCase):
    def fixture(self):
        artifact = {
            "id": inputs.ARTIFACT_ID, "name": inputs.ARTIFACT_NAME, "expired": False,
            "size_in_bytes": inputs.ARTIFACT_BYTES, "digest": "sha256:" + inputs.ARTIFACT_SHA256,
            "workflow_run": {"id": inputs.RUN_ID, "head_sha": inputs.COMMIT,
                             "head_branch": inputs.BRANCH, "repository_id": inputs.REPOSITORY_ID,
                             "head_repository_id": inputs.REPOSITORY_ID},
        }
        run = {
            "id": inputs.RUN_ID, "run_attempt": inputs.RUN_ATTEMPT, "head_sha": inputs.COMMIT,
            "head_branch": inputs.BRANCH, "event": "push", "path": inputs.WORKFLOW,
            "status": "completed", "conclusion": "failure",
            "repository": {"id": inputs.REPOSITORY_ID}, "head_repository": {"id": inputs.REPOSITORY_ID},
        }
        return artifact, run

    def test_exact_artifact_and_run(self):
        inputs.check_metadata(*self.fixture())

    def test_wrong_artifact_identity_is_rejected(self):
        artifact, run = self.fixture()
        for key, value in (("id", 1), ("name", "other"), ("expired", True),
                           ("size_in_bytes", 1), ("digest", "sha256:" + "0" * 64)):
            with self.subTest(key=key), self.assertRaises(checkpoint.CheckpointError):
                inputs.check_metadata({**artifact, key: value}, run)

    def test_wrong_origin_is_rejected(self):
        artifact, run = self.fixture()
        for key, value in (("id", 1), ("head_sha", "0" * 40), ("head_branch", "other"),
                           ("repository_id", 1), ("head_repository_id", 1)):
            changed = copy.deepcopy(artifact)
            changed["workflow_run"][key] = value
            with self.subTest(key=key), self.assertRaises(checkpoint.CheckpointError):
                inputs.check_metadata(changed, run)

    def test_wrong_run_scope_is_rejected(self):
        artifact, run = self.fixture()
        for key, value in (("id", 1), ("run_attempt", 2), ("head_sha", "0" * 40),
                           ("head_branch", "other"), ("event", "pull_request"),
                           ("path", "other.yml"), ("status", "in_progress"),
                           ("conclusion", "success"), ("head_repository", {"id": 1}),
                           ("repository", {"id": 1})):
            with self.subTest(key=key), self.assertRaises(checkpoint.CheckpointError):
                inputs.check_metadata(artifact, {**run, key: value})

    def test_redirect_strips_credentials(self):
        request = urllib.request.Request("https://api.github.com/fixture", headers={
            "Authorization": "Bearer fixture", "Cookie": "fixture", "Proxy-Authorization": "fixture"})
        redirected = inputs.StripRedirectAuthorization().redirect_request(
            request, None, 302, "Found", {}, "https://storage.example/fixture")
        self.assertTrue(all(key.lower() not in {"authorization", "cookie", "proxy-authorization"}
                            for key, _ in redirected.header_items()))
        with self.assertRaises(checkpoint.CheckpointError):
            inputs.StripRedirectAuthorization().redirect_request(
                request, None, 302, "Found", {}, "http://storage.example/fixture")

    def test_unsafe_zip_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            for member in ("../escaped", "/absolute", "C:/drive", "dir\\other"):
                with self.subTest(member=member):
                    path = Path(directory) / "fixture.zip"
                    with zipfile.ZipFile(path, "w") as archive:
                        archive.writestr(member, b"unused")
                    with zipfile.ZipFile(path) as archive, self.assertRaises(checkpoint.CheckpointError):
                        inputs.check_zip_members(archive)

    def test_missing_protected_source_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory, self.assertRaises(checkpoint.CheckpointError):
            inputs.verify_sources(Path(directory))

    def test_input_receipt_is_explicitly_unaccepted(self):
        receipt = inputs.expected_receipt()
        self.assertFalse(receipt["accepted"])
        self.assertFalse(receipt["acceptedTheoremClaim"])
        self.assertFalse(receipt["oldAcceptanceReceiptsUsed"])
        self.assertTrue(receipt["currentSourceAndObjectValidationStillRequired"])


class InheritanceTests(unittest.TestCase):
    def setUp(self):
        class Original:
            def run(self):
                pass

            def replay(self, root):
                pass

            def owner(self, name):
                pass

            def smoke(self):
                pass

            def compile(self, name, entry):
                self.called.append(name)
                self.records[name] = {"objects": {}}

        self.original = Original
        self.derived = continue_application.continuation_class(SimpleNamespace(SpectralBuild=Original))

    def test_all_acceptance_methods_are_inherited_unchanged(self):
        for name in ("run", "replay", "owner", "smoke"):
            self.assertIs(getattr(self.derived, name), getattr(self.original, name))
            self.assertNotIn(name, self.derived.__dict__)

    def test_only_verified_restored_modules_skip_compilation(self):
        obj = object.__new__(self.derived)
        obj._restored_once = True
        obj._restored_names = frozenset({"Cached"})
        obj.records = {"Cached": {"restoreVerified": True}}
        obj.called = []
        obj.compile("Cached", {})
        self.assertEqual(obj.called, [])
        obj.records["Cached"]["restoreVerified"] = False
        with self.assertRaises(checkpoint.CheckpointError):
            obj.compile("Cached", {})

    def test_uncached_modules_use_original_compile(self):
        with tempfile.TemporaryDirectory() as directory:
            obj = object.__new__(self.derived)
            obj._restored_once = True
            obj._restored_names = frozenset()
            obj.records, obj.called = {}, []
            obj.objects = Path(directory)
            obj.state = lambda status: None
            (obj.objects / "New.ir").write_bytes(b"fixture IR, never executed")
            obj.compile("New", {})
            self.assertEqual(obj.called, ["New"])
            self.assertTrue(obj.records["New"]["compiledInCurrentRun"])
            self.assertEqual(obj.records["New"]["objects"]["New.ir"],
                             checkpoint.digest(obj.objects / "New.ir"))

    def test_compile_before_restore_is_rejected(self):
        obj = object.__new__(self.derived)
        obj._restored_once = False
        with self.assertRaises(checkpoint.CheckpointError):
            obj.compile("Unvalidated", {})


if __name__ == "__main__":
    unittest.main()
