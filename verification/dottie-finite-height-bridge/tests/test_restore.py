"""Synthetic negative controls for cache authentication; no Lean claims."""

import copy
import importlib.util
import io
from pathlib import Path
import tempfile
import unittest
import zipfile

MODULE_PATH = Path(__file__).resolve().parents[1] / "run_bridge.py"
SPEC = importlib.util.spec_from_file_location("dottie_bridge", MODULE_PATH)
BRIDGE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BRIDGE)


class RestoreTests(unittest.TestCase):
    def origin(self):
        artifact = {
            "id": BRIDGE.ARTIFACT_ID, "name": BRIDGE.ARTIFACT_NAME, "expired": False,
            "size_in_bytes": BRIDGE.ARCHIVE_BYTES, "digest": "sha256:" + BRIDGE.ARCHIVE_SHA256,
            "workflow_run": {
                "id": BRIDGE.ORIGIN_RUN, "head_sha": BRIDGE.ORIGIN_COMMIT,
                "head_branch": BRIDGE.ORIGIN_BRANCH, "repository_id": BRIDGE.REPOSITORY_ID,
                "head_repository_id": BRIDGE.REPOSITORY_ID,
            },
        }
        repository = {"id": BRIDGE.REPOSITORY_ID, "full_name": BRIDGE.REPOSITORY}
        run = {
            "id": BRIDGE.ORIGIN_RUN, "head_sha": BRIDGE.ORIGIN_COMMIT,
            "head_branch": BRIDGE.ORIGIN_BRANCH, "event": "push", "status": "completed",
            "path": ".github/workflows/dottie-certificate-reinforcement.yml", "conclusion": "failure",
            "repository": copy.deepcopy(repository), "head_repository": copy.deepcopy(repository),
        }
        return artifact, run

    def test_exact_origin(self):
        BRIDGE.validate_origin(*self.origin())

    def test_wrong_artifact_properties(self):
        for key, bad in (("id", 1), ("name", "unrelated"), ("expired", True),
                         ("size_in_bytes", 5), ("digest", "sha256:" + "0" * 64)):
            with self.subTest(key=key):
                a, r = self.origin()
                a[key] = bad
                with self.assertRaises(ValueError):
                    BRIDGE.validate_origin(a, r)

    def test_wrong_artifact_run_identity(self):
        for key in ("id", "head_sha", "head_branch", "repository_id", "head_repository_id"):
            with self.subTest(key=key):
                a, r = self.origin()
                a["workflow_run"][key] = "wrong"
                with self.assertRaises(ValueError):
                    BRIDGE.validate_origin(a, r)

    def test_wrong_workflow_identity(self):
        for key in ("id", "head_sha", "head_branch", "path", "event", "status", "conclusion"):
            with self.subTest(key=key):
                a, r = self.origin()
                r[key] = "wrong"
                with self.assertRaises(ValueError):
                    BRIDGE.validate_origin(a, r)

    def test_wrong_repository(self):
        for key in ("repository", "head_repository"):
            a, r = self.origin()
            r[key]["full_name"] = "someone/else"
            with self.assertRaises(ValueError):
                BRIDGE.validate_origin(a, r)

    def member(self, name, symlink=False):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as z:
            info = zipfile.ZipInfo(name)
            if symlink:
                info.external_attr = 0o120777 << 16
            z.writestr(info, b"fixture")
        data.seek(0)
        return zipfile.ZipFile(data)

    def test_safe_member(self):
        with self.member("reinforcement-objects/Fixture.olean") as z:
            self.assertIn("reinforcement-objects/Fixture.olean", BRIDGE.checked_members(z))

    def test_unsafe_members(self):
        for name in ("../escape", "/absolute", "x/../../escape", "x\\escape", "x/./y", "x//y"):
            with self.subTest(name=name), self.member(name) as z:
                with self.assertRaises(ValueError):
                    BRIDGE.checked_members(z)

    def test_symlink(self):
        with self.member("link", symlink=True) as z:
            with self.assertRaises(ValueError):
                BRIDGE.checked_members(z)

    def test_duplicate_members(self):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as z:
            z.writestr("duplicate", b"one")
            with self.assertWarns(UserWarning):
                z.writestr("duplicate", b"two")
        data.seek(0)
        with zipfile.ZipFile(data) as z:
            with self.assertRaises(ValueError):
                BRIDGE.checked_members(z)

    def test_semantic_options(self):
        args = ["-DmaxRecDepth=4000", "-j1", "-M11000", "--tstack=65536",
                "--root=/old/source", "-o", "/old/output.olean", "/old/source.lean"]
        self.assertEqual(BRIDGE.semantic_options(args), ["-DmaxRecDepth=4000", "--tstack=65536"])

    def test_malformed_invocation(self):
        with self.assertRaises(ValueError):
            BRIDGE.semantic_options(["--root=/source", "/output.olean", "/source.lean"])

    def test_source_import_kind_and_option_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "Fixture.lean"
            source.write_text("import Mathlib\n", encoding="utf-8")
            entry = {"source": source, "args": [], "kind": "registered"}
            record = {
                "sourceSha256": BRIDGE.digest(source), "kind": "registered", "imports": ["Mathlib"],
                "compilerArguments": ["-j1", "-M1000", "--tstack=65536", "--root=/old", "-o", "x.olean", "x.lean"],
            }
            self.assertTrue(BRIDGE.matching_record(record, entry, ["Mathlib"]))
            for key, bad in (("sourceSha256", "0" * 64), ("kind", "foreign"),
                             ("imports", ["Unrelated"]), ("compilerArguments", ["-Dfoo=true", *record["compilerArguments"]])):
                changed = dict(record, **{key: bad})
                self.assertFalse(BRIDGE.matching_record(changed, entry, ["Mathlib"]))

    def test_missing_dependency_propagates(self):
        records = {"A": {"imports": ["B"]}, "B": {"imports": ["C"]}, "C": {"imports": []}}
        self.assertEqual(BRIDGE.dependency_closed({"A", "B"}, set(records), records), set())

    def test_complete_dependency_chain(self):
        records = {"A": {"imports": ["B", "Mathlib"]}, "B": {"imports": []}}
        self.assertEqual(BRIDGE.dependency_closed(set(records), set(records), records), set(records))


if __name__ == "__main__":
    unittest.main()
