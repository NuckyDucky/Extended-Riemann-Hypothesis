"""Pure-Python integrity tests. Fake object bytes are never executed by Lean."""

import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE if (BASE / "checkpoint.py").is_file() else BASE / "source"))
import checkpoint
import fetch_checkpoint


class CheckpointTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="theta-checkpoint-test-")
        self.base = Path(self.tmp.name)
        self.source = self.base / "source"
        self.source.mkdir()
        self.objects = self.base / "restored"
        self.context = {key: "pinned-" + key for key in checkpoint.PIN_FIELDS}
        self.context["auditBranchCommit"] = "a" * 40
        self.provenance = {"artifact_id": 123, "head_sha": "a" * 40}
        self.plan, self.records, self.payload = {}, {}, {}
        for name, imports, kind in (("A", ["Mathlib"], "registered"),
                                    ("B", ["A"], "registered"),
                                    ("Target", ["B"], "new-adapter")):
            path = self.source / (name + ".lean")
            path.write_text("\n".join("import " + item for item in imports) + "\n")
            entry = {"source": path, "root": self.source, "kind": kind, "args": ["-DautoImplicit=false"]}
            self.plan[name] = entry
            args = checkpoint.compiler_arguments(name, entry, self.objects, 11000)
            old_args = [arg.replace(str(self.source), "/old/source").replace(str(self.objects), "/old/objects") for arg in args]
            data = ("completed object " + name).encode()
            relative = name + ".olean"
            self.records[name] = {"source": "/old/source/" + name + ".lean",
                                  "sourceSha256": checkpoint.digest(path), "kind": kind,
                                  "imports": imports, "compilerArguments": old_args,
                                  "seconds": 2.0, "objects": {relative: checkpoint.sha256(data).hexdigest()}}
            self.payload[relative] = data
        self.records["Target"]["replayLogSha256"] = "old-target-receipt-is-not-a-new-verdict"
        self.payload["A.ir"] = b"authenticated legacy IR"
        self.payload["A.ir.sig"] = b"authenticated legacy IR signature"
        self.payload["Interrupted.olean"] = b"unrecorded interrupted output"

    def tearDown(self):
        self.tmp.cleanup()

    @staticmethod
    def imports(path):
        return [line.split()[1] for line in path.read_text().splitlines() if line.startswith("import ")]

    def archive(self):
        path = self.base / "checkpoint.zip"
        with zipfile.ZipFile(path, "w") as z:
            z.writestr("theta-evidence/manifest.json", json.dumps(self.context))
            z.writestr("theta-evidence/build-records.json", json.dumps(self.records))
            z.writestr("theta-evidence/stage-acceptance/Old.json", '{"accepted":true}')
            for name, data in self.payload.items():
                z.writestr("theta-objects/" + name, data)
        return path

    def restore(self, path=None, expected_context=None, expected_sha=None):
        path = path or self.archive()
        return checkpoint.restore(path, expected_sha or checkpoint.digest(path), self.provenance,
                                  self.plan, expected_context or self.context, self.objects,
                                  11000, self.imports)

    def test_valid_cache_excludes_targets_and_interrupted_outputs(self):
        records, report = self.restore()
        self.assertEqual(set(records), {"A", "B"})
        self.assertFalse((self.objects / "Target.olean").exists())
        self.assertFalse((self.objects / "Interrupted.olean").exists())
        self.assertFalse(report["oldAcceptanceReceiptsUsed"])
        self.assertFalse(report["newAdapterObjectsRestored"])
        self.assertTrue((self.objects / "A.ir").is_file())
        self.assertIn("A.ir", records["A"]["objects"])
        self.assertFalse(records["A"]["compiledInCurrentRun"])

    def test_outer_zip_hash_rejected(self):
        with self.assertRaisesRegex(checkpoint.CheckpointError, "ZIP digest"):
            self.restore(expected_sha="0" * 64)

    def test_wrong_source_pin_rejected(self):
        other = dict(self.context, auditedCommit="wrong-pin")
        with self.assertRaisesRegex(checkpoint.CheckpointError, "configuration mismatch: auditedCommit"):
            self.restore(expected_context=other)

    def test_wrong_compiler_rejected(self):
        other = dict(self.context, lean="wrong-compiler")
        with self.assertRaisesRegex(checkpoint.CheckpointError, "configuration mismatch: lean"):
            self.restore(expected_context=other)

    def test_source_bytes_rejected(self):
        (self.source / "A.lean").write_text("import Mathlib\n-- changed source\n")
        with self.assertRaisesRegex(checkpoint.CheckpointError, "Source hash mismatch"):
            self.restore()

    def test_compiler_option_change_rejected(self):
        self.records["A"]["compilerArguments"][0] = "-DautoImplicit=true"
        with self.assertRaisesRegex(checkpoint.CheckpointError, "Compiler option mismatch"):
            self.restore()

    def test_object_bytes_rejected_even_with_valid_outer_hash(self):
        self.payload["A.olean"] = b"changed object"
        with self.assertRaisesRegex(checkpoint.CheckpointError, "Object hash mismatch"):
            self.restore()

    def test_import_list_change_rejected(self):
        self.records["B"]["imports"] = ["Mathlib"]
        with self.assertRaisesRegex(checkpoint.CheckpointError, "Import list mismatch"):
            self.restore()

    def test_incomplete_transitive_cache_is_not_installed(self):
        del self.records["A"]
        records, report = self.restore()
        self.assertEqual(records, {})
        self.assertIn("incomplete restored dependency closure", report["excludedRecords"]["B"])
        self.assertFalse((self.objects / "B.olean").exists())

    def test_new_bundle_round_trip_preserves_ir_and_excludes_unrecorded_outputs(self):
        records, _ = self.restore()
        evidence = self.base / "evidence"
        evidence.mkdir()
        (evidence / "manifest.json").write_text(json.dumps(self.context))
        (evidence / "build-records.json").write_text(json.dumps(records))
        (self.objects / "Interrupted.olean").write_bytes(b"not completed")
        packed = self.base / "packed.zip"
        result = checkpoint.pack(evidence, self.objects, packed)
        self.assertFalse(result["acceptedTheoremClaim"])
        with zipfile.ZipFile(packed) as z:
            self.assertNotIn("objects/Interrupted.olean", z.namelist())
            self.assertNotIn("accepted.json", z.namelist())
        restored, _ = checkpoint.restore(packed, result["archiveSha256"], self.provenance,
                                        self.plan, self.context, self.base / "second-objects",
                                        11000, self.imports)
        self.assertEqual(set(restored), {"A", "B"})
        self.assertIn("A.ir.sig", restored["A"]["objects"])

    def test_newer_checkpoint_does_not_require_expired_bootstrap(self):
        artifact = {"id": 456, "name": fetch_checkpoint.PREFIX + "new", "expired": False,
                    "created_at": "2026-12-07T00:00:00Z",
                    "workflow_run": {"id": 789, "head_sha": "b" * 40, "head_branch": "branch"}}
        run = {"id": 789, "status": "completed", "path": fetch_checkpoint.WORKFLOW_PATH,
               "head_sha": "b" * 40, "head_branch": "branch", "event": "push",
               "head_repository": {"full_name": "owner/repo"}}
        def fake_api(path):
            if path.endswith("artifacts?per_page=100&page=1"):
                return {"artifacts": [artifact]}
            if path.endswith("runs/789"):
                return run
            self.fail("Unexpected API query, including expired bootstrap: " + path)
        for prefix in fetch_checkpoint.PREFIXES:
            with self.subTest(prefix=prefix):
                artifact["name"] = prefix + "new"
                with patch.object(fetch_checkpoint, "api", side_effect=fake_api):
                    found, _ = fetch_checkpoint.choose("owner/repo", "branch")
                self.assertEqual(found["id"], 456)

    def test_fork_and_pull_request_artifacts_rejected(self):
        artifact = {"id": 456, "name": fetch_checkpoint.PREFIX + "new", "expired": False,
                    "created_at": "2026-12-07T00:00:00Z",
                    "workflow_run": {"id": 789, "head_sha": "b" * 40, "head_branch": "branch"}}
        trusted = {"id": 789, "status": "completed", "path": fetch_checkpoint.WORKFLOW_PATH,
                   "head_sha": "b" * 40, "head_branch": "branch", "event": "push",
                   "head_repository": {"full_name": "owner/repo"}}
        for changes, message in (({"head_repository": {"full_name": "fork/repo"}}, "head repository"),
                                 ({"event": "pull_request"}, "workflow event"),
                                 ({"head_branch": "another-branch"}, "another branch"),
                                 ({"path": ".github/workflows/another.yml"}, "different workflow")):
            with self.subTest(changes=changes):
                run = {**trusted, **changes}
                def fake_api(path):
                    if path.endswith("artifacts?per_page=100&page=1"):
                        return {"artifacts": [artifact]}
                    if path.endswith("runs/789"):
                        return run
                    self.fail("Unexpected API query: " + path)
                with patch.object(fetch_checkpoint, "api", side_effect=fake_api):
                    with self.assertRaisesRegex(checkpoint.CheckpointError, message):
                        fetch_checkpoint.choose("owner/repo", "branch")


if __name__ == "__main__":
    unittest.main()
