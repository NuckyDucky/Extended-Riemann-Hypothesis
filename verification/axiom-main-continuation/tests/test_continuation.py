"""Synthetic rejection fixtures for continuation provenance and result joining.

These tests do not execute Lean and are not mathematical evidence.
"""

from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import candidate_inputs as inputs
import continue_candidate as continuation


def source_metadata():
    artifact = {"id": inputs.ARTIFACT_ID, "name": inputs.ARTIFACT_NAME,
                "expired": False, "size_in_bytes": inputs.ARTIFACT_BYTES,
                "digest": "sha256:" + inputs.ARTIFACT_SHA256,
                "workflow_run": {"id": inputs.RUN_ID, "head_sha": inputs.COMMIT,
                                 "head_branch": inputs.BRANCH,
                                 "repository_id": inputs.REPOSITORY_ID,
                                 "head_repository_id": inputs.REPOSITORY_ID}}
    run = {"id": inputs.RUN_ID, "run_attempt": 1, "head_sha": inputs.COMMIT,
           "head_branch": inputs.BRANCH, "event": "push", "path": inputs.WORKFLOW,
           "status": "completed", "conclusion": "failure",
           "repository": {"id": inputs.REPOSITORY_ID}, "head_repository": {"id": inputs.REPOSITORY_ID}}
    return artifact, run


def exact_comparison(target):
    return {"accepted": False, "providerIssued": False,
            "independentReplayCheckedByThisProcess": False, "target": target,
            "expectedStatement": continuation.STATEMENT, "standardAxiomsOnly": True,
            "kernelExactComparison": {"status": "match", "comparisonCompleted": True, "matches": True}}


def exact_axioms(target):
    return {"accepted": False, "providerIssued": False, "target": target,
            "standardAxiomsOnly": True, "axioms": sorted(continuation.STANDARD)}


def phase_results():
    common = {"schemaVersion": 1, "accepted": False, "providerIssued": False,
              "currentRun": "1001", "currentCommit": "e" * 40,
              "sourceRun": inputs.RUN_ID, "sourceCommit": inputs.COMMIT,
              "artifactId": inputs.ARTIFACT_ID, "artifactSha256": inputs.ARTIFACT_SHA256,
              "candidateSha256": inputs.CANDIDATE_SHA256, "sourceManifestSha256": inputs.MANIFEST_SHA256,
              "lean": inputs.VERSION, "mathlib": inputs.MATHLIB_COMMIT,
              "phasePassed": True}
    replay = dict(common, mode="replay", independentReplayCheckedByThisJob=True,
                  exactInterfaceCheckedByThisJob=False, independentCandidateReplayPassed=True,
                  exactReplayMarkerCount=1, replayExecution={"exitCode": 0, "timedOut": False})
    interface = dict(common, mode="interface", independentReplayCheckedByThisJob=False,
                     exactInterfaceCheckedByThisJob=True, targets={})
    for label, target in continuation.TARGETS.items():
        interface["targets"][label] = {"target": target, "passed": True,
                                       "execution": {"exitCode": 0, "timedOut": False},
                                       "comparison": exact_comparison(target),
                                       "axioms": exact_axioms(target), "exactTypeMarkerCount": 1}
    return [replay, interface]


class ProvenanceTests(unittest.TestCase):
    def test_exact_metadata(self):
        inputs.check_metadata(*source_metadata())

    def test_wrong_artifact_metadata_rejected(self):
        for key, value in [("id", 1), ("name", "other"), ("digest", "sha256:bad"),
                           ("expired", True), ("size_in_bytes", 1)]:
            with self.subTest(key=key):
                artifact, run = source_metadata()
                artifact[key] = value
                with self.assertRaises(ValueError): inputs.check_metadata(artifact, run)

    def test_wrong_source_identity_rejected(self):
        for key, value in [("head_sha", "0" * 40), ("head_repository_id", 1),
                           ("repository_id", 1), ("id", 1), ("head_branch", "other")]:
            with self.subTest(key=key):
                artifact, run = source_metadata()
                artifact["workflow_run"][key] = value
                with self.assertRaises(ValueError): inputs.check_metadata(artifact, run)

    def test_wrong_workflow_attempt_and_event_rejected(self):
        for key, value in [("run_attempt", 2), ("path", ".github/workflows/other.yml"),
                           ("event", "pull_request"), ("head_sha", "0" * 40),
                           ("status", "in_progress"), ("conclusion", "success")]:
            with self.subTest(key=key):
                artifact, run = source_metadata()
                run[key] = value
                with self.assertRaises(ValueError): inputs.check_metadata(artifact, run)

    def inspect_zip(self, names, symlink=False):
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w") as archive:
            for name in names:
                info = zipfile.ZipInfo(name)
                if symlink:
                    info.create_system = 3
                    info.external_attr = (stat.S_IFLNK | 0o777) << 16
                archive.writestr(info, "fixture")
        buffer.seek(0)
        with zipfile.ZipFile(buffer) as archive: inputs.check_zip_members(archive)

    def test_normal_zip(self):
        self.inspect_zip(["quarantine/fixture.json", "objects/fixture.olean"])

    def test_zip_paths_rejected(self):
        for name in ["../outside", "/absolute", "quarantine/../../outside", "a\\b", "C:/outside"]:
            with self.subTest(name=name), self.assertRaises(ValueError): self.inspect_zip([name])

    def test_zip_alias_duplicates_rejected(self):
        with self.assertRaises(ValueError): self.inspect_zip(["a/b", "a/./b"])

    def test_zip_symlink_rejected(self):
        with self.assertRaises(ValueError): self.inspect_zip(["link"], symlink=True)


class ResultTests(unittest.TestCase):
    def joined(self, results):
        return continuation.combine(results, "1001", "e" * 40)

    def test_success_remains_unaccepted_provider(self):
        result = self.joined(phase_results())
        self.assertTrue(result["continuationGatesPassed"])
        self.assertFalse(result["accepted"])
        self.assertFalse(result["providerIssued"])
        self.assertEqual(len(result["remainingProviderGates"]), 3)

    def test_missing_or_duplicate_phase_rejected(self):
        results = phase_results()
        for bad in [results[:1], [results[0], results[0]], []]:
            with self.assertRaises(ValueError): self.joined(bad)

    def test_candidate_identity_mismatch_rejected(self):
        for key in ["candidateSha256", "artifactSha256", "sourceManifestSha256", "currentCommit", "lean"]:
            results = phase_results()
            results[1][key] = "changed"
            with self.subTest(key=key), self.assertRaises(ValueError): self.joined(results)

    def test_scope_promotion_rejected(self):
        results = phase_results()
        results[1]["accepted"] = True
        with self.assertRaises(ValueError): self.joined(results)

    def test_replay_timeout_does_not_pass(self):
        results = phase_results()
        results[0]["replayExecution"] = {"exitCode": 124, "timedOut": True}
        self.assertFalse(self.joined(results)["continuationGatesPassed"])

    def test_false_or_error_comparison_does_not_pass(self):
        cases = [{"status": "mismatch", "comparisonCompleted": True, "matches": False},
                 {"status": "kernel-comparison-error", "comparisonCompleted": False,
                  "matches": None, "error": "fixture kernel resource exception"}]
        for comparison in cases:
            results = phase_results()
            results[1]["targets"]["main"]["comparison"]["kernelExactComparison"] = comparison
            with self.subTest(status=comparison["status"]):
                self.assertFalse(self.joined(results)["continuationGatesPassed"])

    def test_missing_extra_and_forbidden_axioms_rejected(self):
        for axioms in [["propext"], [*sorted(continuation.STANDARD), "sorryAx"], ["sorryAx", "propext", "Quot.sound"]]:
            results = phase_results()
            results[1]["targets"]["main"]["axioms"]["axioms"] = axioms
            self.assertFalse(self.joined(results)["continuationGatesPassed"])

    def test_marker_count_and_target_set_required(self):
        for count in [0, 2]:
            results = phase_results()
            results[1]["targets"]["main"]["exactTypeMarkerCount"] = count
            self.assertFalse(self.joined(results)["continuationGatesPassed"])
        results = phase_results()
        del results[1]["targets"]["quantitative"]
        self.assertFalse(self.joined(results)["continuationGatesPassed"])

    def test_scope_tags_required(self):
        results = phase_results()
        results[1]["independentReplayCheckedByThisJob"] = True
        with self.assertRaises(ValueError): self.joined(results)

    def test_summary_verifies_raw_logs(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            results = phase_results()
            for result in results:
                directory = root / "inputs" / result["mode"]
                directory.mkdir(parents=True)
                if result["mode"] == "replay":
                    log = directory / "independent-candidate-replay.log"
                    log.write_text(f"KERNEL_REPLAY {inputs.CANDIDATE}\n")
                    result["replayExecution"]["logSha256"] = inputs.digest(log)
                else:
                    for label, target in continuation.TARGETS.items():
                        record = result["targets"][label]
                        log = directory / f"interface-{label}.log"
                        log.write_text(f"AXIOM_CONTINUATION_EXACT_TYPE {target} {continuation.STATEMENT}\n")
                        record["execution"]["logSha256"] = inputs.digest(log)
                        inputs.write(directory / label / "comparison.json", record["comparison"])
                        inputs.write(directory / label / "axioms.json", record["axioms"])
                inputs.write(directory / "result.json", result)
            with patch.dict(os.environ, {"GITHUB_RUN_ID": "1001", "GITHUB_SHA": "e" * 40}), redirect_stdout(io.StringIO()):
                self.assertEqual(continuation.summarize(root / "inputs", root / "good"), 0)
                (root / "inputs/interface/interface-main.log").write_text("changed\n")
                self.assertEqual(continuation.summarize(root / "inputs", root / "bad"), 1)
            self.assertFalse(inputs.read(root / "bad/continuation-summary.json")["continuationGatesPassed"])


if __name__ == "__main__":
    unittest.main()
