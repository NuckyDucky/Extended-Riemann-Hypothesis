"""Static/interface controls for the new proof-bearing Dottie supplier runner.

These test inputs and rejection boundaries; only hosted Lean compilation,
transitive axiom inspection and fresh kernel replay can accept the supplier.
"""
from __future__ import annotations

import io
from pathlib import Path
import subprocess
import sys
import unittest
import zipfile

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import consumer_preflight as gate
import fetch_provider
import run_supplier


def artifact_fixture():
    return {
        "id": fetch_provider.ARTIFACT_ID,
        "name": fetch_provider.ARTIFACT_NAME, "expired": False,
        "size_in_bytes": fetch_provider.ARTIFACT_BYTES,
        "digest": "sha256:" + fetch_provider.ARTIFACT_SHA256,
        "workflow_run": {"id": gate.HOSTED_RUN, "head_sha": gate.PROVIDER_SOURCE,
                         "head_branch": fetch_provider.BRANCH,
                         "repository_id": fetch_provider.REPOSITORY_ID,
                         "head_repository_id": fetch_provider.REPOSITORY_ID},
    }


def run_fixture():
    return {"id": gate.HOSTED_RUN, "run_attempt": 1,
            "head_sha": gate.PROVIDER_SOURCE,
            "head_branch": fetch_provider.BRANCH, "event": "push",
            "path": fetch_provider.WORKFLOW, "status": "completed",
            "conclusion": "success",
            "repository": {"id": fetch_provider.REPOSITORY_ID},
            "head_repository": {"id": fetch_provider.REPOSITORY_ID}}


def job_fixture():
    return {"id": fetch_provider.JOB_ID, "run_id": gate.HOSTED_RUN,
            "run_attempt": 1, "head_sha": gate.PROVIDER_SOURCE,
            "name": "Issue exact Hu compatibility provider",
            "status": "completed", "conclusion": "success"}


class SourceAndProviderBoundary(unittest.TestCase):
    def test_exact_hosted_identity_is_required(self):
        fetch_provider.verify_metadata(artifact_fixture(), run_fixture(), job_fixture())

    def test_wrong_artifact_or_forged_success_is_rejected(self):
        for key, value in (("id", 0), ("digest", "sha256:" + "0" * 64),
                           ("expired", True), ("size_in_bytes", 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                bad = artifact_fixture()
                bad[key] = value
                fetch_provider.verify_metadata(bad, run_fixture(), job_fixture())
        for key, value in (("conclusion", "failure"), ("head_sha", "x" * 40),
                           ("run_attempt", 2), ("event", "workflow_dispatch")):
            with self.subTest(run_key=key), self.assertRaises(ValueError):
                bad = run_fixture()
                bad[key] = value
                fetch_provider.verify_metadata(artifact_fixture(), bad, job_fixture())
        with self.assertRaises(ValueError):
            bad = job_fixture()
            bad["conclusion"] = "failure"
            fetch_provider.verify_metadata(artifact_fixture(), run_fixture(), bad)

    def test_archive_member_inventory_rejects_extra_or_missing(self):
        memory = io.BytesIO()
        with zipfile.ZipFile(memory, "w") as z:
            for name in sorted(fetch_provider.KNOWN_MEMBERS):
                z.writestr(name, b"test file")
        memory.seek(0)
        with zipfile.ZipFile(memory) as z:
            fetch_provider.check_members(z)
        for name in ("extra.olean", "../outside.json", "objects/HuTransportedProof.olean"):
            memory = io.BytesIO()
            with zipfile.ZipFile(memory, "w") as z:
                for known in sorted(fetch_provider.KNOWN_MEMBERS):
                    z.writestr(known, b"test file")
                z.writestr(name, b"unexpected")
            memory.seek(0)
            with self.subTest(member=name), self.assertRaises(ValueError):
                with zipfile.ZipFile(memory) as z:
                    fetch_provider.check_members(z)

    def test_exact_proof_chain_is_selected(self):
        self.assertEqual(run_supplier.HEC, "HeckeSevenEighths.heckeL_zeroFree")
        self.assertIn("FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths",
                      run_supplier.TRANSFER_TARGETS)
        self.assertIn("FieldTarget.discriminant23_character_ne_zero_above_seven_eighths",
                      run_supplier.RIGHT_EDGE_TARGETS)
        src = (HERE.parents[1] / "validation/dottie-score/dedekind-mixed-theta/"
               "HeckeSevenEighthsTransfer.lean")
        target = HERE.parents[1] / ("verification/dottie-certificate-reinforcement/"
                                  "scoped-count31/DedekindDiscriminant23SevenEighths.lean")
        self.assertIn("import HeckeSevenEighthsSolution", src.read_text())
        self.assertIn("HeckeSevenEighths.heckeL_zeroFree K 1", src.read_text())
        self.assertIn("import DedekindSevenEighthsCoverage", target.read_text())
        self.assertIn("mixedThetaContinuation_ne_zero_above_seven_eighths L23",
                      target.read_text())

    def test_narrow_right_match_retains_exact_original_proof_bytes(self):
        base = HERE.parents[1]
        original = (base / "validation/dottie-score/dedekind-mixed-theta/"
                    "RayHeckeRightBand.lean")
        # The original theorem remains byte-identical to the pinned project
        # source; this cannot pass after changing either the theorem or the
        # source location used to derive the narrowed import.
        blob = subprocess.check_output(
            ["git", "hash-object", "--no-filters", "--", str(original)],
            text=True, cwd=base).strip()
        self.assertEqual(blob, "85e5b508219c9ea4951ec9d35f50dc118d319569")
        original_bytes = original.read_bytes()
        start = b"/-- A finite pole set on the line"
        end = b"/-- Nonvanishing for all Dedekind continuations"
        self.assertEqual(original_bytes.count(start), 1)
        self.assertEqual(original_bytes.count(end), 1)
        proof = original_bytes.split(start, 1)[1].split(end, 1)[0]
        self.assertIn(b"theorem eq_mixedThetaContinuation_of_right_match", proof)
        expected = (
            b"import DedekindMixedTheta\\n\\nnamespace FieldTarget\\n\\n"
            b"open ArtinPrimitiveRootsConjecture Complex Set\\n"
            b"open DedekindZetaZeroFree\\nopen scoped NumberField\\n\\n"
            + start + proof +
            b"#check @eq_mixedThetaContinuation_of_right_match\\n"
            b"#print axioms eq_mixedThetaContinuation_of_right_match\\n\\n"
            b"end FieldTarget\\n"
        )
        candidate = HERE / "source/HuDottieRightMatch.lean"
        self.assertEqual(candidate.read_bytes(), expected)
        self.assertEqual(expected.count(b"theorem eq_mixedThetaContinuation_of_right_match"), 1)
        self.assertNotIn(b"import RayHeckeRightBand", expected)
        self.assertNotIn(b"\\nsorry", expected)
        self.assertNotIn(b"\\nadmit", expected)

    def test_old_native_hu_is_not_used_as_source_owner(self):
        src = (HERE / "run_supplier.py").read_text()
        self.assertIn("def prepare_hu(self)", src)
        self.assertIn("candidate_verifier.verify_bundle", src)
        self.assertIn("gate.validate(provider, manifest", src)
        self.assertIn("self.replay(module)", src)
        self.assertNotIn("run-native-provider.sh", src)
        self.assertNotIn("HuTransportedProof.olean", src)
        self.assertIn('"fullDottieAccepted": False', src)


if __name__ == "__main__":
    unittest.main()
