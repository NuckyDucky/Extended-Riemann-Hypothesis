"""Protocol rejection fixtures; no Lean process, project cache, or candidate download."""

import copy
from hashlib import sha256
import importlib.util
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1]
REPO = HERE.parents[1]
spec = importlib.util.spec_from_file_location("hu_provider_tested", HERE / "provider.py")
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)
E = P.E


def gate_log(anchors=2):
    lines = []
    for _ in range(2):
        lines += ["HU_NATIVE_HELPER_AGREEMENT " + x for x in E.HELPERS]
        lines += ["HU_NATIVE_HELPER_PROOF_AGREEMENT " + x for x in sorted(E.AUXILIARIES)]
        lines += ["HU_NATIVE_COEFF_PROOF_AGREEMENT " + x for x in sorted(E.COEFFICIENT_PROOFS)]
    for _ in range(anchors):
        lines += ["HU_NATIVE_INSTANCE_ANCHOR " + x for x in E.ANCHORS]
        lines += ["HU_NATIVE_EXACT_COMPLETION_HOMOMORPHISM " + E.ANCHORS[-1]]
    return "\n".join(lines) + "\n"


def metadata():
    fixed = E.pins()
    record = fixed["inputs"]["adapter"]
    artifact = {"id": record["artifactId"], "name": record["artifactName"], "expired": False,
        "size_in_bytes": record["bytes"], "digest": "sha256:" + record["sha256"],
        "workflow_run": {"id": record["runId"], "head_sha": record["sourceCommit"],
            "head_branch": fixed["branch"], "repository_id": fixed["repositoryId"],
            "head_repository_id": fixed["repositoryId"]}}
    run = {"id": record["runId"], "run_attempt": 1, "head_sha": record["sourceCommit"],
        "head_branch": fixed["branch"], "event": "push", "path": record["workflow"],
        "status": "completed", "conclusion": "success", "repository": {"id": fixed["repositoryId"]},
        "head_repository": {"id": fixed["repositoryId"]}}
    job = {"id": record["jobId"], "run_id": record["runId"], "run_attempt": 1,
        "head_sha": record["sourceCommit"], "name": record["jobName"],
        "status": "completed", "conclusion": "success"}
    return record, artifact, run, job


def fresh_fixture():
    names = [E.ADAPTER_MODULE + "." + short for short in (
        "hasFDerivAtFilter_iff", "hasFDerivWithinAt_iff", "differentiableWithinAt_iff", "differentiableOn_iff", "nativeHecke")]
    dependencies = [["HuArchived.hasFDerivAtFilter_iff_isLittleO", "hasFDerivAtFilter_iff_isLittleO"],
        [names[0]], [names[1]], [names[2]], [E.ROOT, names[3]], [E.WRAPPER]]
    rows = []
    for name, constants in zip([*names, E.ENTRY], dependencies):
        is_entry = name == E.ENTRY
        rows.append({"name": name, "owner": E.ENTRY_MODULE if is_entry else E.ADAPTER_MODULE,
            "standardAxiomsOnly": True, "axioms": sorted(E.STANDARD), "proofConstants": constants,
            "typeExpr": "recorded type: " + name, "proofExpr": "recorded proof: " + name,
            "canonicalEntry": is_entry, "nativeWrapper": name == E.WRAPPER,
            "proofIsDirectWrapperConstant": is_entry,
            "exactNativeComparison": dict(E.EXACT_MATCH) if is_entry or name == E.WRAPPER else None})
    report = {"schema": "hu-compatible-provider-audit-v1", "accepted": False, "providerIssued": False,
        "nativeEntryAuditCompleted": True, "freshOriginalWitnessChecksPerformed": False,
        "originalMismatchRechecked": False, "independentEntryReplayPerformed": False,
        "expectedStatementName": E.STATEMENT, "targets": [*names, E.ENTRY], "resolvedObjectFamilies": E.FAMILIES}
    carried = {"theoremExpressionSha256": {
        row["name"]: {field: E.text_hash(row[field]) for field in ("typeExpr", "proofExpr")} for row in rows[:-1]}}
    return report, rows, {"originalRootProofExpr": "fixture original proof"}, carried, \
        SimpleNamespace(validate_roots=lambda _: None), SimpleNamespace(TARGETS=names)


class Rejections(unittest.TestCase):
    def test_complete_helper_anchor_scope(self):
        E.gate_lines(gate_log(), 2)

    def test_omitted_fifth_auxiliary(self):
        text = gate_log().replace("HU_NATIVE_HELPER_PROOF_AGREEMENT HeckeSevenEighths.primeValue._proof_1\n", "")
        with self.assertRaises(ValueError):
            E.gate_lines(text, 2)

    def test_omitted_fourth_anchor(self):
        text = gate_log().replace("HU_NATIVE_INSTANCE_ANCHOR " + E.ANCHORS[-1] + "\n", "")
        with self.assertRaises(ValueError):
            E.gate_lines(text, 2)

    def test_missing_completion_homomorphism(self):
        text = gate_log().replace("HU_NATIVE_EXACT_COMPLETION_HOMOMORPHISM " + E.ANCHORS[-1] + "\n", "")
        with self.assertRaises(ValueError):
            E.gate_lines(text, 2)

    def test_lost_after_replay_helper_check(self):
        text = gate_log().replace("HU_NATIVE_HELPER_AGREEMENT " + E.HELPERS[0] + "\n", "", 1)
        with self.assertRaises(ValueError):
            E.gate_lines(text, 2)

    def test_fake_old_native_success_marker(self):
        with self.assertRaises(ValueError):
            E.gate_lines(gate_log() + "HU_NATIVE_EXACT_TYPE " + E.ROOT + " " + E.STATEMENT + "\n", 2)

    def test_original_mismatch_cannot_be_reclassified(self):
        result = {"accepted": False, "providerIssued": False, "phase": "candidate-inspection",
            "exitCode": 1, "timedOut": False, "passed": False, "exactTargetAndAxiomInspectionPassed": False,
            "exactComparison": {"status": "mismatch", "comparisonCompleted": True, "matches": False,
                "accepted": False, "transportedTheorem": E.ROOT, "expectedStatementName": E.STATEMENT}}
        E.validate_mismatch(result)
        result["exactComparison"]["matches"] = True
        with self.assertRaises(ValueError):
            E.validate_mismatch(result)

    def test_exact_input_metadata(self):
        E.check_metadata(*metadata())

    def test_wrong_artifact_source(self):
        data = metadata()
        data[1]["workflow_run"]["head_sha"] = "0" * 40
        with self.assertRaises(ValueError):
            E.check_metadata(*data)

    def test_expired_input_artifact(self):
        data = metadata()
        data[1]["expired"] = True
        with self.assertRaises(ValueError):
            E.check_metadata(*data)

    def test_wrong_exact_job(self):
        data = metadata()
        data[3]["id"] += 1
        with self.assertRaises(ValueError):
            E.check_metadata(*data)

    def test_altered_retained_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "record.json").write_text("original")
            expected = {"record.json": E.digest(directory / "record.json")}
            E.verify_directory(directory, expected)
            (directory / "record.json").write_text("changed")
            with self.assertRaises(ValueError):
                E.verify_directory(directory, expected)

    def test_missing_sidecar(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, target = Path(tmp) / "in", Path(tmp) / "out"
            source.mkdir(); target.mkdir()
            (source / "Example.olean").write_bytes(b"object")
            expected = {"Example.olean": E.digest(source / "Example.olean"), "Example.olean.private": "a" * 64}
            with self.assertRaises(ValueError):
                P.stage_family(source, target, "Example", expected)

    def test_changed_object_hash(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, target = Path(tmp) / "in", Path(tmp) / "out"
            source.mkdir(); target.mkdir()
            (source / "Example.olean").write_bytes(b"object")
            with self.assertRaises(ValueError):
                P.stage_family(source, target, "Example", {"Example.olean": "0" * 64})

    def test_unexplained_module_family(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for name in [*E.FAMILIES, "HuTransportedProof"]:
                (directory / (name + ".olean")).write_bytes(b"object")
            with self.assertRaises(ValueError):
                P.object_manifest(directory)

    def check_fresh(self, fixture):
        with patch.object(E, "ROOT_PROOF_SHA256", sha256(b"fixture original proof").hexdigest()):
            P.validate_fresh_audit(*fixture)

    def test_complete_fresh_entry_scope(self):
        self.check_fresh(fresh_fixture())

    def test_changed_native_statement(self):
        fixture = fresh_fixture()
        fixture[0]["expectedStatementName"] = "True"
        with self.assertRaises(ValueError):
            self.check_fresh(fixture)

    def test_native_comparison_error_is_not_match(self):
        fixture = fresh_fixture()
        fixture[1][-1]["exactNativeComparison"] = {"status": "kernel-comparison-error", "comparisonCompleted": False, "matches": None}
        with self.assertRaises(ValueError):
            self.check_fresh(fixture)

    def test_added_axiom(self):
        fixture = fresh_fixture()
        fixture[1][-1]["axioms"].append("sorryAx")
        with self.assertRaises(ValueError):
            self.check_fresh(fixture)

    def test_entry_lost_direct_wrapper(self):
        fixture = fresh_fixture()
        fixture[1][-1]["proofConstants"] = [E.ROOT]
        with self.assertRaises(ValueError):
            self.check_fresh(fixture)

    def test_changed_checked_adapter_proof(self):
        fixture = fresh_fixture()
        fixture[1][0]["proofExpr"] = "different proof"
        with self.assertRaises(ValueError):
            self.check_fresh(fixture)

    def test_capsule_is_not_fresh_original_witness(self):
        fixture = fresh_fixture()
        fixture[0]["freshOriginalWitnessChecksPerformed"] = True
        with self.assertRaises(ValueError):
            self.check_fresh(fixture)

    def test_named_entry_replay_required(self):
        execution = {"exitCode": 0, "timedOut": False}
        P.validate_replay(execution, "KERNEL_REPLAY " + E.ENTRY_MODULE + "\n")
        for text in ["", "KERNEL_REPLAY HuTransportedProof\n", ("KERNEL_REPLAY " + E.ENTRY_MODULE + "\n") * 2]:
            with self.assertRaises(ValueError):
                P.validate_replay(execution, text)

    def test_partial_entry_replay_cannot_issue(self):
        with self.assertRaises(ValueError):
            P.validate_replay({"exitCode": 137, "timedOut": False}, "KERNEL_REPLAY " + E.ENTRY_MODULE + "\n")

    def test_lost_constructor_source_guard(self):
        # Test the current, SHA-pinned constructor guard directly. The full
        # historical candidate authenticator intentionally rejects the
        # changed current Lake configuration and is exercised in its own
        # source-bound replay workflow, not by this isolated rejection case.
        relative = "verification/hu-memory-repair/prepare_control.py"
        guarded = REPO / relative
        self.assertEqual(E.digest(guarded), E.PROTECTED[relative])
        materializer = E.load("hu_pinned_constructor_guard_test", guarded)
        original = (REPO / "verification/hu-native/HuNativeReplay.lean").read_text()
        revised = (REPO / "verification/hu-memory-repair/HuNativeReplay.lean").read_text()
        materializer.check_source_guards(original, revised)
        changed = revised.replace("compatibleConstructors env archive familyNames", "true", 1)
        self.assertNotEqual(changed, revised)
        with self.assertRaises(ValueError):
            materializer.check_source_guards(original, changed)


if __name__ == "__main__":
    unittest.main()
