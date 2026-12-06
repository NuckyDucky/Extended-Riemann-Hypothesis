import copy
import importlib.util
import io
import json
from pathlib import Path
import stat
import sys
import unittest
import zipfile

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import candidate_inputs as auth
import probe


def plan_fixture():
    declarations = []
    comparisons = []
    for slot in (5, 9):
        comparisons.append({"index": len(comparisons), "category": "actual-root-topology",
            "label": f"DifferentiableOn.argument[{slot}]", "levelParameters": [],
            "leftExpr": "synthetic topology", "rightExpr": "synthetic topology",
            "origin": {"extractedDirectlyFromRootTypes": True,
                "candidateHead": "HuArchived.DifferentiableOn", "nativeHead": "DifferentiableOn",
                "argumentCount": 12, "argumentIndex": slot}})
    for name in sorted(probe.REQUESTED):
        kind = "inductive" if name == "HasFDerivAtFilter" else "definition"
        for actual in (name, "HuArchived." + name):
            item = {"name": actual, "present": True, "kind": kind, "typeExpr": "synthetic type",
                    "valueExpr": None if kind == "inductive" else "synthetic body", "kindData": {},
                    "isUnsafe": False, "isPartial": False}
            if kind == "inductive":
                item["constructors"] = [actual + ".mk"]
                declarations.extend([
                    {"name": actual + ".mk", "present": True, "kind": "constructor"},
                    {"name": actual + ".rec", "present": True, "kind": "recursor", "recursorRules": []}])
            declarations.append(item)
        for category in (["declaration-type"] if kind == "inductive" else ["declaration-type", "definition-value"]):
            comparisons.append({"index": len(comparisons), "category": category, "label": name,
                "levelParameters": [], "leftExpr": "synthetic left", "rightExpr": "synthetic right",
                "origin": {"candidateDeclaration": "HuArchived." + name, "nativeDeclaration": name,
                           "candidateKind": kind, "nativeKind": kind}})
    return {"accepted": False, "providerIssued": False,
        "candidateAxiomReports": [{"name": probe.ROOT, "axioms": sorted(probe.STANDARD)}],
        "declarationInspection": {"requestedNames": sorted(probe.REQUESTED),
            "completeTransitiveGraphClaimed": False, "declarations": declarations, "omittedComparisons": []},
        "comparisons": comparisons}


def metadata_fixture():
    origin = {"id": auth.RUN_ID, "head_sha": auth.COMMIT, "head_branch": auth.BRANCH,
              "repository_id": auth.REPOSITORY_ID, "head_repository_id": auth.REPOSITORY_ID}
    artifact = {"id": auth.ARTIFACT_ID, "name": auth.ARTIFACT_NAME, "expired": False,
                "size_in_bytes": auth.ARTIFACT_BYTES, "digest": "sha256:" + auth.ARTIFACT_SHA256,
                "workflow_run": origin}
    run = {"id": auth.RUN_ID, "run_attempt": 1, "head_sha": auth.COMMIT, "head_branch": auth.BRANCH,
           "event": "push", "path": auth.WORKFLOW, "status": "completed", "conclusion": "failure",
           "repository": {"id": auth.REPOSITORY_ID}, "head_repository": {"id": auth.REPOSITORY_ID}}
    return artifact, run


class Authentication(unittest.TestCase):
    def test_exact_inspected_metadata(self):
        auth.check_metadata(*metadata_fixture())

    def test_wrong_commit_digest_run_and_expiry_rejected(self):
        for key, value in [("expired", True), ("digest", "sha256:wrong"), ("size_in_bytes", 1)]:
            a, r = metadata_fixture(); a[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError): auth.check_metadata(a, r)
        a, r = metadata_fixture(); r["head_sha"] = "changed"
        with self.assertRaises(ValueError): auth.check_metadata(a, r)
        a, r = metadata_fixture(); r["run_attempt"] = 2
        with self.assertRaises(ValueError): auth.check_metadata(a, r)

    def test_archive_escape_and_symlink_rejected(self):
        for name, mode in [("../escape", 0), ("/absolute", 0), ("symlink", stat.S_IFLNK | 0o777)]:
            data = io.BytesIO()
            with zipfile.ZipFile(data, "w") as z:
                i = zipfile.ZipInfo(name); i.external_attr = mode << 16; z.writestr(i, "x")
            data.seek(0)
            with zipfile.ZipFile(data) as z, self.assertRaises(ValueError): auth.check_zip_members(z)

    def test_duplicate_json_keys_rejected(self):
        with self.assertRaises(ValueError): json.loads('{"accepted": false, "accepted": true}', object_pairs_hook=probe.unique_object)


class DeclarationScope(unittest.TestCase):
    def test_actual_inductive_family_is_retained(self):
        self.assertEqual(len(probe.validate_plan(plan_fixture())), 9)

    def test_missing_filter_kind_rejected(self):
        p = plan_fixture()
        next(x for x in p["declarationInspection"]["declarations"] if x["name"] == "HuArchived.HasFDerivAtFilter").pop("kind")
        with self.assertRaises(ValueError): probe.validate_plan(p)

    def test_missing_constructor_or_recursor_rejected(self):
        for name in ("HuArchived.HasFDerivAtFilter.mk", "HuArchived.HasFDerivAtFilter.rec"):
            p = plan_fixture(); p["declarationInspection"]["declarations"] = [x for x in p["declarationInspection"]["declarations"] if x["name"] != name]
            with self.subTest(name=name), self.assertRaises(ValueError): probe.validate_plan(p)

    def test_omitted_body_or_type_rejected(self):
        for category in ("definition-value", "declaration-type"):
            p = plan_fixture(); p["comparisons"] = [x for x in p["comparisons"] if not (x["category"] == category and x["label"] == "DifferentiableOn")]
            for i, x in enumerate(p["comparisons"]): x["index"] = i
            with self.subTest(category=category), self.assertRaises(ValueError): probe.validate_plan(p)

    def test_topology_reconstruction_and_acceptance_rejected(self):
        p = plan_fixture(); p["comparisons"][0]["origin"]["extractedDirectlyFromRootTypes"] = False
        with self.assertRaises(ValueError): probe.validate_plan(p)
        p = plan_fixture(); p["providerIssued"] = True
        with self.assertRaises(ValueError): probe.validate_plan(p)


class Outcomes(unittest.TestCase):
    def report(self, result):
        return {"accepted": False, "providerIssued": False, "fullNativeInterfaceProved": False,
                "independentReplayPerformed": False, "index": 0, "mode": "compare", "result": result}

    def test_timeout_and_process_error_are_not_mismatches(self):
        for execution in ({"exitCode": 124, "timedOut": True}, {"exitCode": -6, "timedOut": False}):
            result = probe.classify("compare", 0, execution, {})
            self.assertIs(result["comparisonCompleted"], False)
            self.assertIsNone(result["matches"])

    def test_completed_false_is_genuine_mismatch(self):
        result = {"status": "mismatch", "comparisonCompleted": True, "matches": False}
        self.assertEqual(probe.classify("compare", 0, {"exitCode": 0, "timedOut": False}, self.report(result)), result)

    def test_inconsistent_completed_verdict_rejected(self):
        result = {"status": "mismatch", "comparisonCompleted": False, "matches": False}
        with self.assertRaises(ValueError): probe.classify("compare", 0, {"exitCode": 0}, self.report(result))

    def test_no_witness_from_failure_or_mismatch(self):
        values = [{"outcome": {"status": "mismatch", "comparisonCompleted": True, "matches": False}},
                  {"outcome": {"status": "process-error", "comparisonCompleted": False, "matches": None}}]
        self.assertEqual(probe.select_witnesses(values), [])


if __name__ == "__main__":
    unittest.main()
