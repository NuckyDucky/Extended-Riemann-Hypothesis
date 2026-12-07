"""Reject incomplete or substituted declaration/replay evidence at aggregation."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import report


def record(data):
    return {"data": data, "sha256": hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()}


class ReportCoverageTests(unittest.TestCase):
    def setUp(self):
        self.shard = {"id": "00", "roots": ["Root"]}
        self.identity = {"runId": "123", "runAttempt": "1", "workflowSha": "a" * 40}
        self.foundation = "b" * 64
        modules = ["Dependency", "Root"]
        objects = {name: {"object": "/fresh/" + name + ".olean", "sha256": "c" * 64,
                          "objectFiles": {"/fresh/" + name + ".olean": "c" * 64,
                                          "/fresh/" + name + ".olean.private": "f" * 64}}
                   for name in modules}
        self.audit = record({"accepted": True, "rootModules": modules,
                             "allTransitivePrivateBodiesLoaded": True,
                             "actualAxioms": ["Quot.sound"], "additionalAxioms": []})
        self.census = record({"schema": "erh-fresh-module-audit-inventory-v1",
                              "scope": report.AUDIT_SCOPE, "requestedRoots": ["Root"],
                              "auditedFreshModules": modules, "freshReplayObjects": objects})
        self.value = {"accepted": True, "shard": "00", "requestedRoots": ["Root"],
                      **self.identity, "foundation": {"receiptSha256": self.foundation},
                      "declarationAuditScope": report.AUDIT_SCOPE,
                      "auditedFreshModules": modules, "auditedFreshModuleCount": len(modules),
                      "freshReplayObjects": objects,
                      "independentReplays": {name: {"arguments": ["lean", "/proof/ReplayOne.lean"],
                                                      "exitCode": 0, "seconds": 1.0,
                                                      "logSha256": "e" * 64} for name in modules},
                      "declarationAuditSha256": self.audit["sha256"],
                      "freshModuleAuditInventorySha256": self.census["sha256"]}

    def accepts(self):
        return report.registered_acceptance(self.value, self.shard, self.identity,
                                            self.foundation, self.audit, self.census)

    def test_complete_dependency_and_root_evidence_accepts(self):
        self.assertTrue(self.accepts())

    def test_root_only_declaration_audit_cannot_claim_dependency_coverage(self):
        data = deepcopy(self.audit["data"])
        data["rootModules"] = ["Root"]
        self.audit = record(data)
        self.value["declarationAuditSha256"] = self.audit["sha256"]
        self.assertFalse(self.accepts())

    def test_unreplayed_dependency_blocks_acceptance(self):
        del self.value["independentReplays"]["Dependency"]
        self.assertFalse(self.accepts())

    def test_failed_or_incomplete_replay_record_blocks_acceptance(self):
        for execution in (None, {"exitCode": 0}, {"exitCode": 137, "timedOut": True},
                          {**self.value["independentReplays"]["Dependency"], "exitCode": 137},
                          {**self.value["independentReplays"]["Dependency"], "timedOut": True},
                          {**self.value["independentReplays"]["Dependency"], "logSha256": ""}):
            with self.subTest(execution=execution):
                self.value["independentReplays"]["Dependency"] = execution
                self.assertFalse(self.accepts())

    def test_module_names_cannot_substitute_for_execution_and_object_records(self):
        self.value["freshReplayObjects"] = ["Dependency", "Root"]
        self.value["independentReplays"] = ["Dependency", "Root"]
        self.assertFalse(self.accepts())

    def test_missing_foundation_digest_cannot_accept(self):
        self.foundation = None
        self.value["foundation"]["receiptSha256"] = None
        self.assertFalse(self.accepts())

    def test_object_identity_requires_an_exact_path_and_digest(self):
        for obj in ({"object": "/fresh/Dependency.olean", "sha256": None},
                    {"object": "/fresh/Different.olean", "sha256": "c" * 64},
                    {"object": "Dependency.olean", "sha256": "c" * 64}):
            with self.subTest(obj=obj):
                self.value["freshReplayObjects"]["Dependency"] = obj
                self.assertFalse(self.accepts())

    def test_object_family_requires_primary_and_valid_sidecar_hashes(self):
        for files in (None, {}, {"/fresh/Dependency.olean": "d" * 64},
                      {"/fresh/Dependency.olean": "c" * 64, "/fresh/Dependency.olean.private": None},
                      {"/fresh/Dependency.olean": "c" * 64, "/fresh/Different.olean.private": "f" * 64}):
            with self.subTest(files=files):
                self.value["freshReplayObjects"]["Dependency"]["objectFiles"] = files
                self.assertFalse(self.accepts())

    def test_dependency_omitted_from_census_blocks_acceptance(self):
        data = deepcopy(self.census["data"])
        del data["freshReplayObjects"]["Dependency"]
        self.census = record(data)
        self.value["freshModuleAuditInventorySha256"] = self.census["sha256"]
        self.assertFalse(self.accepts())

    def test_changed_companion_files_cannot_reuse_original_digests(self):
        for name in ("audit", "census"):
            with self.subTest(companion=name):
                original = getattr(self, name)
                setattr(self, name, {**original, "sha256": "d" * 64})
                self.assertFalse(self.accepts())
                setattr(self, name, original)

    def test_missing_companions_and_legacy_receipts_fail_closed(self):
        for name in ("audit", "census"):
            with self.subTest(companion=name):
                original = getattr(self, name)
                setattr(self, name, None)
                self.assertFalse(self.accepts())
                setattr(self, name, original)
        del self.value["auditedFreshModules"]
        self.assertFalse(self.accepts())

    def test_cross_run_evidence_cannot_accept(self):
        self.value["runId"] = "124"
        self.assertFalse(self.accepts())

    def test_extra_axiom_rejects_even_with_claimed_acceptance(self):
        data = deepcopy(self.audit["data"])
        data["actualAxioms"].append("Dependency.hiddenHole")
        self.audit = record(data)
        self.value["declarationAuditSha256"] = self.audit["sha256"]
        self.assertFalse(self.accepts())

    def test_malformed_axiom_collection_cannot_hide_extra_names(self):
        data = deepcopy(self.audit["data"])
        data["actualAxioms"] = {"Quot.sound": ["Dependency.hiddenHole"]}
        self.audit = record(data)
        self.value["declarationAuditSha256"] = self.audit["sha256"]
        self.assertFalse(self.accepts())

    def test_duplicate_or_malformed_census_cannot_inflate_coverage(self):
        for modules in (["Dependency", "Root", "Root"], "Root", [None], [], ["Root", "Dependency"]):
            with self.subTest(modules=modules):
                self.value["auditedFreshModules"] = modules
                self.assertFalse(self.accepts())


if __name__ == "__main__":
    unittest.main()
