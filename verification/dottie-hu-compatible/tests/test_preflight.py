"""Fail-closed Dottie/Hu interface fixtures. They do not execute Lean."""

import copy
import hashlib
import importlib.util
from pathlib import Path
import tempfile
import unittest

SOURCE = Path(__file__).resolve().parents[1] / "consumer_preflight.py"
spec = importlib.util.spec_from_file_location("dottie_hu_gate", SOURCE)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


def fixture(root):
    modules = gate.MODULES
    objects = {}
    for name in modules:
        data = name.encode()
        objects[name] = {
            name + ".olean": {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}
        }
        if name != modules[1]:
            (root / (name + ".olean")).write_bytes(data)
    receipt = {
        "schema": "hu-compatible-provider-v1", "schemaVersion": 1,
        "accepted": True, "providerIssued": True,
        "originalIssuerPassed": False, "originalIssuerInvoked": False,
        "originalRelocatedRootDefinitionallyEqual": False,
        "downstreamConsumerUpdated": False,
        "canonicalEntryCompiled": True, "freshNativeTypeAxiomDependencyAuditPassed": True,
        "canonicalEntryIndependentReplayPassed": True, "completeObjectManifestVerified": True,
        "currentExecution": {"runId": gate.HOSTED_RUN, "sourceCommit": gate.PROVIDER_SOURCE},
        "nativeStatement": "HeckeSevenEighths.heckeL_zeroFreeStatement",
        "canonicalEntry": "HeckeSevenEighths.heckeL_zeroFree",
        "checkedCompatibilityTheorem": "HuDifferentiabilityCompatibility.nativeHecke",
        "originalArchivedTheorem": "HuArchived.HeckeSevenEighths.heckeL_zeroFree",
        "executions": {k: {"exitCode": 0, "timedOut": False}
                       for k in ("compile", "audit", "replay")},
        "freshAxiomReports": {name: sorted(gate.STANDARD) for name in gate.THEOREMS},
        "objects": objects,
        "candidateObjectSha256": objects[modules[1]][modules[1] + ".olean"]["sha256"],
        "candidateArtifactId": 15995084375, "candidateArtifactSha256": "abc123",
    }
    manifest = {
        "schema": "hu-compatible-provider-objects-v1",
        "modules": list(modules), "candidateRenamed": False,
        "selfContainedWithoutCandidateArtifact": False,
        "objects": copy.deepcopy(objects),
        "storage": {name: {"kind": "this-provider-artifact"} for name in modules},
    }
    manifest["storage"][modules[1]] = {
        "kind": "authenticated-existing-candidate-artifact",
        "artifactId": 15995084375, "archiveSha256": "abc123",
    }
    return receipt, manifest


class ConsumerBoundary(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.receipt, self.manifest = fixture(self.root)

    def test_exact_provider_is_only_preflight(self):
        state = gate.validate(self.receipt, self.manifest, self.root)
        self.assertTrue(state["upstreamProviderAccepted"])
        self.assertFalse(state["readyForFreshDottieKernelChecks"])
        self.assertFalse(state["dottieProviderAccepted"])

    def test_preflight_cannot_promote_local_diagnostic(self):
        self.receipt["schema"] = "erh-windows-hu-compatible-local-v8"
        with self.assertRaises(ValueError):
            gate.validate(self.receipt, self.manifest, self.root)

    def test_bad_proof_axiom_or_missing_replay_rejected(self):
        for kind in ("bad_axiom", "missing_replay", "missing_entry"):
            receipt = copy.deepcopy(self.receipt)
            if kind == "bad_axiom":
                receipt["freshAxiomReports"][gate.THEOREMS[-1]] += ["sorryAx"]
            if kind == "missing_replay":
                receipt["executions"]["replay"]["exitCode"] = 1
            if kind == "missing_entry":
                receipt["canonicalEntryCompiled"] = False
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                gate.validate(receipt, self.manifest, self.root)

    def test_wrong_family_or_tampered_object_rejected(self):
        for kind in ("old_name", "extra", "tampered"):
            manifest = copy.deepcopy(self.manifest)
            if kind == "old_name":
                manifest["modules"][1] = "HuTransportedProof"
            if kind == "extra":
                (self.root / "HuTransportedProof.olean").write_bytes(b"not a provider")
            if kind == "tampered":
                (self.root / "HeckeStableChallenge.olean").write_bytes(b"tamper")
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                gate.validate(self.receipt, manifest, self.root)
            (self.root / "HuTransportedProof.olean").unlink(missing_ok=True)
            if kind == "tampered":
                (self.root / "HeckeStableChallenge.olean").write_bytes(b"HeckeStableChallenge")

    def test_bad_candidate_is_rejected(self):
        candidate = self.root / "HuTransportedCandidate.olean"
        candidate.write_bytes(b"wrong")
        with self.assertRaises(ValueError):
            gate.validate(self.receipt, self.manifest, self.root, candidate)


if __name__ == "__main__":
    unittest.main()
