"""Fail-closed object/receipt preflight for the four-module Hu compatibility provider.

This does not compile, kernel-replay, issue, or accept a Dottie proof.  The
original native Hu issuer and Dottie Audit.prepare_hu remain unchanged.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

MODULES = (
    "HeckeStableChallenge", "HuTransportedCandidate",
    "HuDifferentiabilityCompatibility", "HeckeSevenEighthsSolution",
)
SUFFIXES = (".olean", ".olean.private", ".olean.server")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = (
    "HuDifferentiabilityCompatibility.hasFDerivAtFilter_iff",
    "HuDifferentiabilityCompatibility.hasFDerivWithinAt_iff",
    "HuDifferentiabilityCompatibility.differentiableWithinAt_iff",
    "HuDifferentiabilityCompatibility.differentiableOn_iff",
    "HuDifferentiabilityCompatibility.nativeHecke",
    "HeckeSevenEighths.heckeL_zeroFree",
)
PROVIDER_SOURCE = "f54270c85a284b3cb81c5e6cc9f8083b976b32f4"
HOSTED_RUN = 47696856318
ARTIFACT_ID = 16007434213
RECEIPT_SHA256 = "f2b38b135af6eb10f9cf955913d4b9c14d0404aa9f78539e8ced54dfbbd8c271"
MANIFEST_SHA256 = "9daf51eea0f7a04aad57dc4aa1c53690f6e5c5521cd2b93f6193e5c59a2dc51b"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def checksum(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def validate(receipt, manifest, provider_root, candidate_olean=None):
    """Authenticate the known completed provider; never grant Dottie acceptance."""
    require(receipt.get("schema") == "hu-compatible-provider-v1" and
            receipt.get("schemaVersion") == 1 and
            receipt.get("accepted") is True and receipt.get("providerIssued") is True,
            "Not an issued four-module compatibility provider")
    for key in ("originalIssuerPassed", "originalIssuerInvoked",
                "originalRelocatedRootDefinitionallyEqual", "downstreamConsumerUpdated"):
        require(receipt.get(key) is False, "Unexpected original-issuer or consumer status: " + key)
    for key in ("canonicalEntryCompiled", "freshNativeTypeAxiomDependencyAuditPassed",
                "canonicalEntryIndependentReplayPassed", "completeObjectManifestVerified"):
        require(receipt.get(key) is True, "Missing accepted provider gate: " + key)
    ident = receipt.get("currentExecution", {})
    require(ident.get("runId") == HOSTED_RUN and ident.get("sourceCommit") == PROVIDER_SOURCE,
            "Provider execution identity is not the pinned accepted run")
    require(receipt.get("nativeStatement") == "HeckeSevenEighths.heckeL_zeroFreeStatement" and
            receipt.get("canonicalEntry") == "HeckeSevenEighths.heckeL_zeroFree" and
            receipt.get("checkedCompatibilityTheorem") == "HuDifferentiabilityCompatibility.nativeHecke" and
            receipt.get("originalArchivedTheorem") == "HuArchived.HeckeSevenEighths.heckeL_zeroFree",
            "The original/native theorem interface changed")
    runs = receipt.get("executions", {})
    require(set(runs) == {"compile", "audit", "replay"} and
            all(e.get("exitCode") == 0 and e.get("timedOut") is False for e in runs.values()),
            "Provider compilation, audit, or entry replay incomplete")
    axioms = receipt.get("freshAxiomReports", {})
    require(set(axioms) == set(THEOREMS) and
            all(set(axioms[t]) == STANDARD and len(axioms[t]) == 3 for t in THEOREMS),
            "Hu theorem axioms or six-theorem scope changed")
    require(manifest.get("schema") == "hu-compatible-provider-objects-v1" and
            manifest.get("modules") == list(MODULES) and
            manifest.get("candidateRenamed") is False and
            manifest.get("selfContainedWithoutCandidateArtifact") is False,
            "The four-family manifest or external candidate boundary changed")
    objects = manifest.get("objects", {})
    require(set(objects) == set(MODULES) and objects == receipt.get("objects"),
            "Provider receipt and four-family manifest disagree")
    require(receipt.get("candidateObjectSha256") ==
            objects[MODULES[1]][MODULES[1] + ".olean"]["sha256"],
            "Candidate SHA not bound to the authenticated receipt")
    storage = manifest.get("storage", {})
    require(set(storage) == set(MODULES) and
            storage[MODULES[1]].get("kind") == "authenticated-existing-candidate-artifact" and
            storage[MODULES[1]].get("artifactId") == receipt.get("candidateArtifactId") and
            storage[MODULES[1]].get("archiveSha256") == receipt.get("candidateArtifactSha256") and
            all(storage[name].get("kind") == "this-provider-artifact" for name in MODULES if name != MODULES[1]),
            "Candidate provenance or smaller object owners changed")
    root = Path(provider_root)
    require(root.is_dir() and not root.is_symlink(), "Missing or unsafe provider object root")
    for module in MODULES:
        files = objects[module]
        require(files and module + ".olean" in files and
                all(name in {module + suffix for suffix in SUFFIXES} for name in files),
                "Unexpected or incomplete Lean object family: " + module)
        for name, record in files.items():
            require(isinstance(record.get("bytes"), int) and record["bytes"] > 0 and
                    len(record.get("sha256", "")) == 64, "Invalid object size or hash: " + name)
            if module == MODULES[1]:
                # The 2 GB candidate is deliberately absent from the hosted provider ZIP.
                continue
            path = root / name
            require(path.is_file() and not path.is_symlink() and
                    path.stat().st_size == record["bytes"] and
                    checksum(path) == record["sha256"],
                    "Missing or altered provider object: " + name)
    require(set(p.name for p in root.iterdir()) ==
            {name for module in MODULES if module != MODULES[1] for name in objects[module]},
            "Foreign object or unlisted sidecar in provider input directory")
    candidate_verified = False
    if candidate_olean is not None:
        path = Path(candidate_olean)
        record = objects[MODULES[1]][MODULES[1] + ".olean"]
        require(path.is_file() and not path.is_symlink() and path.name == MODULES[1] + ".olean" and
                path.stat().st_size == record["bytes"] and checksum(path) == record["sha256"],
                "Candidate is missing, renamed, or differs from the authenticated archive")
        candidate_verified = True
    return {
        "schema": "dottie-hu-compatible-preflight-v1",
        "upstreamProviderAccepted": True,
        "fourFamilyObjectHashesValidated": candidate_verified,
        "externalCandidatePresentAndHashChecked": candidate_verified,
        "readyForFreshDottieKernelChecks": candidate_verified,
        "dottieProviderAccepted": False,
        "height31Accepted": False,
        "originalIssuerReplaced": False,
        "sourceRun": HOSTED_RUN,
        "requirement": "Next: source-bound Dottie consumer implementation and independent module/type/axiom replays",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--provider-objects", type=Path, required=True)
    parser.add_argument("--candidate-olean", type=Path)
    args = parser.parse_args()
    require(args.receipt.is_file() and not args.receipt.is_symlink() and
            checksum(args.receipt) == RECEIPT_SHA256,
            "Hosted provider receipt digest differs from the pinned artifact")
    require(args.manifest.is_file() and not args.manifest.is_symlink() and
            checksum(args.manifest) == MANIFEST_SHA256,
            "Hosted object manifest digest differs from the pinned artifact")
    result = validate(read_json(args.receipt), read_json(args.manifest),
                      args.provider_objects, args.candidate_olean)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
