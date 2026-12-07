"""Freshly replay the four accepted Hu objects, then build Dottie's right edge.

The original Dottie audit and native Hu issuer are unchanged. This is a
version-aware subclass that selects an authenticated four-module Hu provider.
Supplier mode verifies the actual Hecke-to-Dottie import path only.
Full mode calls the original unchanged Dottie stage sequence with the new
provider hook. Accepted upstream proof objects alone never accept Dottie.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import traceback

HERE = Path(__file__).resolve().parent
import consumer_preflight as gate
from fetch_provider import ARTIFACT_SHA256

ORIGINAL_SOURCE = "388230f992d2b49255e26b648716bc497be9a781"
HEC = "HeckeSevenEighths.heckeL_zeroFree"
TRANSFER_TARGETS = (
    "FieldTarget.hecke_trivial_coeff_eq_principal",
    "FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths",
    "FieldTarget.rayHeckeContinuation_ne_zero_above_seven_eighths",
    "FieldTarget.allDedekindRH_iff_rayHecke_seven_eighths_band",
    "FieldTarget.allDedekindRH_iff_mixedTheta_seven_eighths_band",
)
RIGHT_EDGE_TARGETS = (
    "FieldTarget.discriminant23_character_ne_zero_above_seven_eighths",
)


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    gate.require(spec and spec.loader, "Missing original pinned verifier: " + str(path))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def make_runner(args):
    # Read the actual Dottie verifier from the changes checkout, never from
    # an unconstrained third-party or a different audited source revision.
    driver = args.changes.resolve() / "verification/dottie-certificate-reinforcement/run_audit.py"
    gate.require(driver.is_file() and not driver.is_symlink(), "Missing Dottie run_audit.py")
    dottie = load_module("dottie_unchanged_reinforcement", driver)
    candidate_verifier = load_module("hu_pinned_candidate_verifier",
         args.changes.resolve() / "verification/hu-declaration-probe/candidate_inputs.py")

    class CompatibleDottieAudit(dottie.Audit):
        def __init__(self, options):
            super().__init__(options)
            self.provider_dir = options.provider_dir.resolve()
            self.candidate_work = options.candidate_work.resolve()
            self.candidate_auth_root = options.candidate_auth_root.resolve()
            self.provider_fetch = options.provider_fetch.resolve()
            self.candidate_receipt = options.candidate_receipt.resolve()
            self.mode = options.mode

        def prepare_hu(self):
            """Replace only the broken old issuer call, not any Dottie theorem."""
            self.state("authenticating the four-module Hu provider")
            gate.require(self.context.get("auditedCommit") == ORIGINAL_SOURCE,
                         "Dottie is not checking the original source revision")
            gate.require(self.provider_dir.is_dir() and
                         self.provider_dir.name == "provider" and
                         self.provider_fetch.parent == self.provider_dir.parent,
                         "Unbound Hu provider artifact directory")
            gate.require(gate.checksum(self.provider_dir / "provider-receipt.json") ==
                         gate.RECEIPT_SHA256 and
                         gate.checksum(self.provider_dir / "object-manifest.json") ==
                         gate.MANIFEST_SHA256, "Hosted provider evidence hash changed")
            fetch = gate.read_json(self.provider_fetch)
            gate.require(fetch.get("schema") == "dottie-hu-hosted-provider-fetch-v1" and
                         fetch.get("accepted") is False and
                         fetch.get("sourceRun") == gate.HOSTED_RUN and
                         fetch.get("sourceCommit") == gate.PROVIDER_SOURCE and
                         fetch.get("artifactSha256") == ARTIFACT_SHA256 and
                         fetch.get("candidateDownloaded") is False,
                         "Hosted provider download provenance is missing")
            gate.require(gate.checksum(self.provider_dir.parent / "provider.zip") ==
                         ARTIFACT_SHA256, "Hosted provider ZIP bytes changed")
            candidate = self.candidate_work / "quarantine/HuTransportedCandidate.olean"
            # Verify both original configuration and protected controls in their
            # separately hash-bound candidate input tree.
            auth = self.candidate_auth_root
            boundary = gate.read_json(auth / "source-boundary.json")
            gate.require(boundary.get("schema") == "dottie-hu-original-control-auth-root-v1" and
                         boundary.get("accepted") is False and
                         boundary.get("proofSourceCommit") == ORIGINAL_SOURCE and
                         boundary.get("originalVerifierUnchanged") is True and
                         boundary.get("proofConfigurationSHA256") == candidate_verifier.CONFIGURATIONS and
                         boundary.get("protectedControlSourceSHA256") == candidate_verifier.PROTECTED,
                         "Hu candidate verifier source boundary is missing or changed")
            candidate_verifier.verify_sources(auth)
            for name, expected in candidate_verifier.CONFIGURATIONS.items():
                gate.require(gate.checksum(self.repo / name) == expected,
                             "Original proof configuration no longer matches the input tree")
            for name, expected in candidate_verifier.PROTECTED.items():
                gate.require(gate.checksum(self.changes / "verification/hu-native" / name) == expected,
                             "Protected original Hu control changed during Dottie execution")
            candidate_verifier.verify_bundle(auth, self.candidate_work)
            original = gate.read_json(self.candidate_receipt)
            gate.require(original.get("authenticatedCandidateBundle") is True and
                         original.get("artifactId") == candidate_verifier.ARTIFACT_ID and
                         original.get("artifactSha256") == candidate_verifier.ARTIFACT_SHA256 and
                         original.get("candidateSha256") == candidate_verifier.CANDIDATE_SHA256 and
                         original.get("sourceCommit") == candidate_verifier.COMMIT and
                         self.candidate_receipt.parent == self.candidate_work.parent,
                         "Original candidate download receipt changed")
            provider = gate.read_json(self.provider_dir / "provider-receipt.json")
            manifest = gate.read_json(self.provider_dir / "object-manifest.json")
            verdict = gate.validate(provider, manifest,
                       self.provider_dir / "objects", candidate)
            gate.require(verdict["readyForFreshDottieKernelChecks"] is True and
                         verdict["externalCandidatePresentAndHashChecked"] is True and
                         verdict["dottieProviderAccepted"] is False,
                         "Hu compatibility preflight did not authenticate all four owners")

            # This is a new object context; nothing is renamed or substituted.
            # Existing Dottie stage objects may coexist but Hu owner collisions
            # or unlisted files are rejected before import.
            self.state("staging original Hu owner objects")
            for module in gate.MODULES:
                for filename, record in manifest["objects"][module].items():
                    origin = (candidate.parent if module == "HuTransportedCandidate"
                              else self.provider_dir / "objects") / filename
                    destination = self.objects / filename
                    gate.require(origin.is_file() and not origin.is_symlink() and
                                 not destination.exists() and not destination.is_symlink(),
                                 "Missing Hu source object or stage collision: " + filename)
                    # A hardlink avoids a redundant 2-GB candidate copy; hash
                    # equality is checked before and after every replay below.
                    try:
                        os.link(origin, destination)
                    except OSError:
                        shutil.copyfile(origin, destination)
                    gate.require(destination.stat().st_size == record["bytes"] and
                                 gate.checksum(destination) == record["sha256"],
                                 "Staged object did not match accepted provider: " + filename)
                self.records[module] = {
                    "kind": "authenticated-Hu-compatible-provider-freshly-replayed",
                    "originalProofSourceCommit": ORIGINAL_SOURCE,
                    "upstreamProviderRun": gate.HOSTED_RUN,
                    "upstreamProviderReceiptSha256": gate.RECEIPT_SHA256,
                    "upstreamCandidateArtifact": candidate_verifier.ARTIFACT_ID,
                    "objects": {name: row["sha256"] for name, row in
                                manifest["objects"][module].items()},
                }
            self.state("fresh kernel replay of all four Hu owners")
            for module in gate.MODULES:
                self.replay(module)
                for filename, record in manifest["objects"][module].items():
                    obj = self.objects / filename
                    gate.require(obj.stat().st_size == record["bytes"] and
                                 gate.checksum(obj) == record["sha256"],
                                 "Hu owner changed after independent replay: " + filename)
            self.type_audit("HuProvider", [gate.MODULES[-1]], [HEC])
            self.context["HuProvider"] = {
                "accepted": True, "providerSchema": "hu-compatible-provider-v1",
                "sourceArtifactId": gate.ARTIFACT_ID,
                "sourceRun": gate.HOSTED_RUN,
                "providerReceiptSha256": gate.RECEIPT_SHA256,
                "candidateArtifactId": candidate_verifier.ARTIFACT_ID,
                "originalRootDefinitionalMatch": False,
                "originalIssuerInvoked": False, "fourFreshObjectReplays": list(gate.MODULES),
                "dottieWholeRunAccepted": False,
            }
            self.completed.append("HuProvider")
            self.state("Hu compatible supplier objects checked; Dottie work remains")
            self.accept_stage("HuProvider", [gate.MODULES[-1]], gate.MODULES)

        def run_supplier(self):
            self.setup()
            self.prepare_hu()
            self.stage("HuDottieTransfer", ["HeckeSevenEighthsTransfer"],
                       TRANSFER_TARGETS, ["HeckeSevenEighthsTransfer"])
            self.stage("DottieRightEdge", ["DedekindDiscriminant23SevenEighths"],
                       RIGHT_EDGE_TARGETS, ["DedekindDiscriminant23SevenEighths"])
            self.state("right-edge supplier checked; complete Dottie not run")
            dottie.save(self.evidence / "supplier-accepted.json", {
                "schema": "dottie-hu-seven-eighths-supplier-v1",
                "accepted": True, "scope": "hu-provider-and-Dottie-right-edge-only",
                "fullDottieAccepted": False, "height31CountAccepted": False,
                "originalProofSource": ORIGINAL_SOURCE,
                "huProviderRun": gate.HOSTED_RUN,
                "modules": ["HeckeSevenEighthsTransfer",
                            "DedekindDiscriminant23SevenEighths"],
                "stages": list(self.completed),
                "proofReceipts": {name: dottie.digest(
                      self.evidence / "stage-acceptance" / (name + ".json"))
                    for name in ("HuProvider", "HuDottieTransfer", "DottieRightEdge")},
            })

    return CompatibleDottieAudit(args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("repo", "changes", "evidence", "objects",
                   "provider-dir", "provider-fetch", "candidate-work", "candidate-receipt",
                   "candidate-auth-root"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--mode", choices=("supplier", "full"), default="supplier")
    args = parser.parse_args()
    audit = make_runner(args)
    try:
        if args.mode == "supplier":
            audit.run_supplier()
        else:
            audit.run()
        print("DOTTIE_HU_FOUR_MODULE_CONSUMER_REPLAY_PASSED mode=" + args.mode)
    except BaseException as error:
        audit.context["error"] = str(error)
        audit.state("incomplete")
        (audit.evidence / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise


if __name__ == "__main__":
    main()
