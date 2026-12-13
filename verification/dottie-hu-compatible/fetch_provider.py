"""Download and authenticate the exact completed four-object Hu provider.

Downloads only the previously accepted GitHub Actions ZIP. The 2 GB Hu
candidate must be fetched separately through the unchanged candidate_inputs.py
original verifier. This script issues no theorem or Dottie acceptance.
"""
from __future__ import annotations

import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path, PurePosixPath
import stat
import urllib.request
from zipfile import ZipFile

import consumer_preflight as gate

REPO = "NuckyDucky/Extended-Riemann-Hypothesis"
REPOSITORY_ID = 1462104044
RUN_ID = 47696856318
JOB_ID = 146231837667
BRANCH = "audit/hu-native-hygiene-20261206"
WORKFLOW = ".github/workflows/hu-compatible-provider.yml"
ARTIFACT_ID = 16007434213
ARTIFACT_NAME = "hu-compatible-provider-f54270c85a284b3cb81c5e6cc9f8083b976b32f4-1"
ARTIFACT_BYTES = 7066182
ARTIFACT_SHA256 = "fe5a3b555d09fb467e874580baae6ec4f06b9d9c94cc92ba31f73f85b738832e"
KNOWN_MEMBERS = frozenset("""
audit/audit-complete.json
audit/original-root-types.json
audit/theorems.json
audit-entry.log
audit-entry.resources.txt
compile-entry.log
compile-entry.resources.txt
lake-manifest.json
lakefile.toml
lean-toolchain
object-manifest.json
objects/HeckeSevenEighthsSolution.olean
objects/HeckeStableChallenge.olean
objects/HeckeStableChallenge.olean.private
objects/HeckeStableChallenge.olean.server
objects/HuDifferentiabilityCompatibility.olean
provenance/adapter-download.json
provenance/adapter.zip
provenance/candidate-download.json
provenance/completed-inputs-checked.json
provenance/original-download.json
provenance/original.zip
provider-receipt.json
provider-result.json
replay-entry.log
replay-entry.resources.txt
source/AuditProvider.lean
source/HeckeSevenEighthsSolution.lean
source/evidence.py
source/README.md
source/input-pins.json
source/provider.py
source/tests/test_provider.py
source/workflow.yml
""".split())


def verify_metadata(artifact, run, job):
    gate.require(artifact.get("id") == ARTIFACT_ID and
                 artifact.get("name") == ARTIFACT_NAME and
                 artifact.get("expired") is False and
                 artifact.get("size_in_bytes") == ARTIFACT_BYTES and
                 artifact.get("digest") == "sha256:" + ARTIFACT_SHA256,
                 "Hosted Hu provider artifact ID, name, bytes or digest changed")
    origin = artifact.get("workflow_run", {})
    gate.require(origin.get("id") == RUN_ID and
                 origin.get("head_sha") == gate.PROVIDER_SOURCE and
                 origin.get("head_branch") == BRANCH and
                 origin.get("repository_id") == origin.get("head_repository_id") == REPOSITORY_ID,
                 "Provider artifact is not from the pinned producing revision")
    gate.require(run.get("id") == RUN_ID and run.get("run_attempt") == 1 and
                 run.get("head_sha") == gate.PROVIDER_SOURCE and
                 run.get("head_branch") == BRANCH and
                 run.get("event") == "push" and run.get("path") == WORKFLOW and
                 run.get("status") == "completed" and run.get("conclusion") == "success" and
                 run.get("repository", {}).get("id") == REPOSITORY_ID and
                 run.get("head_repository", {}).get("id") == REPOSITORY_ID,
                 "Provider run was not the exact successful hosted run")
    gate.require(job.get("id") == JOB_ID and job.get("run_id") == RUN_ID and
                 job.get("run_attempt") == 1 and
                 job.get("head_sha") == gate.PROVIDER_SOURCE and
                 job.get("name") == "Issue exact Hu compatibility provider" and
                 job.get("status") == "completed" and job.get("conclusion") == "success",
                 "Provider issuance job was not the pinned successful job")


def check_members(archive):
    found = set()
    for info in archive.infolist():
        member = PurePosixPath(info.filename)
        gate.require(not member.is_absolute() and ".." not in member.parts and
                     not info.filename.startswith("/") and "\\" not in info.filename and
                     member.parts and ":" not in member.parts[0] and
                     info.filename not in found,
                     "Unsafe or repeated Hu provider ZIP member")
        found.add(info.filename)
        kind = stat.S_IFMT(info.external_attr >> 16)
        gate.require(kind in (0, stat.S_IFREG, stat.S_IFDIR) and
                     info.file_size <= 16 * 1024 * 1024,
                     "Unsafe file type or oversized Hu provider ZIP entry")
    gate.require(found == KNOWN_MEMBERS, "The complete provider ZIP file inventory changed")


class StripRedirectAuthorization(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        gate.require(newurl.startswith("https://"), "Non-HTTPS GitHub artifact redirect")
        result = super().redirect_request(request, fp, code, msg, headers, newurl)
        if result:
            for name in ("Authorization", "Cookie", "Proxy-Authorization"):
                result.remove_header(name)
        return result


def get_json(path):
    token = os.environ.get("GH_TOKEN")
    gate.require(bool(token), "GH_TOKEN required for exact GitHub metadata")
    url = "https://api.github.com/repos/" + REPO + "/" + path
    request = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "erh-dottie-compatible",
    })
    return json.load(urllib.request.build_opener(StripRedirectAuthorization()).open(request, timeout=90))


def download(destination):
    destination = Path(destination)
    gate.require(not destination.exists(), "Provider output must start absent")
    artifact = get_json(f"actions/artifacts/{ARTIFACT_ID}")
    run = get_json(f"actions/runs/{RUN_ID}/attempts/1")
    job_list = get_json(f"actions/runs/{RUN_ID}/attempts/1/jobs")
    jobs = [item for item in job_list.get("jobs", []) if item.get("id") == JOB_ID]
    gate.require(len(jobs) == 1, "Issuing job missing or ambiguous")
    verify_metadata(artifact, run, jobs[0])
    destination.mkdir(parents=True)
    archive_path = destination / "provider.zip"
    token = os.environ["GH_TOKEN"]
    request = urllib.request.Request(
        f"https://api.github.com/repos/{REPO}/actions/artifacts/{ARTIFACT_ID}/zip",
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "erh-dottie-compatible"})
    downloaded = 0
    opener = urllib.request.build_opener(StripRedirectAuthorization())
    with opener.open(request, timeout=180) as response, archive_path.open("xb") as output:
        while block := response.read(1024 * 1024):
            downloaded += len(block)
            gate.require(downloaded <= ARTIFACT_BYTES, "Provider archive exceeds pinned size")
            output.write(block)
    gate.require(downloaded == ARTIFACT_BYTES and
                 gate.checksum(archive_path) == ARTIFACT_SHA256,
                 "Provider ZIP failed byte-exact authentication")
    extracted = destination / "provider"
    extracted.mkdir()
    with ZipFile(archive_path) as archive:
        check_members(archive)
        archive.extractall(extracted)
    receipt_path = extracted / "provider-receipt.json"
    manifest_path = extracted / "object-manifest.json"
    gate.require(gate.checksum(receipt_path) == gate.RECEIPT_SHA256 and
                 gate.checksum(manifest_path) == gate.MANIFEST_SHA256,
                 "Signed provider receipt or object manifest SHA mismatch")
    verdict = gate.validate(gate.read_json(receipt_path), gate.read_json(manifest_path),
                            extracted / "objects")
    gate.require(verdict["upstreamProviderAccepted"] is True and
                 verdict["readyForFreshDottieKernelChecks"] is False and
                 verdict["dottieProviderAccepted"] is False,
                 "Provider preflight claims a completed Dottie proof")
    summary = {
        "schema": "dottie-hu-hosted-provider-fetch-v1", "accepted": False,
        "sourceRun": RUN_ID, "sourceCommit": gate.PROVIDER_SOURCE,
        "artifactId": ARTIFACT_ID, "artifactSha256": ARTIFACT_SHA256,
        "archiveBytes": downloaded, "receiptSha256": gate.RECEIPT_SHA256,
        "manifestSha256": gate.MANIFEST_SHA256, "candidateDownloaded": False,
        "preflight": verdict,
    }
    (destination / "fetch-receipt.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("DOTTIE_HU_HOSTED_PROVIDER_VERIFIED accepted=false")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    download(parser.parse_args().output)
