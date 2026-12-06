"""Authenticate the completed dependencies from one inspected spectral timeout.

This authenticates compilation inputs only. It cannot issue theorem acceptance.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path, PurePosixPath
import stat
import urllib.request
import zipfile

from checkpoint import CheckpointError, digest, json_bytes, sha256, unique_object

REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
REPOSITORY_ID = 1462104044
RUN_ID = 47627313172
RUN_ATTEMPT = 1
COMMIT = "1a7f794b8a5cac8a31b92d4314e088ee5bd789b2"
BRANCH = "audit/spectral-provenance-20261206"
WORKFLOW = ".github/workflows/spectral-provenance.yml"
ARTIFACT_ID = 15984611450
ARTIFACT_NAME = f"spectral-provenance-checkpoint-with-application-{COMMIT}"
ARTIFACT_BYTES = 486442404
ARTIFACT_SHA256 = "b627d361da627a985bec2f5f6a152846f6404e8b5d2ae8d281a15c3e1e48aaaa"
MANIFEST_SHA256 = "3808adc8d68bd7e400dbb0d1eded115fd3fe40f0f2433e4e476c036f2b531941"
RECORDS_SHA256 = "71413ffde5d5df9d43472ecac1f514a0378a74d75b34dfce26178152c2f750fb"
SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
GRH_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"
VERSION = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {LEAN_COMMIT}, Release)"
ROOTS = ("SuperZeta.UnitSpectrum", "SuperZeta.MellinRootPeeling", "SpectralDirichletApplication")
PROTECTED = {
    "verification/spectral-provenance/build_and_audit.py":
        "a086bbde8fe51253fb42d104b4f478566f233264ee684a6d9360bca6f60cd852",
    "verification/spectral-provenance/run_spectral_audit.py":
        "7729f9b0e294e9f994208450455cf0a1ec24bc68b82eabc54b8ff42bc4209ded",
    "verification/spectral-provenance/SpectralDependencyAudit.lean":
        "906db3d521303bd417385847b6c772b3a3c4dae1aa7599a3be76a8ab9340d44f",
    "verification/dottie-certificate-reinforcement/run_audit.py":
        "ae39e7fa4efec6cf347c6d61662b73474cadb831389d13247caf28bad844fd2e",
}


def require(condition, message):
    if not condition:
        raise CheckpointError(message)


def verify_sources(changes):
    for relative, expected in PROTECTED.items():
        source = changes / relative
        require(source.is_file() and digest(source) == expected,
                f"Protected original spectral checker changed or is absent: {relative}")
    return dict(PROTECTED)


def check_metadata(artifact, run):
    require(artifact.get("id") == ARTIFACT_ID and artifact.get("name") == ARTIFACT_NAME,
            "Unexpected completed-dependency artifact identity.")
    require(artifact.get("expired") is False and artifact.get("size_in_bytes") == ARTIFACT_BYTES,
            "The completed-dependency artifact expired or its size changed.")
    require(artifact.get("digest") == "sha256:" + ARTIFACT_SHA256,
            "The GitHub artifact digest differs from the inspected checkpoint.")
    origin = artifact.get("workflow_run", {})
    require(origin.get("id") == RUN_ID and origin.get("head_sha") == COMMIT
            and origin.get("head_branch") == BRANCH
            and origin.get("repository_id") == REPOSITORY_ID
            and origin.get("head_repository_id") == REPOSITORY_ID,
            "The artifact is not from the exact inspected source run.")
    require(run.get("id") == RUN_ID and run.get("run_attempt") == RUN_ATTEMPT
            and run.get("head_sha") == COMMIT and run.get("head_branch") == BRANCH
            and run.get("event") == "push" and run.get("path") == WORKFLOW
            and run.get("status") == "completed" and run.get("conclusion") == "failure"
            and run.get("repository", {}).get("id") == REPOSITORY_ID
            and run.get("head_repository", {}).get("id") == REPOSITORY_ID,
            "The inspected timeout run provenance changed.")


class StripRedirectAuthorization(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        require(new_url.startswith("https://"), "Artifact redirect is not HTTPS.")
        redirected = super().redirect_request(request, fp, code, message, headers, new_url)
        if redirected is not None:
            for header, _ in list(redirected.header_items()):
                if header.lower() in {"authorization", "cookie", "proxy-authorization"}:
                    redirected.remove_header(header)
        return redirected


def request(path):
    token = os.environ.get("GH_TOKEN")
    require(bool(token), "GH_TOKEN is required for the fixed GitHub artifact request.")
    return urllib.request.Request(f"https://api.github.com/repos/{REPOSITORY}/{path}", headers={
        "Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "erh-spectral-checkpoint-continuation",
    })


def api_json(path):
    with urllib.request.build_opener(StripRedirectAuthorization()).open(request(path), timeout=90) as response:
        return json.load(response, object_pairs_hook=unique_object)


def check_zip_members(archive):
    seen, total = set(), 0
    for info in archive.infolist():
        path = PurePosixPath(info.filename)
        require(path.parts and not path.is_absolute() and ".." not in path.parts
                and "\\" not in info.filename and ":" not in path.parts[0],
                "Checkpoint ZIP has an unsafe member path.")
        require(str(path) not in seen, "Checkpoint ZIP has duplicate member paths.")
        seen.add(str(path))
        require(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG, stat.S_IFDIR),
                "Checkpoint ZIP has a non-file member.")
        require(info.file_size <= 1024**3, "Checkpoint ZIP has an oversized member.")
        total += info.file_size
    require(len(seen) <= 5000 and total <= 8 * 1024**3,
            "Checkpoint ZIP exceeds the bounded member count or expanded size.")


def verify_archive_metadata(path):
    require(path.stat().st_size == ARTIFACT_BYTES and digest(path) == ARTIFACT_SHA256,
            "The checkpoint archive differs from the inspected original ZIP.")
    with zipfile.ZipFile(path) as archive:
        check_zip_members(archive)
        manifest_bytes = archive.read("spectral-evidence/manifest.json")
        records_bytes = archive.read("spectral-evidence/build-records.json")
    require(sha256(manifest_bytes).hexdigest() == MANIFEST_SHA256
            and sha256(records_bytes).hexdigest() == RECORDS_SHA256,
            "The completed records differ from the independently inspected timeout evidence.")
    manifest = json.loads(manifest_bytes, object_pairs_hook=unique_object)
    records = json.loads(records_bytes, object_pairs_hook=unique_object)
    require(manifest.get("auditBranchCommit") == COMMIT
            and manifest.get("auditedCommit") == SOURCE_COMMIT
            and manifest.get("mode") == "with-application"
            and manifest.get("requestedRoots") == list(ROOTS)
            and manifest.get("status") == "incomplete"
            and manifest.get("plannedProjectModules") == 838
            and manifest.get("completedStages") == []
            and manifest.get("memoryMiBPerProcess") == 11000
            and manifest.get("lean") == VERSION
            and manifest.get("mathlib") == MATHLIB_COMMIT
            and manifest.get("GRH") == GRH_COMMIT
            and manifest.get("theoremBodiesDropped") is False
            and isinstance(records, dict) and len(records) == 510,
            "The inspected checkpoint has a different source scope or completion state.")
    return manifest, records


def expected_receipt():
    return {
        "accepted": False, "acceptedTheoremClaim": False,
        "authenticatedCompilationInput": True,
        "repository": REPOSITORY, "sourceRun": RUN_ID, "runAttempt": RUN_ATTEMPT,
        "sourceCommit": COMMIT, "sourceBranch": BRANCH, "sourceWorkflow": WORKFLOW,
        "artifactId": ARTIFACT_ID, "artifactSha256": ARTIFACT_SHA256,
        "artifactBytes": ARTIFACT_BYTES, "manifestSha256": MANIFEST_SHA256,
        "recordsSha256": RECORDS_SHA256, "recordedCompletedModules": 510,
        "plannedModulesInSourceRun": 838,
        "currentSourceAndObjectValidationStillRequired": True,
        "oldAcceptanceReceiptsUsed": False,
    }


def provenance():
    return {"repository": REPOSITORY, "artifact_id": ARTIFACT_ID, "run_id": RUN_ID,
            "run_attempt": RUN_ATTEMPT, "head_sha": COMMIT, "head_branch": BRANCH,
            "workflow_path": WORKFLOW}


def fetch(destination):
    destination.mkdir(parents=True, exist_ok=False)
    artifact = api_json(f"actions/artifacts/{ARTIFACT_ID}")
    run = api_json(f"actions/runs/{RUN_ID}/attempts/{RUN_ATTEMPT}")
    check_metadata(artifact, run)
    archive = destination / "original-checkpoint.zip"
    count = 0
    opener = urllib.request.build_opener(StripRedirectAuthorization())
    with opener.open(request(f"actions/artifacts/{ARTIFACT_ID}/zip"), timeout=180) as response:
        with archive.open("xb") as output:
            while chunk := response.read(1024 * 1024):
                count += len(chunk)
                require(count <= ARTIFACT_BYTES, "Checkpoint download exceeded its pinned size.")
                output.write(chunk)
    verify_archive_metadata(archive)
    (destination / "download-receipt.json").write_bytes(json_bytes(expected_receipt()))
    print("SPECTRAL_COMPILATION_INPUT_AUTHENTICATED acceptedTheoremClaim=false", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-sources", type=Path)
    parser.add_argument("--destination", type=Path)
    args = parser.parse_args()
    require(bool(args.verify_sources) != bool(args.destination), "Choose source verification or checkpoint fetch.")
    if args.verify_sources:
        verify_sources(args.verify_sources.resolve())
        print("SPECTRAL_ORIGINAL_CHECKERS_UNCHANGED")
    else:
        fetch(args.destination.resolve())
