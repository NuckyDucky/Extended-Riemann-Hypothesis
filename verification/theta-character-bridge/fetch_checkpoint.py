"""Fetch an authenticated dependency checkpoint from this workflow's artifacts.

The GitHub API digest authenticates the outer artifact ZIP. Newly produced
artifacts contain a separately hashed dependency ZIP; the historical bootstrap
artifact contains its object tree directly. No token is passed to Lean.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

from checkpoint import CheckpointError, digest


BOOTSTRAP_ID = 15978052275
BOOTSTRAP_RUN = 47620596036
BOOTSTRAP_BRANCH = "proof/theta-character-map-20261206"
BOOTSTRAP_SHA = "7b227764c712e89dad5ed1948db9f347a0f84fc8cf6023136e87482199b5d394"
WORKFLOW_PATH = ".github/workflows/theta-character-bridge.yml"
PREFIX = "theta-character-dependencies-concrete-"
PREFIXES = (PREFIX, "theta-character-dependencies-finite-idele-")


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", path], encoding="utf-8"))


def choose(repo, branch, artifact_id=None):
    if artifact_id:
        candidates = [api(f"repos/{repo}/actions/artifacts/{artifact_id}")]
    else:
        candidates = []
        for page in range(1, 21):
            batch = api(f"repos/{repo}/actions/artifacts?per_page=100&page={page}")["artifacts"]
            candidates.extend(item for item in batch if item["name"].startswith(PREFIXES)
                              and item.get("workflow_run", {}).get("head_branch") == branch)
            if len(batch) < 100:
                break
        candidates.sort(key=lambda item: item["created_at"], reverse=True)
    for artifact in candidates:
        if artifact.get("expired"):
            continue
        run_id = artifact.get("workflow_run", {}).get("id")
        if not run_id:
            continue
        run = api(f"repos/{repo}/actions/runs/{run_id}")
        if run.get("status") != "completed":
            continue
        if run.get("head_repository", {}).get("full_name") != repo:
            raise CheckpointError("Candidate checkpoint came from another head repository.")
        if run.get("event") not in {"push", "workflow_dispatch"}:
            raise CheckpointError("Candidate checkpoint came from an untrusted workflow event.")
        if run.get("path", "").split("@", 1)[0] != WORKFLOW_PATH:
            raise CheckpointError("Candidate artifact came from a different workflow.")
        if artifact["id"] == BOOTSTRAP_ID:
            if run_id != BOOTSTRAP_RUN:
                raise CheckpointError("The historical checkpoint run identity changed.")
            if run.get("head_branch") != BOOTSTRAP_BRANCH:
                raise CheckpointError("The historical checkpoint branch identity changed.")
        elif run.get("head_branch") != branch:
            raise CheckpointError("Candidate checkpoint belongs to another branch.")
        if artifact["workflow_run"].get("head_sha") != run.get("head_sha"):
            raise CheckpointError("Artifact and workflow-run commit identities disagree.")
        return artifact, run
    if not artifact_id:
        # Query the historical fallback only if no retained current checkpoint
        # is usable. Its later expiry/deletion must not break newer caches.
        return choose(repo, branch, BOOTSTRAP_ID)
    raise CheckpointError("No available completed checkpoint: supply a retained artifact or explicitly allow a fresh concrete build.")


def fetch(repo, branch, out, artifact_id=None, supplied_sha=None):
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        raise CheckpointError("Invalid repository identity.")
    artifact, run = choose(repo, branch, artifact_id)
    expected = artifact.get("digest", "")
    if not expected.startswith("sha256:") or not re.fullmatch(r"[0-9a-f]{64}", expected[7:]):
        raise CheckpointError("GitHub did not provide an artifact SHA-256 digest.")
    expected = expected[7:]
    if supplied_sha and supplied_sha != expected:
        raise CheckpointError("Requested digest disagrees with the GitHub artifact metadata.")
    if artifact["id"] == BOOTSTRAP_ID and expected != BOOTSTRAP_SHA:
        raise CheckpointError("Historical checkpoint digest changed.")
    out.mkdir(parents=True, exist_ok=True)
    outer = out / "downloaded-artifact.zip"
    with outer.open("wb") as stream:
        subprocess.run(["gh", "api", f"repos/{repo}/actions/artifacts/{artifact['id']}/zip"],
                       stdout=stream, check=True)
    if digest(outer) != expected:
        raise CheckpointError("Downloaded artifact bytes fail the GitHub digest check.")
    checkpoint_path = out / "resume.zip"
    with zipfile.ZipFile(outer) as archive:
        names = archive.namelist()
        if len(names) != len(set(names)):
            raise CheckpointError("Duplicate artifact ZIP paths.")
        if "theta-dependencies.zip" in names:
            meta = json.loads(archive.read("theta-dependencies.json"))
            checkpoint_path.write_bytes(archive.read("theta-dependencies.zip"))
            checkpoint_sha = digest(checkpoint_path)
            if checkpoint_sha != meta.get("archiveSha256"):
                raise CheckpointError("The dependency ZIP fails its authenticated inner digest.")
        elif artifact["id"] == BOOTSTRAP_ID:
            outer.replace(checkpoint_path)
            checkpoint_sha = expected
        else:
            raise CheckpointError("Checkpoint artifact has an unknown bundle format.")
    receipt = {
        "schema_version": 1, "repository": repo, "artifact_id": artifact["id"],
        "artifact_name": artifact["name"], "run_id": run["id"],
        "head_sha": run["head_sha"], "head_branch": run["head_branch"],
        "head_repository": run["head_repository"]["full_name"], "event": run["event"],
        "workflow_path": WORKFLOW_PATH, "artifact_sha256": expected,
        "checkpoint_sha256": checkpoint_sha,
        "created_at": artifact["created_at"], "expires_at": artifact["expires_at"],
        "verification": "GitHub run/repository identity and artifact digest; completed dependency records still require source/option/object validation",
    }
    receipt_path = out / "download-receipt.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a") as stream:
            stream.write(f"checkpoint_zip={checkpoint_path}\ncheckpoint_receipt={receipt_path}\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--branch", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--artifact-id", type=int)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    fetch(args.repository, args.branch, args.out, args.artifact_id, args.sha256)
