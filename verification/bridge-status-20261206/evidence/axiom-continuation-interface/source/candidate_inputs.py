"""Authenticate one pinned, explicitly unaccepted AxiomMath candidate bundle."""

import argparse
from hashlib import file_digest
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import stat
import urllib.request
import zipfile

REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
REPOSITORY_ID = 1462104044
RUN_ID = 47628758082
RUN_ATTEMPT = 1
COMMIT = "fcd88b3c6002cd59b7a299378faf1ec61576ee72"
BRANCH = "audit/axiom-main-hygiene-20261206"
WORKFLOW = ".github/workflows/axiom-main-hygiene.yml"
ARTIFACT_ID = 15982458325
ARTIFACT_NAME = f"axiom-main-quarantined-{COMMIT}-1"
ARTIFACT_BYTES = 609026025
ARTIFACT_SHA256 = "17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370"
MANIFEST_SHA256 = "0e12c2ab46d905c1c7444786d7b0ebcec7680f179a05179345e339d90dfb539e"
CANDIDATE_SHA256 = "5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
VERSION = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {LEAN_COMMIT}, Release)"
CANDIDATE = "AxiomDedekindTransportedCandidate"
CHALLENGE = "AxiomDedekindStableChallenge"
PROTECTED = {
    "hygiene_checkpoint.py": "d37ed1c2fa87954f512242555b0daeef6026d0d2d2272bfab2c79a2847f4f94b",
    "axiom_main_gate.py": "6873029eb373ca43a242621973f7b968cfd3a9795ebcda107311f818a24f8654",
    "ReplayOne.lean": "a5d176344f37d521dc43b7d467406db7fb14da58b8b00d92a88ba210e33f903a",
    "AxiomDedekindStableChallenge.lean": "edfaa2f7bb7e8ec42565b30ce8add022f2396d281d3a9f980d5ad6f758ee3c46",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def check_metadata(artifact, run):
    require(artifact.get("id") == ARTIFACT_ID and artifact.get("name") == ARTIFACT_NAME,
            "Unexpected candidate artifact identity.")
    require(artifact.get("expired") is False and artifact.get("size_in_bytes") == ARTIFACT_BYTES,
            "The candidate artifact expired or its size changed.")
    require(artifact.get("digest") == "sha256:" + ARTIFACT_SHA256,
            "The GitHub candidate digest differs from the inspected artifact.")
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
            "The original diagnostic run provenance changed.")


class StripRedirectAuthorization(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        require(new_url.startswith("https://"), "Artifact redirect is not HTTPS.")
        redirected = super().redirect_request(request, fp, code, message, headers, new_url)
        if redirected is not None:
            for header in ("Authorization", "Cookie", "Proxy-Authorization"):
                redirected.remove_header(header)
        return redirected


def request(path):
    token = os.environ.get("GH_TOKEN")
    require(bool(token), "GH_TOKEN is required for the fixed GitHub artifact request.")
    url = f"https://api.github.com/repos/{REPOSITORY}/{path}"
    return urllib.request.Request(url, headers={
        "Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "erh-axiom-candidate-continuation",
    })


def api_json(path):
    with urllib.request.build_opener(StripRedirectAuthorization()).open(request(path), timeout=90) as response:
        return json.load(response)


def check_zip_members(archive):
    seen = set()
    total = 0
    for info in archive.infolist():
        path = PurePosixPath(info.filename)
        require(not path.is_absolute() and ".." not in path.parts and path.parts
                and "\\" not in info.filename and ":" not in path.parts[0],
                "Candidate ZIP has an unsafe member path.")
        canonical = str(path)
        require(canonical not in seen, "Candidate ZIP has duplicate member paths.")
        seen.add(canonical)
        kind = stat.S_IFMT(info.external_attr >> 16)
        require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "Candidate ZIP has a non-file member.")
        require(info.file_size <= 4 * 1024**3, "A candidate member exceeds the extraction bound.")
        total += info.file_size
    require(len(seen) <= 3000 and total <= 8 * 1024**3,
            "Candidate ZIP exceeds the bounded member count or expanded size.")


def verify_bundle(repo, work):
    manifest_path = work / "quarantine/hygiene-manifest.json"
    require(digest(manifest_path) == MANIFEST_SHA256, "The inspected candidate manifest changed.")
    manifest = read(manifest_path)
    require(manifest.get("auditBranchCommit") == COMMIT
            and manifest.get("runId") == str(RUN_ID) and manifest.get("runAttempt") == "1",
            "The sealed candidate manifest has another run identity.")
    checkpoint = read(work / "quarantine/candidate-checkpoint.json")
    require(checkpoint.get("accepted") is False
            and checkpoint.get("sourceIdentityChecksPassed") is True
            and checkpoint.get("kernelReplayCompleted") is True
            and checkpoint.get("exactTargetChecked") is False
            and checkpoint.get("independentReplayCompleted") is False
            and checkpoint.get("candidateModule") == CANDIDATE
            and checkpoint.get("expectedStatementName") == "AxiomDedekindStableChallenge.statement"
            and checkpoint.get("selectedDeclarations") == 113343
            and checkpoint.get("savedDeclarations") == 113343,
            "The candidate does not have the required original replay and source-identity evidence.")
    require(digest(work / "quarantine" / f"{CANDIDATE}.olean") == CANDIDATE_SHA256,
            "The original candidate object changed.")
    control = repo / "verification/axiom-main-native"
    for name, expected in PROTECTED.items():
        require(digest(control / name) == expected, f"Protected original checker/source changed: {name}")
    spec = importlib.util.spec_from_file_location("pinned_axiom_hygiene_checkpoint", control / "hygiene_checkpoint.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    # Preserve the original manifest/object/configuration/source gates. This
    # verifier cannot issue either of the original accepted provider receipts.
    module.verify(repo, work)
    return manifest


def fetch(repo, destination):
    destination.mkdir(parents=True, exist_ok=False)
    artifact = api_json(f"actions/artifacts/{ARTIFACT_ID}")
    run = api_json(f"actions/runs/{RUN_ID}/attempts/{RUN_ATTEMPT}")
    check_metadata(artifact, run)
    archive_path = destination / "original-candidate.zip"
    count = 0
    opener = urllib.request.build_opener(StripRedirectAuthorization())
    with opener.open(request(f"actions/artifacts/{ARTIFACT_ID}/zip"), timeout=180) as response:
        with archive_path.open("xb") as target:
            while chunk := response.read(1024 * 1024):
                count += len(chunk)
                require(count <= ARTIFACT_BYTES, "Candidate download exceeded its pinned size.")
                target.write(chunk)
    require(count == ARTIFACT_BYTES and digest(archive_path) == ARTIFACT_SHA256,
            "Candidate download differs from the inspected original ZIP.")
    work = destination / "bundle"
    work.mkdir()
    with zipfile.ZipFile(archive_path) as archive:
        check_zip_members(archive)
        archive.extractall(work)
    verify_bundle(repo, work)
    write(destination / "download-receipt.json", {
        "accepted": False, "providerIssued": False, "authenticatedCandidateBundle": True,
        "repository": REPOSITORY, "sourceRun": RUN_ID, "sourceCommit": COMMIT,
        "artifactId": ARTIFACT_ID, "artifactSha256": ARTIFACT_SHA256,
        "candidateSha256": CANDIDATE_SHA256, "manifestSha256": MANIFEST_SHA256,
        "artifactBytes": ARTIFACT_BYTES, "lean": VERSION, "mathlib": MATHLIB_COMMIT,
        "scope": "Authenticated continuation input, not an accepted theorem/provider receipt",
    })
    print("AXIOM_CONTINUATION_INPUT_AUTHENTICATED accepted=false")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    fetch(args.repo.resolve(), args.destination.resolve())
