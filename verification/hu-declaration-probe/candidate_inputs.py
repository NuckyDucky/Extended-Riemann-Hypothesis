"""Authenticate one pinned, explicitly unaccepted Hu candidate bundle."""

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
RUN_ID = 47652015879
RUN_ATTEMPT = 1
COMMIT = "4e7285406df51c81dd7ee9b640ee03771d2f8767"
BRANCH = "audit/hu-native-hygiene-20261206"
WORKFLOW = ".github/workflows/hu-memory-repair.yml"
ARTIFACT_ID = 15995084375
ARTIFACT_NAME = f"hu-memory-quarantined-candidate-{COMMIT}-1"
ARTIFACT_BYTES = 760265548
ARTIFACT_SHA256 = "47938d7d180b10380bf3f583d9e20c7aba7db33b4ce52da834849ef4535761e2"
MANIFEST_SHA256 = "7674f160790091348673335821d4997fc119e613bba55b7d0f1b6a5f6a7a41d3"
CANDIDATE_SHA256 = "89c396476a097c498862ebd3c68c75f5d0c3c95f4e060a313153cc0a9ab31c22"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
VERSION = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {LEAN_COMMIT}, Release)"
CANDIDATE = "HuTransportedCandidate"
CHALLENGE = "HeckeStableChallenge"
PROTECTED = {
    "hygiene_checkpoint.py": "18a0339c66cacc9f74427a68348465bbeaf6b480d21198be436a53789e97f8f8",
    "native_gate.py": "db854883c2ab5e3282ead2d0857c7ce66ed8dd9f269acc7c5e4543963d2b6287",
    "ReplayOne.lean": "a5d176344f37d521dc43b7d467406db7fb14da58b8b00d92a88ba210e33f903a",
    "HeckeStableChallenge.lean": "0d42698e5a89be15ed15ca0eb76d4300f7d82a18ee85b5327bcfcb92125c5a55",
    "HeckeSevenEighthsSolution.lean": "8a850159a4f7211ae72a8db895d0315e3148afc641c39793b686a0162976a001",
    "HuNativeReplay.lean": "9ee4631deb12d7745b29a6e46151cb67f0e1fecc5055af820867844dc78281bb",
    "run-native-provider.sh": "2068bcc4a0ba903d3d254e4e045d8cb6641649685aaf416c08a29037f3ce11d3",
    "HYGIENE.md": "99fe4bba83d0383aacb6f76367f5dc0c1f01a101e0fe32d697028b89f7376e09"
}
CONFIGURATIONS = {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lake-manifest.json": "3cb1f8cd0b6af6bf1a5f7c9d11f5dd726eaf6cf2c23c5218db431f9f29037ac5",
    "lakefile.toml": "d42a54f2b6c4682f1c81ef4f5056447c3fb1553cd70902c022ed4ad58fa98e7f"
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
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "erh-hu-declaration-probe",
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


def verify_sources(repo):
    for name, expected in PROTECTED.items():
        require(digest(repo / "verification/hu-native" / name) == expected,
                "Protected original checker/source changed: " + name)
    for name, expected in CONFIGURATIONS.items():
        require(digest(repo / name) == expected, "Stable configuration changed: " + name)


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
            and checkpoint.get("expectedStatementName") == "HeckeSevenEighths.heckeL_zeroFreeStatement"
            and checkpoint.get("selectedDeclarations") == 139353
            and checkpoint.get("savedDeclarations") == 139392
            and checkpoint.get("relocatedDeclarations") == 139392
            and checkpoint.get("postReplayHelperAndAnchorChecksPassed") is True,
            "The candidate does not have the required original replay and source-identity evidence.")
    require(digest(work / "quarantine" / f"{CANDIDATE}.olean") == CANDIDATE_SHA256,
            "The original candidate object changed.")
    verify_sources(repo)
    control = repo / "verification/hu-native"
    spec = importlib.util.spec_from_file_location("pinned_hu_hygiene_checkpoint", control / "hygiene_checkpoint.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    # Preserve the original manifest/object/configuration/source gates. This
    # verifier cannot issue an accepted provider receipt.
    module.verify(repo, work)
    return manifest


def fetch(repo, destination):
    verify_sources(repo)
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
    print("HU_DECLARATION_INPUT_AUTHENTICATED accepted=false")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    fetch(args.repo.resolve(), args.destination.resolve())
