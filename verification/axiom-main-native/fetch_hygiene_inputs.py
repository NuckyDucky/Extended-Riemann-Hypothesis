"""Recover the exact original proof ZIPs from their authenticated preserved copy.

This authenticates input bytes, not a new AxiomMath theorem or provider result.
The ordinary native_gate.py checks still run on both original ZIPs afterward.
"""

import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import subprocess
from zipfile import ZipFile


REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
PRESERVED = {
    "id": 15972649133,
    "name": "dottie-reinforcement-hu-inputs-ec5d4d722fe263682385b25a12fa89e6c1c62bf2",
    "size_in_bytes": 587954143,
    "digest": "sha256:27a6c5763173003fd01fbba791538f42923560cd20d50901d74d53e949be68ba",
    "run_id": 47615311154,
    "head_sha": "ec5d4d722fe263682385b25a12fa89e6c1c62bf2",
}
ORIGINALS = {
    "hu-original-proof.zip": {
        "artifact_id": 15839238982, "bytes": 587803310,
        "sha256": "65a161f35aa265aebcd31f5cfe72aa51c89485fe22ff19d3f5c0ee53fb84bc80",
    },
    "hu-stable-proof-receipts.zip": {
        "artifact_id": 15843690701, "bytes": 2897,
        "sha256": "28ad7ca231219e714fa276aec93430b63f83c87dbddde506ac3a7fe8080a954f",
    },
}


def digest(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def metadata(endpoint, path):
    result = subprocess.check_output(["gh", "api", endpoint], text=True)
    value = json.loads(result)
    save(path, value)
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    output = options.output.resolve()
    output.mkdir()
    if os.environ.get("GITHUB_REPOSITORY", REPOSITORY) != REPOSITORY:
        raise ValueError("Unexpected repository for the authenticated original inputs.")
    base = f"repos/{REPOSITORY}/actions"
    job = metadata(f"{base}/jobs/145026803859", output / "original-job.json")
    if (job["id"] != 145026803859 or job["run_id"] != 47328804222
            or job["conclusion"] != "success"):
        raise ValueError("The original full-export kernel job is not the pinned successful job.")
    artifact = metadata(f"{base}/artifacts/{PRESERVED['id']}", output / "preserved-artifact.json")
    if (any(artifact[key] != PRESERVED[key] for key in ("id", "name", "size_in_bytes", "digest"))
            or artifact["expired"] is not False
            or artifact["workflow_run"]["id"] != PRESERVED["run_id"]
            or artifact["workflow_run"]["head_sha"] != PRESERVED["head_sha"]):
        raise ValueError("The preserved input artifact does not match its recorded identity.")
    bundle = output / "preserved-inputs.zip"
    with bundle.open("xb") as target:
        subprocess.run(["gh", "api", f"{base}/artifacts/{PRESERVED['id']}/zip"],
                       stdout=target, check=True)
    if (bundle.stat().st_size != PRESERVED["size_in_bytes"]
            or "sha256:" + digest(bundle) != PRESERVED["digest"]):
        raise ValueError("The preserved input download has different bytes.")
    with ZipFile(bundle) as archive:
        for name, expected in ORIGINALS.items():
            matches = [info for info in archive.infolist() if info.filename == name]
            if len(matches) != 1 or matches[0].file_size != expected["bytes"]:
                raise ValueError(f"The preserved artifact has an unexpected original member: {name}")
            destination = output / name
            with archive.open(matches[0]) as source, destination.open("xb") as target:
                shutil.copyfileobj(source, target, length=1024 * 1024)
            if destination.stat().st_size != expected["bytes"] or digest(destination) != expected["sha256"]:
                raise ValueError(f"The original ZIP bytes differ: {name}")
    save(output / "input-provenance.json", {
        "authenticatedInputBytes": True,
        "scope": "byte-identical recovery of the original ZIPs; no new theorem acceptance",
        "auditBranchCommit": os.environ.get("GITHUB_SHA"),
        "runId": os.environ.get("GITHUB_RUN_ID"),
        "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "originalRun": 47328804222, "originalJob": 145026803859,
        "preservedArtifact": PRESERVED, "originalZipFiles": ORIGINALS,
        "fetchDriverSha256": digest(Path(__file__)),
    })
    # The two byte-identical original ZIPs are retained; a second outer copy
    # would only duplicate the same half-gigabyte artifact payload.
    bundle.unlink()
    print("AXIOM_MAIN_ORIGINAL_INPUT_BYTES_AUTHENTICATED")


if __name__ == "__main__":
    main()
