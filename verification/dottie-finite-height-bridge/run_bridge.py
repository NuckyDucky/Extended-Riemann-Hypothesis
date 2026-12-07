"""Compile the conditional finite-height bridge using authenticated completed inputs.

This job cannot issue the original Dottie/Hu provider or an unconditional height31
receipt. It reuses only completed records in one fixed archived dependency ZIP,
checks current source bytes/options/import closure, and freshly audits/replays the
new bridge. Its only acceptance file is accepted-conditional-bridge.json.
"""

import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import traceback
import zipfile


REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
REPOSITORY_ID = 1462104044
ORIGIN_RUN = 47617111445
ORIGIN_COMMIT = "f8ae4cd572e3d82591fd401023fb642fac98715c"
ORIGIN_BRANCH = "audit/paper-certificate-boundary-20261205"
ARTIFACT_ID = 15981995440
ARTIFACT_NAME = "dottie-certificate-reinforcement-checkpoint-" + ORIGIN_COMMIT
ARCHIVE_SHA256 = "8a87764d656c1729a22cc1591f5254b741ea368d1f32c702467d4fde507fe24a"
ARCHIVE_BYTES = 220005368
RECORDS_SHA256 = "4d2356d3288cc9ee4dc1c08f1723ff9166461c5300ff8325062a3e8d6b413e51"
MANIFEST_SHA256 = "2d9bca3c1e1eec8b2d3fb0f62eb4b51950fae580af9d787ae6329d5e39632412"
BASE_DRIVER_SHA256 = "ae39e7fa4efec6cf347c6d61662b73474cadb831389d13247caf28bad844fd2e"
BASE_DRIVER_RELATIVE_PATH = "verification/dottie-certificate-reinforcement/run_audit.py"
SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
ROOT = "DottieFiniteHeightBridge"
TARGETS = tuple("FieldTarget." + name for name in (
    "DottieFiniteHeightInput", "DottieFiniteHeightInput.ofCount",
    "DottieFiniteHeightInput.restrict", "DottieFiniteHeightInput.field_nonzero",
    "DottieFiniteHeightInput.zero_iff_base_off_line",
    "DottieFiniteHeightInput.fieldCertificate", "DottieFiniteHeightInput.baseCertificate",
    "DottieFiniteHeightInput.fieldCertificate_valid", "DottieFiniteHeightInput.weighted_samples",
    "DottieFiniteHeightInput.nonzero_via_weighted_samples",
))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest_bytes(data):
    return sha256(data).hexdigest()


def digest(path):
    h = sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def validate_origin(artifact, run):
    expected_artifact = {
        "id": ARTIFACT_ID, "name": ARTIFACT_NAME, "expired": False,
        "size_in_bytes": ARCHIVE_BYTES, "digest": "sha256:" + ARCHIVE_SHA256,
    }
    for key, value in expected_artifact.items():
        require(artifact.get(key) == value, "Checkpoint artifact identity changed: " + key)
    origin = artifact.get("workflow_run", {})
    for key, value in {"id": ORIGIN_RUN, "head_sha": ORIGIN_COMMIT,
                       "head_branch": ORIGIN_BRANCH, "repository_id": REPOSITORY_ID,
                       "head_repository_id": REPOSITORY_ID}.items():
        require(origin.get(key) == value, "Checkpoint origin changed: " + key)
    for key, value in {"id": ORIGIN_RUN, "head_sha": ORIGIN_COMMIT,
                       "head_branch": ORIGIN_BRANCH, "event": "push",
                       "path": ".github/workflows/dottie-certificate-reinforcement.yml",
                       "status": "completed", "conclusion": "failure"}.items():
        require(run.get(key) == value, "Checkpoint workflow identity changed: " + key)
    for key in ("repository", "head_repository"):
        require(run.get(key, {}).get("id") == REPOSITORY_ID and
                run.get(key, {}).get("full_name") == REPOSITORY,
                "Checkpoint repository identity changed: " + key)


def fetch_checkpoint(out):
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY,
            "This continuation is pinned to the source repository.")
    out.mkdir(parents=True, exist_ok=True)
    base = "repos/" + REPOSITORY + "/actions/"
    for name, endpoint in (("artifact.json", "artifacts/" + str(ARTIFACT_ID)),
                           ("run.json", "runs/" + str(ORIGIN_RUN))):
        with (out / name).open("wb") as stream:
            subprocess.run(["gh", "api", base + endpoint], stdout=stream, check=True)
    validate_origin(json.loads((out / "artifact.json").read_text()),
                    json.loads((out / "run.json").read_text()))
    archive = out / "checkpoint.zip"
    with archive.open("wb") as stream:
        subprocess.run(["gh", "api", base + "artifacts/" + str(ARTIFACT_ID) + "/zip"],
                       stdout=stream, check=True)
    require(archive.stat().st_size == ARCHIVE_BYTES and digest(archive) == ARCHIVE_SHA256,
            "Checkpoint archive bytes do not match the authenticated digest.")
    save(out / "download-receipt.json", {
        "repository": REPOSITORY, "run": ORIGIN_RUN, "headCommit": ORIGIN_COMMIT,
        "artifact": ARTIFACT_ID, "sha256": ARCHIVE_SHA256, "bytes": ARCHIVE_BYTES,
        "acceptedTheoremClaim": False,
    })


def checked_members(archive):
    members = {}
    for info in archive.infolist():
        name = info.filename
        path = PurePosixPath(name)
        require(name and name == path.as_posix() and "\\" not in name and not path.is_absolute() and
                all(part not in {"", ".", ".."} for part in path.parts),
                "Unsafe checkpoint member: " + name)
        require(name not in members, "Duplicate checkpoint member: " + name)
        require((info.external_attr >> 16) & 0o170000 != 0o120000,
                "Checkpoint symlinks are not permitted.")
        members[name] = info
    return members


def semantic_options(arguments):
    require(len(arguments) >= 4 and arguments[-4].startswith("--root=") and
            arguments[-3] == "-o", "Unrecognized recorded compiler invocation.")
    return [arg for arg in arguments[:-4] if not re.fullmatch(r"-[jM]\d+", arg)]


def current_options(entry):
    flags = [arg for arg in entry["args"] if not re.fullmatch(r"-[jM]\d+", arg)]
    if not any(arg == "--tstack" or arg.startswith("--tstack=") for arg in flags):
        flags.append("--tstack=65536")
    if entry["kind"] == "new-adapter":
        flags.append("-DwarningAsError=true")
    return flags


def matching_record(record, entry, source_imports):
    return (record["sourceSha256"] == digest(entry["source"]) and
            record["kind"] == entry["kind"] and record["imports"] == source_imports and
            semantic_options(record["compilerArguments"]) == current_options(entry))


def dependency_closed(candidates, planned, records):
    eligible = set(candidates)
    while True:
        remove = {name for name in eligible
                  if any(dep in planned and dep not in eligible for dep in records[name]["imports"])}
        if not remove:
            return eligible
        eligible -= remove


def restore(audit, checkpoint, base):
    validate_origin(json.loads((checkpoint / "artifact.json").read_text()),
                    json.loads((checkpoint / "run.json").read_text()))
    path = checkpoint / "checkpoint.zip"
    require(path.stat().st_size == ARCHIVE_BYTES and digest(path) == ARCHIVE_SHA256,
            "The checkpoint ZIP changed after download.")
    planned = audit.closure([ROOT])
    with zipfile.ZipFile(path) as archive:
        members = checked_members(archive)
        record_bytes = archive.read("reinforcement-evidence/build-records.json")
        manifest_bytes = archive.read("reinforcement-evidence/manifest.json")
        require(digest_bytes(record_bytes) == RECORDS_SHA256 and
                digest_bytes(manifest_bytes) == MANIFEST_SHA256,
                "The pinned completed-record or environment manifest changed.")
        records, manifest = json.loads(record_bytes), json.loads(manifest_bytes)
        require(len(records) == 1104, "Unexpected completed-module census.")
        require(manifest["auditedCommit"] == SOURCE_COMMIT and
                manifest["auditBranchCommit"] == ORIGIN_COMMIT,
                "The checkpoint source pins differ.")
        for key in ("lean", "mathlib", "lean-toolchainSha256", "lake-manifest.jsonSha256",
                    "lakefile.tomlSha256"):
            require(manifest[key] == audit.context[key], "Current configuration differs: " + key)
        candidates, excluded = set(), {}
        for name, entry in planned.items():
            if name == ROOT or name not in records:
                continue
            if matching_record(records[name], entry, base.imports(entry["source"])):
                candidates.add(name)
            else:
                excluded[name] = "current source, imports, kind, or semantic compiler options differ"
        eligible = dependency_closed(candidates, planned, records)
        for name in candidates - eligible:
            excluded[name] = "a project dependency is not eligible for reuse"
        auxiliary = {}
        for name in sorted(eligible):
            record = records[name]
            stem = "/".join(name.split("."))
            allowed = {stem + suffix for suffix in (".olean", ".olean.private", ".olean.server")}
            require(stem + ".olean" in record["objects"] and
                    set(record["objects"]) <= allowed, "Unexpected recorded object path: " + name)
            payloads = dict(record["objects"])
            # The old record schema hashes the olean pieces, not IR sidecars.
            # Sidecars are bound by the independently pinned whole-archive digest.
            # Their fresh individual hashes are retained in this continuation.
            for suffix in (".ir", ".ir.sig"):
                relative = stem + suffix
                member = "reinforcement-objects/" + relative
                if member in members:
                    payloads[relative] = digest_bytes(archive.read(member))
                    auxiliary[relative] = payloads[relative]
            for relative, expected in payloads.items():
                member = "reinforcement-objects/" + relative
                require(member in members, "Missing completed object: " + relative)
                data = archive.read(member)
                require(digest_bytes(data) == expected, "Completed object hash mismatch: " + relative)
                output = audit.objects / relative
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(data)
            audit.records[name] = dict(record, checkpointOrigin={
                "run": ORIGIN_RUN, "artifact": ARTIFACT_ID, "archiveSha256": ARCHIVE_SHA256,
                "currentSourceChecked": True,
            })
        save(audit.evidence / "checkpoint-restoration.json", {
            "restoredModuleCount": len(eligible), "restoredModules": sorted(eligible),
            "excludedRecords": excluded, "pendingModules": [n for n in planned if n not in eligible],
            "archiveSha256": ARCHIVE_SHA256, "recordsSha256": RECORDS_SHA256,
            "auxiliaryObjectSha256": auxiliary,
            "newBridgeObjectRestored": False, "oldAcceptanceReceiptsUsed": False,
            "acceptedTheoremClaim": False,
        })
    pending = audit.closure([ROOT])
    require(len(eligible) > 0 and len(pending) <= 8,
            "The expected checkpoint continuation is unavailable; refusing a large rebuild.")
    audit.context.update(freshRepoBuild=False, reusedProjectObjects=True,
                         restoredModuleCount=len(eligible), freshPendingModules=list(pending))
    audit.state("authenticated completed dependencies restored")


def load_base_driver(changes):
    """Authenticate the current reinforcement driver at its shared source path."""
    baseline = Path(changes) / BASE_DRIVER_RELATIVE_PATH
    require(baseline.is_file() and not baseline.is_symlink(),
            "The current reinforcement driver is missing or is a symlink.")
    require(digest(baseline) == BASE_DRIVER_SHA256, "The reviewed current base driver changed.")
    spec = importlib.util.spec_from_file_location("dottie_reinforcement_base", baseline)
    base = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    return base


def run(options):
    base = load_base_driver(options.changes)
    audit = base.Audit(options)
    audit.context["baseDriver"] = {
        "path": BASE_DRIVER_RELATIVE_PATH,
        "sha256": BASE_DRIVER_SHA256,
        "currentSharedDriverUsed": True,
    }
    try:
        audit.setup()
        control = options.changes / "verification/dottie-finite-height-bridge"
        source = control / "source" / (ROOT + ".lean")
        audit.add(ROOT, source, source.parent, "new-adapter")
        audit.context["scope"] = {
            "conditionalBridgeOnly": True,
            "inputs": "actual quadratic finite-height nonvanishing and actual class-factor count/line data",
            "output": "finite-height field nonvanishing and the existing rational weighted certificates",
            "height31InputsSupplied": False, "originalUnconditionalIntegrationAccepted": False,
            "fullReinforcementWorkflow": "unchanged and still requires the Hu provider and all later stages",
        }
        shutil.copytree(control / "source", audit.evidence / "bridge-source")
        restore(audit, options.checkpoint, base)
        audit.stage("ConditionalFiniteHeightBridge", [ROOT], TARGETS, [ROOT])
        receipt_path = audit.evidence / "stage-acceptance/ConditionalFiniteHeightBridge.json"
        receipt = json.loads(receipt_path.read_text())
        receipt.update(conditionalBridgeOnly=True, height31InputsSupplied=False,
                       originalUnconditionalIntegrationAccepted=False,
                       wholeRunAcceptance="This job accepts only its conditional bridge; the full Dottie integration is separate.")
        save(receipt_path, receipt)
        audit.command(["git", "diff", "--exit-code", "--", "lean-toolchain", "lake-manifest.json",
                       "lakefile.toml"], "fixed-config-unchanged")
        audit.state("conditional bridge accepted")
        save(audit.evidence / "accepted-conditional-bridge.json", {
            **audit.context, "accepted": True, "conditionalBridgeOnly": True,
            "height31InputsSupplied": False, "originalUnconditionalIntegrationAccepted": False,
            "targets": list(TARGETS), "axioms": audit.axioms,
            "independentReplayRoot": ROOT, "stageReceiptSha256": digest(receipt_path),
            "sourceSha256": digest(source), "objectSha256": digest(audit.objects / (ROOT + ".olean")),
        })
    except BaseException:
        (audit.evidence / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        audit.state("conditional bridge incomplete")
        raise


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    fetch = commands.add_parser("fetch")
    fetch.add_argument("--out", type=Path, required=True)
    audit = commands.add_parser("audit")
    for name in ("repo", "changes", "evidence", "objects", "checkpoint"):
        audit.add_argument("--" + name, type=Path, required=True)
    options = parser.parse_args()
    if options.command == "fetch":
        fetch_checkpoint(options.out)
    else:
        run(options)
