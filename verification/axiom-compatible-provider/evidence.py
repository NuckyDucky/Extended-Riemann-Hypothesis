"""Authenticate carried proof evidence for the distinct Axiom compatibility provider.

This module preserves the old issuer and its failed archived-root comparisons.
Only provider.py can issue the new receipt, after fresh public-entry gates.
"""

from __future__ import annotations

from hashlib import file_digest, sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
REPOSITORY_ID = 1462104044
BRANCH = "audit/axiom-main-hygiene-20261206"
CONTINUATION_COMMIT = "570d4a570abc34ec38b1d79c7d9818ec9fc4f7e7"
BRIDGE_COMMIT = "f6c9f8d6dbba397de5c0ca087de2b599fd2fdf82"
CARRIED_LEDGER_COMMIT = "8745dbb4b941c9db8cac4363c6ec6c94edcaa319"
CARRIED_PROVENANCE_SHA256 = {
    "replay": "15fc6c82814dea4bbe43a122be50d2edefea97273beb1a5c7d5be8efe3350262",
    "interface": "95ab950d6b3601edf9baaed69899ebb6f8ab7e688112741cf39962a3ce683bcb",
}
CARRIED_FILES = {
    "replay": ("provenance.json", "result.json", "independent-candidate-replay.log",
               "independent-candidate-replay.resources.txt"),
    "interface": ("provenance.json", "result.json", "interface-main.log", "interface-main.resources.txt",
                  "interface-quantitative.log", "interface-quantitative.resources.txt",
                  "main/comparison.json", "main/axioms.json", "quantitative/comparison.json", "quantitative/axioms.json"),
}
CHALLENGE = "AxiomDedekindStableChallenge"
CANDIDATE = "AxiomDedekindTransportedCandidate"
ADAPTER = "AxiomDifferentiabilityCompatibility"
QUANTITATIVE = "DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing"
MAIN = "DedekindZetaZeroFree.Main"
FAMILIES = (CHALLENGE, CANDIDATE, ADAPTER, QUANTITATIVE, MAIN)
STATEMENT = CHALLENGE + ".statement"
OUTER = "DedekindZetaZeroFree.dedekindZeta_ne_zero"
INNER = "DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero"
ARCHIVED = {"main": "AxiomMainArchived." + OUTER, "quantitative": "AxiomMainArchived." + INNER}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXACT_MATCH = {"status": "match", "comparisonCompleted": True, "matches": True}
EXACT_MISMATCH = {"status": "mismatch", "comparisonCompleted": True, "matches": False}
MAIN_SOURCE_SHA256 = "832d4396b54bcda18eb310e8de4f9c8ff1dd2a2d8b3e328d123ea69bee7c075b"
ADAPTER_SHA256 = "15d16a6986ab26ff6d02d48fa704b7f00b64f88b2747bbf83e3f74bc918aed95"
BRIDGE_RECEIPT_SHA256 = "9a0024482403faa50ecdc73385913b565a4310e25c4a4a6f005502310f5eaf6d"
ROOT_PROOFS = {
    "originalMainProofExpr": "b8df32903f38494b4546913d77b70fc1030b9972e5fd55d0d484c19d800c0f34",
    "originalQuantitativeProofExpr": "0584d66f9f6dfbfd7d79c786e63f37b4f40d8bd4b84b7dd8e72fc69d31e7bb84",
}
ROOT_TYPE_SHA256 = "abaec5bd20e3d9362fe6c6cd54b00d1a048f445c4001f2cc646405954f16547f"
NATIVE_TYPE_SHA256 = "e2c74210359b85d12ef866b6bf3fb5a17008d2ef078b0d3f47153f9d1e043752"
ORIGINAL_LOG_SHA256 = "f6e55f76f1483a709295c4f8492a304bf067f088e203c73e43d4269bdf32bb17"
ORIGINAL_AUTH_SHA256 = "4ee98c1f4022f2dbc18f27a4fbc4bf368e702b43ad92536e6c904bcfc107b90f"
ORIGINAL_CHECKPOINT_SHA256 = "8428df316c6391713985f40fee8ee8f22063f7f6f1baf01b2f759ce7ba3148e4"
PROTECTED = {
    "verification/axiom-compatibility-bridge/bridge.py": "4616cc6da114ade07746ce279e8d3a12bc6699bdf66b273fb00c35219879c794",
    "verification/axiom-compatibility-bridge/AuditCompatibility.lean": "fde5fc3f04caa8bf75d152035565b56e2aa84544d2bbead6005fefdb4bb31a73",
    "verification/axiom-compatibility-bridge/AxiomDifferentiabilityCompatibility.lean": "731a67840aef6bb5e84ca2328db33efba85cb0e4fea23ca50ae43d39bf638b90",
    "verification/axiom-main-native/native_gate.py": "361a5b0ea466e5206c11bf103ee4985dd4f3eaaa5a2df4acdc074a411bf4c114",
    "verification/axiom-main-native/AxiomMainNativeReplay.lean": "1f34ff4ad2257a8ad010ed47aa1740d08d78fd8b93d227dc4ffd79a288356a76",
    "verification/axiom-main-native/AuditAxiomMain.lean": "3f9166024652d095cb39f2e01b9df31b7f31280aa54dd850afc03c2c21ed0a20",
    "verification/axiom-main-native/DedekindZetaZeroFree/Main.lean": MAIN_SOURCE_SHA256,
    "verification/axiom-main-native/DedekindZetaZeroFree/Nonvanishing/Mellin/Quantitative/DedekindZetaNonvanishing.lean": "9d8183d838822149f50a5e5409f4f6ea33a319d2e11b6ed5bd46b16d8e703c70",
}
ARTIFACTS = {
    "bridge": {
        "id": 16006072622, "bytes": 217222,
        "sha256": "5552d65bf81a2ab86545a9ffae31db72727b29e44795acd4e9ff6a531b6a22a2",
        "run": 47693277185, "commit": BRIDGE_COMMIT, "job": 146220541012,
        "jobConclusion": "success", "runConclusion": "success",
        "workflow": ".github/workflows/axiom-compatibility-bridge.yml",
        "name": "axiom-compatibility-diagnostics-" + BRIDGE_COMMIT + "-1",
    },
    "replay": {
        "id": 15986730864, "bytes": 47426,
        "sha256": "eef319757e0be9dc095ff81ef2d20bb76271d01bc4a9570683f7fa450e8ff647",
        "run": 47644316753, "commit": CONTINUATION_COMMIT, "job": 146065724119,
        "jobConclusion": "success", "runConclusion": "failure",
        "workflow": ".github/workflows/axiom-main-continuation.yml",
        "name": "axiom-candidate-continuation-replay-" + CONTINUATION_COMMIT + "-1",
    },
    "interface": {
        "id": 15985109165, "bytes": 61697,
        "sha256": "0759318da0f5dfcf343d2bb07e1efb9a3002921b1da722d2d1381259fc72ae6f",
        "run": 47644316753, "commit": CONTINUATION_COMMIT, "job": 146065724049,
        "jobConclusion": "failure", "runConclusion": "failure",
        "workflow": ".github/workflows/axiom-main-continuation.yml",
        "name": "axiom-candidate-continuation-interface-" + CONTINUATION_COMMIT + "-1",
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def string_hash(value):
    return sha256(value.encode()).hexdigest() if isinstance(value, str) else None


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def load_controls(repo):
    for relative, expected in PROTECTED.items():
        require(digest(repo / relative) == expected, "Protected original/verified control changed: " + relative)
    bridge = load_module("axiom_verified_compatibility", repo / "verification/axiom-compatibility-bridge/bridge.py")
    previous, auth, runner = bridge.load_original(repo)
    native = load_module("axiom_original_native_gate", repo / "verification/axiom-main-native/native_gate.py")
    return bridge, previous, auth, runner, native


def expected_legacy_entry(original, *, quantitative):
    """Adapt only the pinned module header and the checked quantitative proof.

    The authenticated challenge and adapter are ordinary Lean files. Both new
    entries must use that import mode; the protected originals remain intact.
    """
    old_imports = ("public import " + CHALLENGE + "\nimport AxiomDedekindTransportedProof"
                   if quantitative else "public import " + QUANTITATIVE)
    prefix = "module\n\n" + old_imports + "\n\n@[expose] public section\n\n"
    require(original.startswith(prefix)
            and original.splitlines().count("module") == 1
            and original.count("public import ") == 1
            and original.count("@[expose] public section") == 1,
            "The pinned entry no longer has its exact single module/import/section header.")
    body = original[len(prefix):]
    if quantitative:
        old_proof = ARCHIVED["quantitative"] + " K"
        require(body.count(old_proof) == 1,
                "The original quantitative source no longer has its exact single proof anchor.")
        body = body.replace(old_proof, ADAPTER + ".nativeQuantitative K", 1)
        imports = "import " + CHALLENGE + "\nimport " + ADAPTER
    else:
        imports = "import " + QUANTITATIVE
    return imports + "\n\n" + body


def verify_entry_sources(repo):
    old = repo / "verification/axiom-main-native"
    entries = HERE / "entries"
    for module, quantitative in ((QUANTITATIVE, True), (MAIN, False)):
        relative = Path(*module.split(".")).with_suffix(".lean")
        protected = "verification/axiom-main-native/" + relative.as_posix()
        require(digest(old / relative) == PROTECTED[protected],
                "Protected original entry changed: " + module)
        original = (old / relative).read_text(encoding="utf-8")
        expected = expected_legacy_entry(original, quantitative=quantitative)
        require((entries / relative).read_text(encoding="utf-8") == expected,
                "Entry changed beyond its exact import-mode/compatibility adaptation: " + module)


def source_manifest(repo):
    load_controls(repo)
    verify_entry_sources(repo)
    paths = [HERE / "AuditProvider.lean", HERE / "evidence.py", HERE / "provider.py", HERE / "README.md",
             repo / ".github/workflows/axiom-compatible-provider.yml"]
    paths += sorted((HERE / "entries").rglob("*.lean"))
    paths += sorted(p for p in (HERE / "carried").rglob("*") if p.is_file())
    paths += sorted(p for p in (HERE / "tests").rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    require(all(p.is_file() and not p.is_symlink() for p in paths), "Missing or symlinked source-bound input.")
    return {str(p.relative_to(repo)): digest(p) for p in sorted(set(paths))}


def check_artifact_metadata(spec, artifact, run, job):
    origin = artifact.get("workflow_run", {})
    require(artifact.get("id") == spec["id"] and artifact.get("name") == spec["name"]
            and artifact.get("size_in_bytes") == spec["bytes"] and artifact.get("expired") is False
            and artifact.get("digest") == "sha256:" + spec["sha256"], "Proof artifact identity, expiry, size or digest changed.")
    require(origin.get("id") == spec["run"] and origin.get("head_sha") == spec["commit"]
            and origin.get("head_branch") == BRANCH and origin.get("repository_id") == REPOSITORY_ID
            and origin.get("head_repository_id") == REPOSITORY_ID, "Proof artifact origin changed.")
    require(run.get("id") == spec["run"] and run.get("run_attempt") == 1
            and run.get("head_sha") == spec["commit"] and run.get("head_branch") == BRANCH
            and run.get("path") == spec["workflow"] and run.get("event") == "push"
            and run.get("status") == "completed" and run.get("conclusion") == spec["runConclusion"]
            and run.get("repository", {}).get("id") == REPOSITORY_ID
            and run.get("head_repository", {}).get("id") == REPOSITORY_ID, "Proof run provenance changed.")
    require(job.get("id") == spec["job"] and job.get("run_id") == spec["run"]
            and job.get("status") == "completed" and job.get("conclusion") == spec["jobConclusion"],
            "The exact carried proof job did not finish with its recorded conclusion.")


def fetch_artifact(label, destination, auth):
    require(label == "bridge", "Old continuation ZIPs are carried from pinned ledger members, not downloaded again.")
    spec = ARTIFACTS[label]
    destination.mkdir(parents=True, exist_ok=False)
    artifact = auth.api_json(f"actions/artifacts/{spec['id']}")
    run = auth.api_json(f"actions/runs/{spec['run']}/attempts/1")
    job = auth.api_json(f"actions/jobs/{spec['job']}")
    check_artifact_metadata(spec, artifact, run, job)
    archive_path = destination / "archive.zip"
    count = 0
    opener = urllib.request.build_opener(auth.StripRedirectAuthorization())
    with opener.open(auth.request(f"actions/artifacts/{spec['id']}/zip"), timeout=120) as response:
        with archive_path.open("xb") as target:
            while block := response.read(1024 * 1024):
                count += len(block)
                require(count <= spec["bytes"], "Proof artifact download exceeded its exact bound.")
                target.write(block)
    require(count == spec["bytes"] and digest(archive_path) == spec["sha256"], "Proof artifact ZIP bytes changed.")
    bundle = destination / "bundle"
    bundle.mkdir()
    with zipfile.ZipFile(archive_path) as archive:
        auth.check_zip_members(archive)
        require(len(archive.infolist()) <= 256 and sum(i.file_size for i in archive.infolist()) <= 64 * 1024**2,
                "Small proof evidence ZIP exceeded its expanded bound.")
        archive.extractall(bundle)
    write(destination / "provenance.json", {"artifact": artifact, "run": {
        k: run[k] for k in ("id", "run_attempt", "head_sha", "head_branch", "path", "event", "status", "conclusion")},
        "job": {k: job[k] for k in ("id", "run_id", "status", "conclusion")},
        "artifactBytesAuthenticated": True, "specification": spec,
        "membersSha256": {str(p.relative_to(bundle)): digest(p) for p in sorted(bundle.rglob("*")) if p.is_file()}})
    return bundle


def check_execution(execution, directory, label, expected_exit=0):
    require(execution.get("exitCode") == expected_exit and execution.get("timedOut") is False,
            "Required execution did not complete with its exact expected exit: " + label)
    require(execution.get("logSha256") == digest(directory / (label + ".log"))
            and execution.get("resourcesSha256") == digest(directory / (label + ".resources.txt")),
            "Raw execution log/resources differ from the carried receipt: " + label)


def check_common_continuation(result, auth, mode):
    require(result.get("accepted") is False and result.get("providerIssued") is False
            and result.get("mode") == mode and result.get("currentRun") == "47644316753"
            and result.get("currentCommit") == CONTINUATION_COMMIT
            and result.get("sourceRun") == auth.RUN_ID and result.get("sourceCommit") == auth.COMMIT
            and result.get("artifactId") == auth.ARTIFACT_ID and result.get("artifactSha256") == auth.ARTIFACT_SHA256
            and result.get("candidateSha256") == auth.CANDIDATE_SHA256
            and result.get("sourceManifestSha256") == auth.MANIFEST_SHA256
            and result.get("lean") == auth.VERSION and result.get("mathlib") == auth.MATHLIB_COMMIT
            and result.get("originalSourceIdentityEvidenceReused") is True,
            "Carried continuation is not bound to the exact original candidate.")


def validate_replay_result(result, log, auth):
    check_common_continuation(result, auth, "replay")
    execution = result.get("replayExecution", {})
    require(result.get("phasePassed") is True and result.get("independentCandidateReplayPassed") is True
            and result.get("independentReplayCheckedByThisJob") is True
            and result.get("exactInterfaceCheckedByThisJob") is False
            and execution.get("exitCode") == 0 and execution.get("timedOut") is False
            and result.get("exactReplayMarkerCount") == 1
            and log.splitlines().count("KERNEL_REPLAY " + CANDIDATE) == 1,
            "The later exact candidate replay did not pass its own gate.")


def validate_mismatch_result(result, auth):
    check_common_continuation(result, auth, "interface")
    require(result.get("phasePassed") is False and result.get("independentReplayCheckedByThisJob") is False
            and result.get("exactInterfaceCheckedByThisJob") is True and set(result.get("targets", {})) == set(ARCHIVED),
            "Both original completed root mismatches must remain recorded separately.")
    for label, name in ARCHIVED.items():
        record = result["targets"][label]
        comparison, axioms, execution = record.get("comparison", {}), record.get("axioms", {}), record.get("execution", {})
        require(record.get("target") == name and record.get("passed") is False
                and record.get("exactTypeMarkerCount") == 0 and execution.get("exitCode") == 1
                and execution.get("timedOut") is False
                and comparison.get("target") == name and comparison.get("expectedStatement") == STATEMENT
                and comparison.get("accepted") is False and comparison.get("providerIssued") is False
                and comparison.get("kernelExactComparison") == EXACT_MISMATCH
                and comparison.get("independentReplayCheckedByThisProcess") is False
                and comparison.get("standardAxiomsOnly") is True
                and axioms.get("target") == name and axioms.get("accepted") is False
                and axioms.get("providerIssued") is False and axioms.get("standardAxiomsOnly") is True
                and len(axioms.get("axioms", [])) == 3 and set(axioms.get("axioms", [])) == STANDARD,
                "An original mismatch was lost, weakened or relabelled: " + label)


def validate_continuations(replay, interface, auth, repo):
    r, i = read(replay / "result.json"), read(interface / "result.json")
    require(digest(replay / "result.json") == "a039ea9750970bc5fead45da84e402ecb06cce2bf7a3199bd5a0cda8a97a4ee2"
            and digest(interface / "result.json") == "524bfd7ce322774d8bba1f3e28a91be4c13d9b72a645d708c8ca3ad76bd17bc6",
            "The exact completed continuation receipts changed.")
    validate_replay_result(r, (replay / "independent-candidate-replay.log").read_text(), auth)
    check_execution(r["replayExecution"], replay, "independent-candidate-replay")
    validate_mismatch_result(i, auth)
    for label in ARCHIVED:
        record = i["targets"][label]
        require(read(interface / label / "comparison.json") == record["comparison"]
                and read(interface / label / "axioms.json") == record["axioms"], "Raw mismatch/axiom leaves changed.")
        check_execution(record["execution"], interface, "interface-" + label, 1)
    for folder in (replay, interface):
        provenance = read(folder / "provenance.json")
        require(provenance["files"]["original-hygiene-manifest.json"] == auth.MANIFEST_SHA256,
                "Carried evidence references a different original sealed candidate.")
        for name, expected in read(folder / "result.json")["driverSha256"].items():
            require(Path(name).name == name and digest(repo / "verification/axiom-main-continuation" / name) == expected,
                    "A carried original driver hash changed.")
    require(digest(repo / "verification/axiom-main-native/ReplayOne.lean") == auth.PROTECTED["ReplayOne.lean"],
            "The carried independent replay used a different checker.")
    return {"replay": r, "interface": i}


def validate_carried_evidence(repo, auth):
    inventory = {}
    for label, filenames in CARRIED_FILES.items():
        folder = HERE / "carried" / label
        require(digest(folder / "provenance.json") == CARRIED_PROVENANCE_SHA256[label],
                "The pinned durable artifact/file provenance changed.")
        provenance, spec = read(folder / "provenance.json"), ARTIFACTS[label]
        require(provenance.get("repository") == REPOSITORY and provenance.get("repositoryId") == REPOSITORY_ID
                and provenance.get("runId") == spec["run"] and provenance.get("runAttempt") == 1
                and provenance.get("jobId") == spec["job"] and provenance.get("sourceCommit") == spec["commit"]
                and provenance.get("artifactId") == spec["id"] and provenance.get("artifactZipSha256") == spec["sha256"]
                and provenance.get("artifactZipBytes") == spec["bytes"], "Retained proof provenance does not match its original artifact/run/job.")
        actual = {str(p.relative_to(folder)) for p in folder.rglob("*") if p.is_file() or p.is_symlink()}
        require(actual == set(filenames), "A carried proof member was omitted or unexpectedly added.")
        for name in filenames:
            file = folder / name
            require(not file.is_symlink(), "A carried proof member is a symlink.")
            actual_hash = digest(file)
            if name != "provenance.json":
                require(actual_hash == provenance["files"][name], "An exact retained original proof member changed.")
            inventory[label + "/" + name] = actual_hash
    result = validate_continuations(HERE / "carried/replay", HERE / "carried/interface", auth, repo)
    return {"ledgerCommit": CARRIED_LEDGER_COMMIT, "membersSha256": inventory,
            "originalArtifactProvenance": {label: ARTIFACTS[label] for label in CARRIED_FILES},
            "originalZipBytesRedownloaded": False,
            "authentication": "Exact retained original members and their pinned artifact/file provenance copied from the durable ledger; old outer ZIPs are not claimed to be redownloaded",
            "results": result}


def validate_bridge(bundle, bridge, previous, auth):
    require(digest(bundle / "compatibility-result.json") == BRIDGE_RECEIPT_SHA256,
            "The exact successful compatibility receipt changed.")
    result = read(bundle / "compatibility-result.json")
    require(result.get("currentRun") == "47693277185" and result.get("currentCommit") == BRIDGE_COMMIT
            and result.get("accepted") is False and result.get("providerIssued") is False
            and result.get("originalProviderGatesRun") is False
            and result.get("originalRelocatedRootDefinitionallyEqual") is False
            and result.get("originalRootDefinitionalMismatchesRechecked") is False
            and result.get("originalCandidateChanged") is False
            and all(result.get(key) is True for key in ("compatibilityVerified", "exactNativeWrapperTypeMatched",
                "checkedCompatibilityProofPassed", "adapterIndependentReplayPassed", "exactNativeWrappersAndAxiomsPassed"))
            and result.get("candidateSha256") == auth.CANDIDATE_SHA256
            and result.get("candidateManifestSha256") == auth.MANIFEST_SHA256
            and result.get("lean") == auth.VERSION and result.get("mathlib") == auth.MATHLIB_COMMIT,
            "The compatibility proof is incomplete or has another candidate/scope.")
    for name, execution in result["executions"].items():
        require(name in {"compile", "audit", "replay"}, "Unexpected compatibility execution.")
        check_execution(execution, bundle, name + "-compatibility")
    require(set(result["executions"]) == {"compile", "audit", "replay"}, "A compatibility execution gate was omitted.")
    bridge.validate_replay(result["executions"]["replay"], (bundle / "replay-compatibility.log").read_text())
    require((bundle / "audit-compatibility.log").read_text().splitlines().count(
        "AXIOM_COMPATIBILITY_AUDIT_COMPLETE targets=6 providerIssued=false") == 1,
        "The six-theorem compatibility audit marker is absent or ambiguous.")
    for name, expected in result["auditFilesSha256"].items():
        require(Path(name).name == name and digest(bundle / "audit" / name) == expected, "Compatibility audit bytes changed.")
    require(set(result["auditFilesSha256"]) == {"original-root-types.json", "inspected-prerequisites.json", "theorems.json", "audit-complete.json"},
            "The compatibility audit inventory changed.")
    roots = read(bundle / "audit/original-root-types.json")
    bridge.validate_roots(roots, previous)
    bridge.validate_prerequisites(read(bundle / "audit/inspected-prerequisites.json"))
    bridge.validate_audit(read(bundle / "audit/audit-complete.json"), read(bundle / "audit/theorems.json"))
    require(result.get("originalRootProofExprSha256") == ROOT_PROOFS
            and all(string_hash(roots.get(key)) == value for key, value in ROOT_PROOFS.items()),
            "An exact original Main or quantitative proof changed.")
    require(result.get("adapterObjectsSha256") == {ADAPTER + ".olean": ADAPTER_SHA256}
            and digest(bundle / "objects" / (ADAPTER + ".olean")) == ADAPTER_SHA256
            and sorted(p.name for p in (bundle / "objects").iterdir()) == [ADAPTER + ".olean"],
            "The actually replayed adapter object family changed.")
    for name, key in ((ADAPTER + ".lean", "proofSourceSha256"), ("AuditCompatibility.lean", "auditSourceSha256")):
        expected = PROTECTED["verification/axiom-compatibility-bridge/" + name]
        require(result.get(key) == expected and digest(bundle / "source" / name) == expected, "Compatibility source binding changed.")
    require(digest(bundle / "source/bridge.py") == PROTECTED["verification/axiom-compatibility-bridge/bridge.py"],
            "The completed compatibility gate source changed.")
    return result


def carried_original(repo, work, auth):
    manifest = auth.verify_bundle(repo, work)
    checkpoint_path = work / "quarantine/candidate-checkpoint.json"
    require(digest(checkpoint_path) == ORIGINAL_CHECKPOINT_SHA256
            and digest(work / "input/authenticated.json") == ORIGINAL_AUTH_SHA256
            and digest(work / "logs/transport.log") == ORIGINAL_LOG_SHA256,
            "Original full-map/root-identity/export evidence changed.")
    lines = (work / "logs/transport.log").read_text().splitlines()
    require(lines.count("AXIOM_MAIN_ORIGINAL_NATIVE_TYPE " + OUTER + " " + STATEMENT) == 1
            and lines.count("AXIOM_MAIN_QUARANTINED_CANDIDATE " + CANDIDATE + " accepted=false") == 1,
            "Original unrelocated signature or complete checked-candidate checkpoint marker missing.")
    challenge_log = work / "logs" / (CHALLENGE + ".replay.log")
    require(challenge_log.read_text().splitlines().count("KERNEL_REPLAY " + CHALLENGE) == 1,
            "The carried native challenge independent replay is missing or ambiguous.")
    require(manifest["sourceSha256"]["AxiomMainNativeReplay.lean"] == PROTECTED["verification/axiom-main-native/AxiomMainNativeReplay.lean"],
            "Original selection, constructor/recursor and both renamed-root identity checker changed.")
    return {"originalRun": auth.RUN_ID, "originalCommit": auth.COMMIT,
        "originalManifestSha256": auth.MANIFEST_SHA256, "originalCandidateSha256": auth.CANDIDATE_SHA256,
        "originalCheckpoint": read(checkpoint_path), "originalCheckpointSha256": ORIGINAL_CHECKPOINT_SHA256,
        "authenticatedOriginalInputReceiptSha256": ORIGINAL_AUTH_SHA256,
        "originalExportSha256": read(work / "input/authenticated.json")["originalExportSha256"],
        "originalInputProvenance": read(work / "input/authenticated.json"),
        "transportLogSha256": ORIGINAL_LOG_SHA256,
        "challengeReplayLogSha256": digest(challenge_log),
        "originalDriverSha256": manifest["sourceSha256"]["AxiomMainNativeReplay.lean"],
        "originalRelocationsSha256": manifest["files"]["quarantine/relocations.ndjson"],
        "originalSourceIdentityScope": "Both original Main and quantitative type/value identities checked after complete selected-map kernel replay by the pinned original driver; constructor/recursor selection unchanged",
        "originalProofChecksExecutedAgain": False,
        "candidateIndependentReplayAtCheckpoint": False,
        "laterIndependentReplayAttachedSeparately": True}


def object_family(directory, module):
    relative = Path(*module.split(".")).with_suffix(".olean")
    base = directory / relative
    require(base.is_file() and not base.is_symlink(), "Missing exact module object: " + module)
    allowed = [Path(str(base) + suffix) for suffix in ("", ".private", ".server")]
    actual = sorted(base.parent.glob(base.name + "*"))
    require(all(p in allowed and p.is_file() and not p.is_symlink() for p in actual),
            "Unexpected or symlinked module sidecar: " + module)
    return {str(p.relative_to(directory)): digest(p) for p in actual}


def dependency_object_family(directory, module):
    """Record kernel objects separately from the pinned Mathlib cache metadata.

    Mathlib Cache/IO.lean at 56a005855ea17e0b0958f73ec801ae140b0a1679
    includes .olean.hash and optional .olean.{private,server}.hash files.
    These are never accepted as Lean objects or allowed in a provider family.
    """
    base = directory / Path(*module.split(".")).with_suffix(".olean")
    require(base.is_file() and not base.is_symlink(), "Missing dependency object: " + module)
    objects = {Path(str(base) + suffix) for suffix in ("", ".private", ".server")}
    metadata = {Path(str(base) + suffix) for suffix in (".hash", ".private.hash", ".server.hash")}
    actual = sorted(base.parent.glob(base.name + "*"))
    require(all(p in objects | metadata and p.is_file() and not p.is_symlink() for p in actual),
            "Unexpected dependency object/cache metadata: " + module)
    return {
        "objectsSha256": {str(p.relative_to(directory)): digest(p) for p in actual if p in objects},
        "cacheMetadataSha256": {str(p.relative_to(directory)): digest(p) for p in actual if p in metadata},
    }


def family_manifest(directory, modules=FAMILIES):
    result = {name: object_family(directory, name) for name in modules}
    expected = {path for family in result.values() for path in family}
    actual = {str(p.relative_to(directory)) for p in directory.rglob("*") if p.is_file() or p.is_symlink()}
    require(actual == expected, "Provider staging has missing or unexplained object families/files.")
    return result


def copy_family(source, destination, module):
    for relative in object_family(source, module):
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        require(not target.exists(), "Refusing to overwrite a staged module object.")
        shutil.copyfile(source / relative, target)

