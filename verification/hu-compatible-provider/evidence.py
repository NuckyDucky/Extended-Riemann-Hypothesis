"""Authenticate completed Hu gates without pretending to execute them again."""

from __future__ import annotations

from collections import Counter
from hashlib import file_digest, sha256
import importlib.util
import json
from pathlib import Path
import sys
import urllib.request
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PINS_SHA256 = "939dc8aefe278aaf5c9c11483fb94df16817126a011a9c5d85962dd508af18e7"
PROTECTED = {
    "verification/hu-native-compatibility/bridge.py":
        "b325bd53d372cd7d71f18ed55fd0ce8d176f95c8376c2a8b0e20217d3910dd6c",
    "verification/hu-native-compatibility/AuditCompatibility.lean":
        "052ca3c8f8b3a99a4984b43fcd679440663ec7ff4a3b582a063924b3d6975208",
    "verification/hu-native-compatibility/HuDifferentiabilityCompatibility.lean":
        "5fbe35babf3d454fca8d67d49da9245ec4871112342008cfc2b21a366509787b",
    "verification/hu-memory-repair/prepare_control.py":
        "6dc8561211512b9dd634de1377339c697b1011ff64470fe612afbb0987150582",
}
ENTRY_MODULE = "HeckeSevenEighthsSolution"
ENTRY = "HeckeSevenEighths.heckeL_zeroFree"
STATEMENT = "HeckeSevenEighths.heckeL_zeroFreeStatement"
ROOT = "HuArchived." + ENTRY
ADAPTER_MODULE = "HuDifferentiabilityCompatibility"
WRAPPER = ADAPTER_MODULE + ".nativeHecke"
FAMILIES = ["HeckeStableChallenge", "HuTransportedCandidate", ADAPTER_MODULE, ENTRY_MODULE]
HELPERS = ["HeckeSevenEighths." + n for n in ("HeckeCharacter", "IsUnramifiedAt", "primeValue", "coeff")]
AUXILIARIES = {"HeckeSevenEighths.HeckeCharacter._proof_1", "HeckeSevenEighths.primeValue._proof_1",
               *("HeckeSevenEighths.coeff._proof_" + str(i) for i in range(1, 4))}
COEFFICIENT_PROOFS = {"HeckeSevenEighths.coeff._proof_" + str(i) for i in range(1, 4)}
ANCHORS = ["NumberField.instCommRingAdeleRing", "NumberField.IdeleGroup.principalSubgroup",
           "IsDedekindDomain.HeightOneSpectrum.adicCompletion.instValuedWithZeroMultiplicativeInt",
           "NumberField.IdeleClassGroup.ofAdicCompletion"]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ROOT_PROOF_SHA256 = "b27f47f67ef6a41d1a3cbb28620a2a30201384908994e9effe56ffffb19ae400"
EXACT_MATCH = {"status": "match", "comparisonCompleted": True, "matches": True}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def text_hash(text):
    return sha256(text.encode()).hexdigest() if isinstance(text, str) else None


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temp.replace(path)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def load_protected(repo):
    for relative, expected in PROTECTED.items():
        path = repo / relative
        require(path.is_file() and not path.is_symlink() and digest(path) == expected,
                "Protected completed checker/source changed: " + relative)
    bridge = load("hu_completed_compatibility_bridge", repo / "verification/hu-native-compatibility/bridge.py")
    previous, auth, runner = bridge.load_original(repo)
    materializer = load("hu_original_source_guards", repo / "verification/hu-memory-repair/prepare_control.py")
    native = load("hu_original_native_gate", repo / "verification/hu-native/native_gate.py")
    original_entry = (repo / "verification/hu-native/HeckeSevenEighthsSolution.lean").read_text()
    expected_entry = original_entry.replace("import HuTransportedProof\n", "import " + ADAPTER_MODULE + "\n")
    expected_entry = expected_entry.replace("  " + ROOT + "\n", "  " + WRAPPER + "\n")
    require((HERE / "HeckeSevenEighthsSolution.lean").read_text() == expected_entry,
            "The canonical entry changed beyond its import and exact checked proof RHS.")
    require(digest(HERE / "input-pins.json") == PINS_SHA256, "Inspected evidence pins changed.")
    return bridge, previous, auth, runner, materializer, native


def pins():
    require(digest(HERE / "input-pins.json") == PINS_SHA256, "Inspected evidence pins changed.")
    result = read(HERE / "input-pins.json")
    require(result["schema"] == "hu-compatible-provider-input-pins-v1"
            and set(result["inputs"]) == {"original", "adapter"}, "Unexpected provider input schema.")
    return result


def check_metadata(record, artifact, run, job):
    fixed = pins()
    origin = artifact.get("workflow_run", {})
    require(artifact.get("id") == record["artifactId"] and artifact.get("name") == record["artifactName"]
            and artifact.get("expired") is False and artifact.get("size_in_bytes") == record["bytes"]
            and artifact.get("digest") == "sha256:" + record["sha256"], "Input artifact identity/bytes changed.")
    require(origin.get("id") == record["runId"] and origin.get("head_sha") == record["sourceCommit"]
            and origin.get("head_branch") == fixed["branch"]
            and origin.get("repository_id") == origin.get("head_repository_id") == fixed["repositoryId"],
            "Input artifact has a different source or repository.")
    require(run.get("id") == record["runId"] and run.get("run_attempt") == fixed["runAttempt"]
            and run.get("head_sha") == record["sourceCommit"] and run.get("head_branch") == fixed["branch"]
            and run.get("event") == "push" and run.get("path") == record["workflow"]
            and run.get("status") == "completed" and run.get("conclusion") == record["conclusion"]
            and run.get("repository", {}).get("id") == fixed["repositoryId"]
            and run.get("head_repository", {}).get("id") == fixed["repositoryId"],
            "Input workflow provenance or completed outcome changed.")
    require(job.get("id") == record["jobId"] and job.get("run_id") == record["runId"]
            and job.get("run_attempt") == fixed["runAttempt"] and job.get("head_sha") == record["sourceCommit"]
            and job.get("name") == record["jobName"] and job.get("status") == "completed"
            and job.get("conclusion") == record["conclusion"], "Exact completed input job changed.")


def verify_directory(directory, expected):
    actual = {str(p.relative_to(directory)) for p in directory.rglob("*") if p.is_file()}
    require(actual == set(expected), "Authenticated evidence file set is incomplete or unexplained.")
    for relative, expected_hash in expected.items():
        path = directory / relative
        require(not path.is_symlink() and path.resolve().is_relative_to(directory.resolve())
                and digest(path) == expected_hash, "Authenticated evidence file changed: " + relative)


def fetch(repo, destination):
    protected = load_protected(repo)
    _, _, auth, _, _, _ = protected
    destination.mkdir(parents=True, exist_ok=False)
    for label, record in pins()["inputs"].items():
        artifacts = auth.api_json(f"actions/runs/{record['runId']}/artifacts")["artifacts"]
        selected = [a for a in artifacts if a.get("id") == record["artifactId"]]
        require(len(selected) == 1, "Missing or ambiguous exact evidence artifact.")
        run = auth.api_json(f"actions/runs/{record['runId']}/attempts/1")
        jobs = auth.api_json(f"actions/runs/{record['runId']}/attempts/1/jobs")["jobs"]
        selected_jobs = [j for j in jobs if j.get("id") == record["jobId"]]
        require(len(selected_jobs) == 1, "Missing exact evidence job.")
        check_metadata(record, selected[0], run, selected_jobs[0])
        archive_path = destination / (label + ".zip")
        size = 0
        opener = urllib.request.build_opener(auth.StripRedirectAuthorization())
        with opener.open(auth.request(f"actions/artifacts/{record['artifactId']}/zip"), timeout=180) as response:
            with archive_path.open("xb") as target:
                while block := response.read(1024 * 1024):
                    size += len(block)
                    require(size <= record["bytes"], "Evidence download exceeded its pinned size.")
                    target.write(block)
        require(size == record["bytes"] and digest(archive_path) == record["sha256"],
                "Completed evidence ZIP does not match the inspected bytes.")
        directory = destination / label
        directory.mkdir()
        with ZipFile(archive_path) as archive:
            auth.check_zip_members(archive)
            archive.extractall(directory)
        verify_directory(directory, record["filesSha256"])
        write(destination / (label + "-download.json"), {"accepted": False, "providerIssued": False,
              "authenticated": True, "artifact": selected[0], "run": run, "job": selected_jobs[0],
              "archiveSha256": record["sha256"], "archiveBytes": size})
    original = verify_original(repo, destination / "original", protected)
    adapter = verify_adapter(destination / "adapter", protected)
    write(destination / "completed-inputs-checked.json", {"accepted": False, "providerIssued": False,
          "originalEvidenceAuthenticated": True, "adapterEvidenceAuthenticated": True,
          "candidateObjectsDownloadedByThisStep": False,
          "originalRun": original["sourceRun"], "adapterRun": adapter["sourceRun"]})
    print("HU_COMPATIBLE_PROVIDER_COMPLETED_EVIDENCE_AUTHENTICATED providerIssued=false")


def gate_lines(text, anchors_per_name):
    lines = text.splitlines()
    for prefix, expected in [
        ("HU_NATIVE_HELPER_PROOF_AGREEMENT ", AUXILIARIES),
        ("HU_NATIVE_COEFF_PROOF_AGREEMENT ", COEFFICIENT_PROOFS),
    ]:
        names = [line.removeprefix(prefix) for line in lines if line.startswith(prefix)]
        require(Counter(names) == Counter({name: 2 for name in expected}),
                "Every exact helper/auxiliary/coefficient gate is required before and after replay.")
    prefix = "HU_NATIVE_HELPER_AGREEMENT "
    require([line.removeprefix(prefix) for line in lines if line.startswith(prefix)] == HELPERS * 2,
            "The four public helper checks or their before/after order changed.")
    prefix = "HU_NATIVE_INSTANCE_ANCHOR "
    require(Counter(line.removeprefix(prefix) for line in lines if line.startswith(prefix))
            == Counter({name: anchors_per_name for name in ANCHORS}), "The complete four-anchor scope changed.")
    require(lines.count("HU_NATIVE_EXACT_COMPLETION_HOMOMORPHISM " + ANCHORS[-1]) == anchors_per_name,
            "The exact completion-homomorphism type/value/kernel check is missing.")
    require(not any(line.startswith("HU_NATIVE_EXACT_TYPE ") or line.startswith("HU_NATIVE_PROOF_REPLAY ")
                    for line in lines), "An old failed native comparison was presented as passed.")


def validate_helper_report(data, phase):
    records = data.get("declarations", [])
    require(data.get("schema") == "hu-helper-proof-agreement-v1" and data.get("phase") == phase
            and len(records) == 5 and {r.get("name") for r in records} == AUXILIARIES,
            "The actual five helper auxiliary records are incomplete.")
    for record in records:
        require(record.get("exactType") is True and record.get("exactValue") is True
                and record.get("exactLevelParameters") is True and record.get("relocated") is False
                and record.get("nativeOwner") == "HeckeStableChallenge",
                "An original helper type, value, universe or owner gate failed.")
        for variant in ("original", "renamed", "native"):
            require(all(isinstance(record.get(variant, {}).get(field), str)
                        and record[variant][field] for field in ("typeExpr", "valueExpr")),
                    "The actual original/renamed/native helper expressions are missing.")


def validate_mismatch(result):
    comparison = result.get("exactComparison", {})
    require(result.get("accepted") is False and result.get("providerIssued") is False
            and result.get("phase") == "candidate-inspection" and result.get("exitCode") == 1
            and result.get("timedOut") is False and result.get("passed") is False
            and result.get("exactTargetAndAxiomInspectionPassed") is False
            and comparison.get("status") == "mismatch" and comparison.get("comparisonCompleted") is True
            and comparison.get("matches") is False and comparison.get("accepted") is False
            and comparison.get("transportedTheorem") == ROOT
            and comparison.get("expectedStatementName") == STATEMENT,
            "The genuine completed original mismatch was erased or relabeled.")


def verify_original(repo, directory, protected):
    bridge, previous, auth, _, materializer, native = protected
    verify_directory(directory, pins()["inputs"]["original"]["filesSha256"])
    provider = directory / "hu-memory-provider"
    control = directory / "hu-memory-evidence"
    manifest = read(provider / "quarantine/hygiene-manifest.json")
    require(digest(provider / "quarantine/hygiene-manifest.json") == auth.MANIFEST_SHA256,
            "Original evidence refers to a different sealed candidate manifest.")
    provenance = read(control / "control-provenance.json")
    guards = materializer.check_source_guards((control / "original-control/HuNativeReplay.lean").read_text(),
                                              (control / "effective-control/HuNativeReplay.lean").read_text())
    require(provenance.get("sourceGuards") == guards and provenance.get("auditBranchCommit") == auth.COMMIT
            and provenance.get("runId") == str(auth.RUN_ID) and provenance.get("runAttempt") == "1",
            "Original constructor/closure/full-map/root/helper source guards are missing.")
    for filename, expected in manifest["sourceSha256"].items():
        require(digest(control / "effective-control" / filename) == expected,
                "The original effective checker source is not sealed: " + filename)
    for filename, expected in manifest["configurationSha256"].items():
        require(digest(control / filename) == expected, "Original configuration differs: " + filename)
    export = read(provider / "input/authenticated.json")
    stable = export.get("stableKernelReceipt", {})
    require(export.get("officialRun") == native.ORIGINAL_RUN and export.get("officialJob") == native.ORIGINAL_JOB
            and export.get("checkpointArtifact") == native.CHECKPOINT_ID
            and export.get("verdictArtifact") == native.VERDICT_ID
            and export.get("originalExportSha256") == native.EXPORT_SHA
            and export.get("originalExportBytes") == native.EXPORT_BYTES
            and stable.get("accepted") is True and stable.get("exitCode") == 0
            and stable.get("check") == "leanchecker --from-export" and stable.get("toolchain") == auth.VERSION
            and stable.get("exportSha256") == native.EXPORT_SHA and stable.get("exportBytes") == native.EXPORT_BYTES
            and stable.get("declarations") == [ENTRY, *HELPERS]
            and set(stable.get("axiomsInExport", [])) == STANDARD
            and stable.get("checkerOutputTail", "").splitlines() == ["Lean default kernel accepts the solution"]
            and export.get("namedReplayPhase", {}).get("exitCode") == 0,
            "The full original stable export and exact theorem/helper receipt are missing.")
    for log_name, count in (("interface.log", 1), ("transport.log", 2)):
        path = provider / log_name
        require(digest(path) == manifest["files"][log_name], "Original gate log differs from sealed candidate.")
        gate_lines(path.read_text(), count)
    require((provider / "interface.log").read_text().splitlines().count("HU_NATIVE_INTERFACE_AGREEMENT") == 1,
            "The original native helper interface did not complete.")
    transport = (provider / "transport.log").read_text().splitlines()
    require(transport.count("HU_NATIVE_PARSED declarations=255014") == 1
            and transport.count("HU_NATIVE_CLOSURE pass=12 selected=139353 relocated=139392") == 1
            and transport.count("HU_NATIVE_QUARANTINED_CANDIDATE HuTransportedCandidate accepted=false") == 1,
            "The original complete archive, closed selection, or saved candidate is missing.")
    checkpoint = read(provider / "quarantine/candidate-checkpoint.json")
    require(checkpoint.get("kernelReplayCompleted") is True and checkpoint.get("sourceIdentityChecksPassed") is True
            and checkpoint.get("postReplayHelperAndAnchorChecksPassed") is True
            and checkpoint.get("independentReplayCompleted") is False
            and checkpoint.get("accepted") is False and checkpoint.get("exactTargetChecked") is False
            and checkpoint.get("selectedDeclarations") == 139353
            and checkpoint.get("savedDeclarations") == checkpoint.get("relocatedDeclarations") == 139392,
            "The original post-replay identity checks or historical snapshot changed.")
    diagnostic = provider / "diagnostics"
    for phase in ("interface-before", "interface-after", "proof-before", "proof-after"):
        validate_helper_report(read(diagnostic / ("helper-proofs-" + phase + ".json")), phase)
    capsule = read(diagnostic / "original-witness-capsule.json")
    require(capsule.get("schema") == "hu-original-witness-capsule-v1"
            and capsule.get("accepted") is False and capsule.get("retainedDeclarations") == 14
            and capsule.get("originalDeclarations") == 255014
            and set(capsule.get("retainedNames", [])) == {ENTRY, *HELPERS, *AUXILIARIES, *ANCHORS}
            and set(capsule.get("allHelperProofNamesFromFullArchive", [])) == AUXILIARIES,
            "The original exact-witness retention scope differs.")
    for filename, count in (("selected-original-names.jsonl", 139353), ("relocated-original-names.jsonl", 139392)):
        names = [json.loads(line) for line in (diagnostic / filename).read_text().splitlines()]
        require(len(names) == len(set(names)) == count and all(isinstance(name, str) for name in names),
                "The exact original construction name set is incomplete or ambiguous.")
    layouts = {}
    for phase, selected, relocated in (("before", 0, 39), ("selected", 139353, 139392)):
        layout = read(diagnostic / ("constructor-layout-" + phase + ".json"))
        require(layout.get("schema") == "hu-constructor-layout-v1" and layout.get("phase") == phase
                and layout.get("accepted") is False and layout.get("selectedDeclarations") == selected
                and layout.get("relocatedNames") == relocated and len(layout.get("declarations", [])) == 12
                and {x.get("parent") for x in layout.get("families", [])} == {"MulEquivClass", "AddEquivClass"},
                "The actual constructor/relocation diagnostic was omitted.")
        layouts[phase] = layout["families"]  # Incompatible families are relocated; these flags need not all be true.
    replay = diagnostic / "candidate-independent-replay"
    continuation = read(replay / "continuation-manifest.json")
    require(continuation.get("accepted") is False
            and continuation.get("checkpointManifestSha256") == auth.MANIFEST_SHA256
            and continuation.get("originalAuditCommit") == auth.COMMIT
            and continuation.get("currentDriverSha256") == continuation.get("originalDriverSha256")
            == manifest["sourceSha256"]["HuNativeReplay.lean"]
            and continuation.get("lean") == auth.VERSION and continuation.get("mathlib") == auth.MATHLIB_COMMIT,
            "Later independent replay is not bound to the exact candidate/source manifest.")
    result = read(replay / "diagnostic-result.json")
    require(result.get("accepted") is False and result.get("providerIssued") is False
            and result.get("phase") == "candidate-replay" and result.get("exitCode") == 0
            and result.get("timedOut") is False and result.get("passed") is True
            and result.get("independentCandidateReplayPassed") is True
            and result.get("logSha256") == digest(replay / "candidate-replay.log")
            and (replay / "candidate-replay.log").read_text().splitlines() == ["KERNEL_REPLAY HuTransportedCandidate"],
            "The later independent exact candidate replay did not complete.")
    challenge_log = provider / "logs/HeckeStableChallenge.replay.log"
    require(digest(challenge_log) == manifest["files"]["logs/HeckeStableChallenge.replay.log"]
            and challenge_log.read_text().splitlines().count("KERNEL_REPLAY HeckeStableChallenge") == 1,
            "The exact native challenge independent replay is missing.")
    mismatch = read(diagnostic / "fresh-candidate-inspection/diagnostic-result.json")
    validate_mismatch(mismatch)
    require(mismatch["logSha256"] == digest(diagnostic / "fresh-candidate-inspection/candidate-inspection.log"),
            "The original completed mismatch log changed.")
    return {"sourceRun": auth.RUN_ID, "sourceJob": 146090129672, "sourceCommit": auth.COMMIT,
            "carriedForward": True, "freshOriginalWitnessChecksPerformed": False,
            "capsuleContainsReusableConstantInfoValues": False, "originalDeclarations": 255014,
            "selectedOriginals": 139353, "savedDeclarations": 139392, "sourceGuards": guards,
            "rootTypeAndValueIdentity": "Authenticated original verifyRenamedIdentity completed before the saved candidate",
            "publicHelpers": HELPERS, "coefficientProofs": sorted(COEFFICIENT_PROOFS),
            "auxiliaryProofsBeforeAndAfter": sorted(AUXILIARIES), "instanceAnchors": ANCHORS,
            "exactCompletionHomomorphism": ANCHORS[-1], "actualConstructorLayouts": layouts,
            "originalFullMapKernelReplayPassed": True, "laterIndependentCandidateReplayPassed": True,
            "challengeIndependentReplayPassed": True, "originalRelocatedRootDefinitionallyEqual": False,
            "originalNativeComparison": {"status": "mismatch", "comparisonCompleted": True, "matches": False},
            "originalIssuerPassed": False, "originalCheckpointIndependentReplayCompleted": False,
            "sourceExportSha256": native.EXPORT_SHA, "sourceExportBytes": native.EXPORT_BYTES,
            "stableFullExportReceiptArtifact": native.VERDICT_ID,
            "inputArtifact": {k: v for k, v in pins()["inputs"]["original"].items() if k != "filesSha256"},
            "evidenceFilesSha256": pins()["inputs"]["original"]["filesSha256"]}


def verify_adapter(directory, protected):
    bridge, previous, auth, _, _, _ = protected
    record = pins()["inputs"]["adapter"]
    verify_directory(directory, record["filesSha256"])
    result = read(directory / "compatibility-result.json")
    require(result.get("accepted") is False and result.get("providerIssued") is False
            and result.get("originalProviderGatesRun") is False
            and result.get("originalRelocatedRootDefinitionallyEqual") is False
            and result.get("originalCandidateChanged") is False
            and result.get("currentRun") == str(record["runId"])
            and result.get("currentCommit") == record["sourceCommit"]
            and result.get("candidateManifestSha256") == auth.MANIFEST_SHA256
            and result.get("candidateSha256") == auth.CANDIDATE_SHA256
            and result.get("candidateArtifactSha256") == auth.ARTIFACT_SHA256
            and result.get("originalRootProofExprSha256") == ROOT_PROOF_SHA256,
            "Successful adapter receipt has another source/candidate or claims original issuer success.")
    required = ("compatibilityVerified", "actualIffRhsPreflightPassed", "exactNativeWrapperTypeMatched",
                "checkedCompatibilityProofPassed", "adapterIndependentReplayPassed",
                "independentAdapterReplayPassed", "exactNativeWrappersAndAxiomsPassed")
    require(all(result.get(key) is True for key in required), "The compatibility proof has an incomplete gate.")
    inputs = read(directory / "preflight/iff-inputs.json")
    bridge.validate_preflight(inputs, read(directory / "preflight/iff-rhs-inputs.json"),
                              read(directory / "preflight/iff-rhs-comparison.json"))
    bridge.validate_prerequisites(read(directory / "audit/inspected-prerequisites.json"), inputs)
    for folder in ("preflight", "audit"):
        roots = read(directory / folder / "original-root-types.json")
        previous.validate_roots(roots)
        require(text_hash(roots.get("originalRootProofExpr")) == ROOT_PROOF_SHA256,
                "The completed adapter did not retain the exact original root proof.")
        require(result[folder + "FilesSha256"] == {p.name: digest(p) for p in (directory / folder).iterdir()},
                "Completed compatibility audit/preflight file hashes changed.")
    theorems = read(directory / "audit/theorems.json")
    bridge.validate_audit(read(directory / "audit/audit-complete.json"), theorems)
    for phase, label in (("preflight", "preflight-iff"), ("compile", "compile-compatibility"),
                         ("audit", "audit-compatibility"), ("replay", "replay-compatibility")):
        execution = result.get("executions", {}).get(phase, {})
        require(execution.get("exitCode") == 0 and execution.get("timedOut") is False
                and execution.get("logSha256") == digest(directory / (label + ".log"))
                and execution.get("resourcesSha256") == digest(directory / (label + ".resources.txt")),
                "A completed compatibility compile/audit/replay result is missing or changed.")
    bridge.validate_replay(result["executions"]["replay"], (directory / "replay-compatibility.log").read_text())
    require(result["adapterObjectsSha256"] == {p.name: digest(p) for p in (directory / "objects").iterdir()},
            "The independently replayed adapter object family changed.")
    return {"sourceRun": record["runId"], "sourceJob": record["jobId"], "sourceCommit": record["sourceCommit"],
            "carriedForward": True, "freshAdapterCompilationPerformed": False,
            "actualIffRhsPreflightPassed": True, "exactNativeWrapperTypeMatched": True,
            "checkedCompatibilityProofPassed": True, "adapterIndependentReplayPassed": True,
            "originalRootProofExprSha256": ROOT_PROOF_SHA256,
            "adapterObjectsSha256": result["adapterObjectsSha256"],
            "proofSourceSha256": result["proofSourceSha256"], "auditSourceSha256": result["auditSourceSha256"],
            "executions": result["executions"], "theoremExpressionSha256": {
                row["name"]: {field: text_hash(row[field]) for field in ("typeExpr", "proofExpr")}
                for row in theorems},
            "inputArtifact": {k: v for k, v in record.items() if k != "filesSha256"},
            "evidenceFilesSha256": record["filesSha256"]}
