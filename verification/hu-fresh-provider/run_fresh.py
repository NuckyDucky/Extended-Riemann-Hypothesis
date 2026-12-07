"""Fresh Hu transport, compatibility proof and native provider in one campaign.

The original portable proof export is a source input. No previously accepted
Hu candidate, adapter or native object is downloaded or imported. Foundation
dependencies must have been built from source in this exact workflow run.
"""

from __future__ import annotations

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
from hashlib import file_digest, sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import traceback


HERE = Path(__file__).resolve().parent
CONTROL_REPO = HERE.parents[1]
PINS_SHA256 = "aed102a9489741f7bea0d87f61d3194e4154fb6116aae2666a6cb09eace0b757"
FAMILIES = ("HeckeStableChallenge", "HuTransportedCandidate", "HuDifferentiabilityCompatibility", "HeckeSevenEighthsSolution")
ENTRY = "HeckeSevenEighths.heckeL_zeroFree"
STATEMENT = "HeckeSevenEighths.heckeL_zeroFreeStatement"
WRAPPER = "HuDifferentiabilityCompatibility.nativeHecke"
ROOT = "HuArchived." + ENTRY
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SUFFIXES = (".olean", ".olean.private", ".olean.server")
CANDIDATE_GATES = ("freshChallengeCompiled", "freshChallengeIndependentReplayPassed", "originalExportAuthenticated",
                   "freshOriginalHelperInterfacePassed", "freshFullSelectedMapKernelReplayPassed",
                   "freshOriginalRootTypeAndProofIdentityPassed", "freshHelperAuxiliaryAnchorChecksPassed",
                   "freshCandidateSealed", "freshNativeMismatchObserved", "freshCandidateIndependentReplayPassed")
PROVIDER_GATES = ("freshActualIffPreflightPassed", "freshAdapterCompiled", "freshAdapterTypeAxiomAuditPassed",
                  "freshAdapterIndependentReplayPassed", "freshNativeEntryCompiled", "freshNativeTypeAxiomDependencyAuditPassed",
                  "freshNativeEntryIndependentReplayPassed", "completeObjectManifestVerified")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def unique(pairs):
    result = {}
    for name, value in pairs:
        require(name not in result, "Duplicate JSON key: " + name)
        result[name] = value
    return result


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write("\n")
    temporary.replace(path)


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def checked_file(root, relative, expected=None):
    root, relative = Path(root), Path(relative)
    require(root.is_dir() and not root.is_symlink(), "Missing or unsafe fresh evidence root.")
    require(not relative.is_absolute() and relative.parts and ".." not in relative.parts,
            "Unsafe relative path in fresh evidence.")
    path = root / relative
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root.resolve()),
            "Missing or unsafe fresh evidence file: " + str(relative))
    for parent in path.parents:
        if parent == root:
            break
        require(not parent.is_symlink(), "Symlink parent in fresh evidence.")
    if expected is not None:
        require(digest(path) == expected, "Fresh evidence bytes changed: " + str(relative))
    return path


def file_manifest(root):
    require(root.is_dir() and not root.is_symlink(), "Missing or unsafe fresh evidence directory.")
    paths = sorted(root.rglob("*"))
    require(all(not path.is_symlink() and (path.is_file() or path.is_dir()) for path in paths),
            "Fresh evidence contains a link or special file.")
    return {path.relative_to(root).as_posix(): {"sha256": digest(path), "bytes": path.stat().st_size}
            for path in paths if path.is_file()}


def verify_manifest(root, manifest):
    require(file_manifest(root) == manifest, "Fresh artifact file set, bytes or sizes changed.")


def pins():
    path = checked_file(HERE, "source-pins.json", PINS_SHA256)
    result = read(path)
    require(result.get("schema") == "hu-fresh-source-pins-v1", "Unexpected fresh Hu source-pin schema.")
    return result


def source_binding(repo, fixed):
    for relative, expected in fixed["sourcesSha256"].items():
        checked_file(CONTROL_REPO, relative, expected)
    for relative, expected in fixed["configurationSha256"].items():
        checked_file(repo, relative, expected)
    if os.environ.get("GITHUB_SHA"):
        require(subprocess.check_output(["git", "-C", str(CONTROL_REPO), "rev-parse", "HEAD"], text=True).strip()
                == os.environ["GITHUB_SHA"], "Fresh control sources are not the workflow checkout.")
    return {"proofAndCheckerSourcesSha256": fixed["sourcesSha256"],
            "configurationSha256": fixed["configurationSha256"],
            "freshRunnerSha256": digest(Path(__file__)), "sourcePinsSha256": PINS_SHA256,
            "foundationVerifierSha256": digest(checked_file(CONTROL_REPO, "verification/full-rebuild/environment.py"))}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


@contextmanager
def validators(repo, control):
    """Load only unchanged semantic validators; never invoke historical artifact gates."""
    names = ("evidence", "hu_fresh_issuer", "hu_fresh_bridge", "hu_fresh_probe", "hu_fresh_native",
             "hu_fresh_hygiene", "hu_fresh_materializer", "hu_fresh_progress")
    old_modules, old_path = {name: sys.modules.get(name) for name in names}, sys.path[:]
    old_bytecode = sys.dont_write_bytecode
    try:
        sys.dont_write_bytecode = True
        e = load("evidence", CONTROL_REPO / "verification/hu-compatible-provider/evidence.py")
        issuer = load("hu_fresh_issuer", CONTROL_REPO / "verification/hu-compatible-provider/provider.py")
        bridge = load("hu_fresh_bridge", CONTROL_REPO / "verification/hu-native-compatibility/bridge.py")
        probe = load("hu_fresh_probe", CONTROL_REPO / "verification/hu-declaration-probe/probe.py")
        native = load("hu_fresh_native", control / "native_gate.py")
        hygiene = load("hu_fresh_hygiene", control / "hygiene_checkpoint.py")
        materializer = load("hu_fresh_materializer", CONTROL_REPO / "verification/hu-memory-repair/prepare_control.py")
        progress = load("hu_fresh_progress", CONTROL_REPO / "verification/hu-memory-repair/preserve_progress.py")
        yield e, issuer, bridge, probe, native, hygiene, materializer, progress
    finally:
        sys.dont_write_bytecode = old_bytecode
        sys.path[:] = old_path
        for name, old in old_modules.items():
            if old is None:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = old


def foundation(repo, receipt, dependency_objects, fixed):
    path = checked_file(CONTROL_REPO, "verification/full-rebuild/environment.py")
    module = load("hu_fresh_foundation_environment", path)
    value = module.verify_fresh_environment(repo, receipt, dependency_objects)
    require(value.get("accepted") is True and value.get("mathlibCommit") == fixed["mathlibCommit"],
            "Fresh foundation has not passed its source/pin/object gates.")
    require(str(value.get("runId")) == os.environ.get("GITHUB_RUN_ID")
            and str(value.get("runAttempt")) == os.environ.get("GITHUB_RUN_ATTEMPT")
            and value.get("workflowSha") == os.environ.get("GITHUB_SHA"),
            "Foundation belongs to another workflow run or attempt.")
    require(fixed["leanCommit"] in value.get("leanVersion", "")
            and value.get("sourceCommit") == fixed["canonicalConfigurationCommit"],
            "Foundation source or compiler differs from the unchanged Hu environment.")
    paths = value.get("leanPath", "").split(os.pathsep)
    require(paths and all(path and Path(path).is_absolute() and Path(path).is_dir() for path in paths),
            "Foundation did not provide absolute fresh import directories.")
    require(len(paths) == len(set(paths)), "Duplicate foundation import directory.")
    for directory in map(Path, paths):
        for module_name in (*FAMILIES, "HuTransportedProof"):
            require(not any(directory.glob(module_name + ".olean*")),
                    "Foundation contains a prior Hu object: " + module_name)
    return value


def foundation_identity(value):
    return {key: value[key] for key in ("runId", "runAttempt", "workflowSha", "sourceCommit",
                                      "receiptSha256", "leanVersion", "mathlibCommit", "packageRevisions")}


def execution_identity(value, fixed):
    require(os.environ.get("GITHUB_REPOSITORY") == fixed["repository"], "Unexpected campaign repository.")
    return {"repository": fixed["repository"], "runId": int(value["runId"]),
            "runAttempt": int(value["runAttempt"]), "workflowSha": value["workflowSha"],
            "sourceCommit": value["sourceCommit"]}


def lean_environment(value, objects):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=value["leanPrefix"],
               LEAN_PATH=os.pathsep.join([*(str(path) for path in objects), value["leanPath"]]))
    env.pop("LEAN_SRC_PATH", None)
    return env


class Runner:
    def __init__(self, repo, output, report, result_name, max_seconds):
        self.repo, self.output, self.report = repo, output, report
        self.result = output / result_name
        self.deadline = time.monotonic() + max_seconds
        (output / "commands").mkdir(parents=True, exist_ok=False)

    def checkpoint(self):
        write(self.result, self.report)

    def command(self, label, args, env, seconds):
        require(label not in self.report["executions"], "A fresh phase may execute only once: " + label)
        seconds = min(seconds, int(self.deadline - time.monotonic()))
        require(seconds > 0, "Fresh phase budget exhausted before " + label)
        log, resources = self.output / "commands" / (label + ".log"), self.output / "commands" / (label + ".resources.txt")
        started, monotonic = utc_now(), time.monotonic()
        print("HU_FRESH_PHASE " + label, flush=True)
        timed_out = False
        with log.open("x", encoding="utf-8") as stream:
            with subprocess.Popen(["/usr/bin/time", "-v", "-o", str(resources), *map(str, args)],
                                  cwd=self.repo, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                  start_new_session=True) as process:
                try:
                    code = process.wait(timeout=seconds)
                except BaseException as error:
                    try:
                        os.killpg(process.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        try:
                            os.killpg(process.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        process.wait()
                    if isinstance(error, subprocess.TimeoutExpired):
                        code, timed_out = 124, True
                    else:
                        raise
        result = {"args": list(map(str, args)), "exitCode": code, "timedOut": timed_out,
                  "seconds": time.monotonic() - monotonic, "timeoutSeconds": seconds,
                  "startedUTC": started, "finishedUTC": utc_now(),
                  "log": log.relative_to(self.output).as_posix(), "logSha256": digest(log),
                  "resources": resources.relative_to(self.output).as_posix(), "resourcesSha256": digest(resources),
                  "leanPath": env.get("LEAN_PATH"), "leanSysroot": env.get("LEAN_SYSROOT"),
                  "executionIdentity": self.report["executionIdentity"], "jobKey": os.environ.get("GITHUB_JOB")}
        self.report["executions"][label] = result
        self.checkpoint()
        return result

    def passed(self, label):
        row = self.report["executions"][label]
        if row["exitCode"] != 0 or row["timedOut"]:
            tail = (self.output / row["log"]).read_text(errors="replace")[-12000:]
            print(tail, flush=True)
            raise ValueError("Fresh phase failed: " + label)

    def log(self, label):
        return (self.output / self.report["executions"][label]["log"]).read_text()


# Lake/Lean may leave compiler metadata beside checked .olean objects. Such
# metadata is never a kernel object or a substitute for an expected family.
# Keep its original bytes in the candidate payload manifest; do not count it
# as a checked proof or allow a foreign .olean module into LEAN_PATH.
def compiler_metadata_names(modules):
    names = {}
    for module in (*modules, "HuTransportedProof"):
        for suffix in (".ilean", ".ilean.hash", ".olean.hash",
                       ".olean.private.hash", ".olean.server.hash"):
            names[module + suffix] = module
    return names


def object_family(directory, module):
    paths = sorted(directory.glob(module + ".olean*"))
    allowed = {module + suffix for suffix in SUFFIXES}
    metadata = compiler_metadata_names((module,))
    require(any(path.name == module + ".olean" for path in paths), "Missing fresh base object: " + module)
    require(all(path.is_file() and not path.is_symlink() for path in paths),
            "Unsafe fresh object family member: " + module)
    require(all(path.name in allowed or path.name in metadata for path in paths),
            "Unexpected fresh object sidecar: " + str(sorted(path.name for path in paths if
                                                             path.name not in allowed and path.name not in metadata)))
    return {path.name: {"sha256": digest(path), "bytes": path.stat().st_size}
            for path in paths if path.name in allowed}


def object_manifest(directory, modules=FAMILIES):
    require(directory.is_dir() and not directory.is_symlink(), "Unsafe fresh object directory.")
    result = {module: object_family(directory, module) for module in modules}
    expected = {name for entries in result.values() for name in entries}
    extra = sorted((path for path in directory.iterdir() if path.name not in expected),
                   key=lambda path: path.name)
    metadata = compiler_metadata_names(modules)
    require(all(path.is_file() and not path.is_symlink() and path.name in metadata
                for path in extra),
            "Missing, extra or renamed fresh object family; unexpected entries: "
            + repr([path.name for path in extra if path.name not in metadata
                    or not path.is_file() or path.is_symlink()]))
    return result


def replay(runner, label, lean, env, replay_source, module, object_path, seconds, memory=12000):
    replay_env = dict(env, ERH_BATCH_MODULE=module, ERH_BATCH_OLEAN=str(object_path))
    before = object_family(object_path.parent, module)
    runner.command(label, [lean, "-j1", f"-M{memory}", "--tstack=65536", replay_source], replay_env, seconds)
    runner.passed(label)
    require(runner.log(label).splitlines().count("KERNEL_REPLAY " + module) == 1,
            "Fresh independent replay marker missing or ambiguous: " + module)
    require(object_family(object_path.parent, module) == before, "Object changed during its fresh independent replay.")


def check_current_identity(actual, expected):
    require(actual == expected, "Fresh proof evidence comes from another campaign/run/attempt/source.")


def validate_transport_report(report, execution, checkpoint):
    require(execution.get("timedOut") is False and execution.get("exitCode") == 1,
            "Transport did not stop at the recorded completed native mismatch.")
    require(report.get("schema") == "hu-exact-statement-v1" and report.get("status") == "mismatch"
            and report.get("comparisonCompleted") is True and report.get("matches") is False
            and report.get("accepted") is False and report.get("transportedTheorem") == ROOT
            and report.get("expectedStatementName") == STATEMENT,
            "Transport failure is not a completed comparison of the unchanged native statement.")
    require(checkpoint.get("schema") == "hu-quarantined-candidate-v1"
            and checkpoint.get("accepted") is False and checkpoint.get("kernelReplayCompleted") is True
            and checkpoint.get("sourceIdentityChecksPassed") is True
            and checkpoint.get("postReplayHelperAndAnchorChecksPassed") is True
            and checkpoint.get("candidateModule") == FAMILIES[1]
            and checkpoint.get("expectedStatementName") == STATEMENT
            and checkpoint.get("selectedDeclarations") == 139353
            and checkpoint.get("savedDeclarations") == checkpoint.get("relocatedDeclarations") == 139392
            and all(checkpoint.get(key) is False for key in ("exactTargetChecked", "axiomCheckCompleted", "independentReplayCompleted")),
            "Fresh candidate did not complete original kernel/identity/helper gates.")


def verify_fresh_original(repo, bundle, receipt, fixed, loaded):
    e, _, _, _, native, hygiene, materializer, progress = loaded
    work, control = bundle / "candidate-work", bundle / "control"
    sealed = hygiene.verify(repo, work)
    identity = receipt["executionIdentity"]
    require(sealed.get("auditBranchCommit") == identity["sourceCommit"]
            and sealed.get("runId") == str(identity["runId"])
            and sealed.get("runAttempt") == str(identity["runAttempt"]), "Candidate sealer recorded another campaign.")
    for filename, expected in sealed["sourceSha256"].items():
        require(digest(control / filename) == expected, "Fresh sealed control differs from executed control.")
    provenance = read(bundle / "source-evidence/control-provenance.json")
    guards = materializer.check_source_guards((CONTROL_REPO / "verification/hu-native/HuNativeReplay.lean").read_text(),
                                              (control / "HuNativeReplay.lean").read_text())
    require(provenance.get("sourceGuards") == guards
            and provenance.get("auditBranchCommit") == identity["workflowSha"]
            and provenance.get("runId") == str(identity["runId"])
            and provenance.get("runAttempt") == str(identity["runAttempt"]), "Fresh source/closure/kernel guards differ.")
    export = read(work / "input/authenticated.json")
    require(export.get("originalExportSha256") == fixed["originalSourceExportSha256"]
            and export.get("originalExportBytes") == fixed["originalSourceExportBytes"]
            and export.get("officialRun") == native.ORIGINAL_RUN and export.get("officialJob") == native.ORIGINAL_JOB,
            "Fresh transport used another original proof source.")
    for log_name, anchors in (("interface.log", 1), ("transport.log", 2)):
        e.gate_lines((work / log_name).read_text(), anchors)
    transport = (work / "transport.log").read_text().splitlines()
    require(transport.count("HU_NATIVE_PARSED declarations=255014") == 1
            and transport.count("HU_NATIVE_CLOSURE pass=12 selected=139353 relocated=139392") == 1
            and transport.count("HU_NATIVE_QUARANTINED_CANDIDATE HuTransportedCandidate accepted=false") == 1,
            "Fresh full archive/closure/candidate scope changed.")
    require((work / "interface.log").read_text().splitlines().count("HU_NATIVE_INTERFACE_AGREEMENT") == 1,
            "Fresh original helper interface did not pass.")
    diagnostic = work / "diagnostics"
    for phase in ("interface-before", "interface-after", "proof-before", "proof-after"):
        e.validate_helper_report(read(diagnostic / ("helper-proofs-" + phase + ".json")), phase)
    capsule = read(diagnostic / "original-witness-capsule.json")
    require(capsule.get("schema") == "hu-original-witness-capsule-v1" and capsule.get("accepted") is False
            and capsule.get("originalDeclarations") == 255014 and capsule.get("retainedDeclarations") == 14
            and set(capsule.get("retainedNames", [])) == {ENTRY, *e.HELPERS, *e.AUXILIARIES, *e.ANCHORS}
            and set(capsule.get("allHelperProofNamesFromFullArchive", [])) == e.AUXILIARIES,
            "Fresh witness capsule omitted actual original proof dependencies.")
    for filename, count in (("selected-original-names.jsonl", 139353), ("relocated-original-names.jsonl", 139392)):
        require(progress.name_count(diagnostic / filename) == count, "Fresh recorded selection is incomplete or duplicated.")
    for phase, selected, moved in (("before", 0, 39), ("selected", 139353, 139392)):
        layout = read(diagnostic / ("constructor-layout-" + phase + ".json"))
        require(layout.get("schema") == "hu-constructor-layout-v1" and layout.get("phase") == phase
                and layout.get("accepted") is False and layout.get("selectedDeclarations") == selected
                and layout.get("relocatedNames") == moved and len(layout.get("declarations", [])) == 12
                and {row.get("parent") for row in layout.get("families", [])} == {"MulEquivClass", "AddEquivClass"},
                "Fresh constructor/relocation evidence is incomplete.")
    validate_transport_report(read(work / "quarantine/exact-statement.json"), receipt["executions"]["transport"],
                              read(work / "quarantine/candidate-checkpoint.json"))
    status = read(diagnostic / "replay-status.json")
    require(status.get("kernelReplayCompleted") is True and status.get("postReplayGatesCompleted") is False
            and status.get("phase") == "post-replay-validation-failed"
            and status.get("detail") == "The original transported theorem has a completed exact-interface mismatch: " + STATEMENT,
            "Transport stopped at another failure boundary.")
    inspection = read(bundle / "inspection/diagnostic-result.json")
    e.validate_mismatch(inspection)
    require(inspection["logSha256"] == receipt["executions"]["inspect-candidate"]["logSha256"],
            "Fresh mismatch is not bound to the new inspection execution.")
    return {"fullArchiveParsed": 255014, "selectedOriginalDeclarations": 139353, "savedCandidateDeclarations": 139392,
            "sourceGuards": guards, "publicHelpers": e.HELPERS, "coefficientProofs": sorted(e.COEFFICIENT_PROOFS),
            "auxiliaryProofs": sorted(e.AUXILIARIES), "anchors": e.ANCHORS,
            "originalRootTypeAndProofIdentityPassed": True, "freshOriginalWitnessChecksPerformed": True,
            "capsuleContainsReusableConstantInfoValues": False,
            "nativeComparison": {key: inspection["exactComparison"][key] for key in ("status", "comparisonCompleted", "matches")}}


def validate_candidate_receipt(receipt, identity, foundation_record):
    require(receipt.get("schema") == "hu-fresh-candidate-v1" and receipt.get("accepted") is False
            and receipt.get("providerIssued") is False and receipt.get("candidateStageCompleted") is True
            and receipt.get("priorHuObjectsImported") is False
            and receipt.get("originalExportUsedAsSource") is True
            and receipt.get("historicalProviderUsedForAcceptance") is False,
            "Not a completed fresh candidate handoff.")
    check_current_identity(receipt.get("executionIdentity"), identity)
    require(receipt.get("foundation") == foundation_record, "Candidate used another foundation build.")
    require(all(receipt.get(key) is True for key in CANDIDATE_GATES), "A fresh candidate gate is incomplete.")
    executions = receipt.get("executions", {})
    required = {"driver-smoke", "fetch-original-source", "compile-challenge", "replay-challenge", "unpack-original-source",
                "decode-helper-source", "interface", "decode-full-source", "transport", "seal-candidate",
                "inspect-candidate", "replay-candidate"}
    require(set(executions) == required, "Fresh candidate execution scope changed.")
    for label, execution in executions.items():
        check_current_identity(execution.get("executionIdentity"), identity)
        require(execution.get("timedOut") is False
                and execution.get("exitCode") == (1 if label in {"transport", "inspect-candidate"} else 0),
                "A fresh candidate execution failed: " + label)
    require(set(receipt.get("objects", {})) == set(FAMILIES[:2]), "Candidate handoff includes another object family.")


def copy_tree_files(source, destination, excluded=()):
    destination.mkdir(parents=True, exist_ok=False)
    for relative in file_manifest(source):
        if relative in excluded:
            continue
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / relative, target)


def export_candidate(work, output, receipt):
    output.mkdir(parents=True, exist_ok=False)
    for name in ("control", "source-evidence", "inspection", "commands"):
        copy_tree_files(work / name, output / name)
    original, target = work / "candidate-work", output / "candidate-work"
    target.mkdir()
    for name in ("quarantine", "objects", "logs", "diagnostics"):
        copy_tree_files(original / name, target / name)
    for relative in ("input/authenticated.json", "interface.log", "transport.log", "lean-version.txt", "phase.txt"):
        destination = target / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original / relative, destination)
    write(output / "source-input-provenance.json", read(work / "original-inputs/input-provenance.json"))
    write(output / "candidate-payload-manifest.json", file_manifest(output))
    receipt["payloadManifestSha256"] = digest(output / "candidate-payload-manifest.json")
    write(output / "candidate-receipt.json", receipt)


def candidate(repo, output, foundation_receipt, dependency_objects):
    fixed = pins()
    bound_sources = source_binding(repo, fixed)
    fresh = foundation(repo, foundation_receipt, dependency_objects, fixed)
    identity = execution_identity(fresh, fixed)
    require(not output.exists() and not output.is_symlink(), "Fresh Hu work directory already exists.")
    output.mkdir(parents=True)
    report = {"schema": "hu-fresh-candidate-v1", "accepted": False, "providerIssued": False,
              "candidateStageCompleted": False, "priorHuObjectsImported": False, "originalExportUsedAsSource": True,
              "historicalProviderUsedForAcceptance": False, "historicalProvider": fixed["historicalProviderForComparisonOnly"],
              "executionIdentity": identity, "foundation": foundation_identity(fresh), "sourceBinding": bound_sources,
              "executions": {}, **{name: False for name in CANDIDATE_GATES}}
    runner = Runner(repo, output, report, "candidate-result.json", 330 * 60)
    runner.checkpoint()
    control, evidence, work = output / "control", output / "source-evidence", output / "candidate-work"
    lean = Path(fresh["leanPrefix"]) / "bin/lean"
    try:
        materializer = load("hu_fresh_materialize_initial", CONTROL_REPO / "verification/hu-memory-repair/prepare_control.py")
        materializer.check_configurations(repo)
        materializer.materialize(CONTROL_REPO / "verification/hu-native", CONTROL_REPO / "verification/hu-memory-repair/HuNativeReplay.lean",
                                 control, evidence, {"auditBranchCommit": identity["workflowSha"],
                                 "runId": str(identity["runId"]), "runAttempt": str(identity["runAttempt"]),
                                 "materializerSha256": digest(CONTROL_REPO / "verification/hu-memory-repair/prepare_control.py")})
        for name in fixed["configurationSha256"]:
            shutil.copyfile(repo / name, evidence / name)
        work.mkdir()
        for name in ("logs", "objects", "diagnostics"):
            (work / name).mkdir()
        env = lean_environment(fresh, [work / "objects"])
        env["HU_NATIVE_DIAGNOSTICS"] = str(work / "diagnostics")
        version = subprocess.check_output([str(lean), "--version"], text=True).strip()
        require(version == fresh["leanVersion"], "Actual compiler differs from the fresh foundation compiler.")
        (work / "lean-version.txt").write_text(version + "\n")
        (work / "phase.txt").write_text("Fresh Hu source transport; no prior Hu compiled objects imported.\n")
        runner.command("driver-smoke", [lean, "-j1", "-M1800", "--tstack=65536", "-DwarningAsError=true",
                                       "--run", control / "HuNativeReplay.lean", "smoke"], env, 5 * 60)
        runner.passed("driver-smoke")
        require(runner.log("driver-smoke").splitlines().count("HU_MEMORY_RELOCATION_SMOKE_PASS definitions=2 count-and-collision-rejections=2") == 1,
                "Fresh consuming-relocation fixture did not pass.")
        runner.command("fetch-original-source", [sys.executable, control / "fetch_hygiene_inputs.py", output / "original-inputs"], env, 15 * 60)
        runner.passed("fetch-original-source")
        runner.command("compile-challenge", [lean, "-j1", "-M3500", "--tstack=65536", f"--root={control}",
                         "-o", work / "objects/HeckeStableChallenge.olean", control / "HeckeStableChallenge.lean"], env, 10 * 60)
        runner.passed("compile-challenge")
        report["freshChallengeCompiled"] = True
        shutil.copyfile(output / "commands/compile-challenge.log", work / "logs/HeckeStableChallenge.build.log")
        replay(runner, "replay-challenge", lean, env, control / "ReplayOne.lean", FAMILIES[0],
               work / "objects/HeckeStableChallenge.olean", 10 * 60, memory=5000)
        shutil.copyfile(output / "commands/replay-challenge.log", work / "logs/HeckeStableChallenge.replay.log")
        report["freshChallengeIndependentReplayPassed"] = True
        runner.command("unpack-original-source", [sys.executable, control / "native_gate.py", "unpack",
                       output / "original-inputs/hu-original-proof.zip", output / "original-inputs/hu-stable-proof-receipts.zip",
                       work / "input"], env, 10 * 60)
        runner.passed("unpack-original-source")
        report["originalExportAuthenticated"] = True
        runner.command("decode-helper-source", [sys.executable, control / "native_gate.py", "prefix", work / "input"], env, 5 * 60)
        runner.passed("decode-helper-source")
        runner.command("interface", [lean, "-j1", "-M5000", "--tstack=65536", "--run", control / "HuNativeReplay.lean",
                                     "interface", work / "input/helpers.ndjson"], env, 15 * 60)
        runner.passed("interface")
        shutil.copyfile(output / "commands/interface.log", work / "interface.log")
        report["freshOriginalHelperInterfacePassed"] = True
        runner.command("decode-full-source", [sys.executable, control / "native_gate.py", "full", work / "input"], env, 10 * 60)
        runner.passed("decode-full-source")
        runner.command("transport", [lean, "-j1", "-M13000", "--tstack=65536", "--run", control / "HuNativeReplay.lean",
                                     "proof", work / "input/original.ndjson", work / "objects/HuTransportedProof.olean"], env, 180 * 60)
        shutil.copyfile(output / "commands/transport.log", work / "transport.log")
        validate_transport_report(read(work / "quarantine/exact-statement.json"), report["executions"]["transport"],
                                  read(work / "quarantine/candidate-checkpoint.json"))
        require(not (work / "objects/HuTransportedProof.olean").exists(), "The old native issuer unexpectedly produced an object.")
        with validators(repo, control) as loaded:
            loaded[-1].preserve(work, evidence / "memory-evidence-seal.json")
        runner.command("seal-candidate", [sys.executable, control / "hygiene_checkpoint.py", "seal", repo, work], env, 5 * 60)
        runner.passed("seal-candidate")
        report["freshCandidateSealed"] = True
        inspection = output / "inspection"
        inspection.mkdir()
        inspect_env = lean_environment(fresh, [work / "quarantine", work / "objects"])
        runner.command("inspect-candidate", [lean, "-j1", "-M12000", "--tstack=65536", "--run", control / "HuNativeReplay.lean",
                         "inspect-candidate", work / "quarantine/HuTransportedCandidate.olean", inspection / "statement"], inspect_env, 20 * 60)
        comparison = read(inspection / "statement/exact-statement.json")
        execution = report["executions"]["inspect-candidate"]
        write(inspection / "diagnostic-result.json", {"accepted": False, "providerIssued": False,
              "phase": "candidate-inspection", "exitCode": execution["exitCode"], "timedOut": execution["timedOut"],
              "passed": False, "exactTargetAndAxiomInspectionPassed": False, "exactComparison": comparison,
              "logSha256": execution["logSha256"]})
        replay(runner, "replay-candidate", lean, inspect_env, control / "ReplayOne.lean", FAMILIES[1],
               work / "quarantine/HuTransportedCandidate.olean", 90 * 60)
        report["freshCandidateIndependentReplayPassed"] = True
        with validators(repo, control) as loaded:
            report["freshOriginalChecks"] = verify_fresh_original(repo, output, report, fixed, loaded)
        report.update(freshFullSelectedMapKernelReplayPassed=True, freshOriginalRootTypeAndProofIdentityPassed=True,
                      freshHelperAuxiliaryAnchorChecksPassed=True, freshNativeMismatchObserved=True)
        report["objects"] = {FAMILIES[0]: object_family(work / "objects", FAMILIES[0]),
                             FAMILIES[1]: object_family(work / "quarantine", FAMILIES[1])}
        require(object_manifest(work / "objects", FAMILIES[:1]) == {FAMILIES[0]: report["objects"][FAMILIES[0]]},
                "The fresh candidate stage contains unexpected native objects.")
        require(source_binding(repo, fixed) == bound_sources, "Fresh Hu source changed during reconstruction.")
        require(foundation_identity(foundation(repo, foundation_receipt, dependency_objects, fixed)) == report["foundation"],
                "Foundation changed during full Hu reconstruction.")
        report["candidateStageCompleted"] = True
        validate_candidate_receipt(report, identity, report["foundation"])
        export_candidate(output, output / "export", report)
        runner.checkpoint()
        print("HU_FRESH_CANDIDATE_COMPLETED receiptSha256=" + digest(output / "export/candidate-receipt.json"), flush=True)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
                stream.write("candidate_receipt_sha256=" + digest(output / "export/candidate-receipt.json") + "\n")
        return report
    except BaseException as error:
        report["error"] = str(error)
        (output / "failure.txt").write_text(traceback.format_exc())
        runner.checkpoint()
        raise


def verify_candidate_bundle(repo, bundle, receipt_sha256, fresh, fixed):
    bundle = Path(bundle)
    require(bundle.is_dir() and not bundle.is_symlink(), "Missing or unsafe candidate bundle root.")
    receipt_path = checked_file(bundle, "candidate-receipt.json", receipt_sha256)
    receipt = read(receipt_path)
    validate_candidate_receipt(receipt, execution_identity(fresh, fixed), foundation_identity(fresh))
    require(receipt["sourceBinding"] == source_binding(repo, fixed), "Fresh candidate source binding differs.")
    manifest_path = checked_file(bundle, "candidate-payload-manifest.json", receipt["payloadManifestSha256"])
    expected = read(manifest_path)
    actual = file_manifest(bundle)
    actual.pop("candidate-receipt.json", None)
    actual.pop("candidate-payload-manifest.json", None)
    require(actual == expected, "Same-campaign candidate artifact payload changed.")
    for label, execution in receipt["executions"].items():
        checked_file(bundle, execution["log"], execution["logSha256"])
        checked_file(bundle, execution["resources"], execution["resourcesSha256"])
    with validators(repo, bundle / "control") as loaded:
        require(verify_fresh_original(repo, bundle, receipt, fixed, loaded) == receipt["freshOriginalChecks"],
                "Fresh original gate records changed during handoff.")
    for module, directory in ((FAMILIES[0], bundle / "candidate-work/objects"),
                              (FAMILIES[1], bundle / "candidate-work/quarantine")):
        require(object_family(directory, module) == receipt["objects"][module], "Fresh candidate object family changed.")
    replay_row = receipt["executions"]["replay-candidate"]
    require((bundle / replay_row["log"]).read_text().splitlines().count("KERNEL_REPLAY " + FAMILIES[1]) == 1,
            "Fresh candidate independent replay evidence is missing.")
    return receipt


def candidate_object_relocations(receipt):
    result = {}
    for module, folder in ((FAMILIES[0], "objects"), (FAMILIES[1], "quarantine")):
        names = receipt["objects"][module]
        require(module + ".olean" in names and all(name in {module + suffix for suffix in SUFFIXES} for name in names),
                "Candidate evidence relocation contains an invalid object filename.")
        for filename in names:
            result["candidate-work/" + folder + "/" + filename] = "objects/" + filename
    return result


@contextmanager
def complete_candidate_evidence(provider_bundle, relocations):
    """Restore original evidence layout using the same bundle's fresh object bytes."""
    evidence = provider_bundle / "fresh-candidate-evidence"
    with tempfile.TemporaryDirectory(prefix="hu-fresh-candidate-evidence-") as temporary:
        completed = Path(temporary)
        for relative in file_manifest(evidence):
            source, target = evidence / relative, completed / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            try:
                os.link(source, target)
            except OSError:
                shutil.copyfile(source, target)
        for relative, stored in relocations.items():
            source = checked_file(provider_bundle, stored)
            target = completed / relative
            require(not target.exists() and not target.is_symlink(), "Candidate evidence object collision.")
            target.parent.mkdir(parents=True, exist_ok=True)
            try:
                os.link(source, target)
            except OSError:
                shutil.copyfile(source, target)
        yield completed


def validate_provider_receipt(receipt, identity, foundation_record):
    require(receipt.get("schema") == "hu-fresh-provider-v1" and receipt.get("accepted") is True
            and receipt.get("providerIssued") is True
            and receipt.get("priorHuObjectsImported") is False
            and receipt.get("historicalProviderUsedForAcceptance") is False
            and receipt.get("originalExportUsedAsSource") is True
            and receipt.get("freshCandidateIndependentReplayPassed") is True,
            "Not a fully completed fresh Hu provider.")
    check_current_identity(receipt.get("executionIdentity"), identity)
    check_current_identity(receipt.get("candidateExecutionIdentity"), identity)
    require(receipt.get("foundation") == foundation_record, "Provider used another fresh foundation.")
    require(all(receipt.get(name) is True for name in PROVIDER_GATES)
            and receipt.get("candidateGateRecords") == {name: True for name in CANDIDATE_GATES},
            "A fresh provider or original candidate gate is incomplete.")
    require(all(receipt.get(name) is False for name in ("originalIssuerPassed", "originalIssuerInvoked",
                "originalRelocatedRootDefinitionallyEqual", "downstreamConsumerUpdated")),
            "The original mismatch or downstream acceptance boundary changed.")
    require(receipt.get("nativeStatement") == STATEMENT and receipt.get("canonicalEntry") == ENTRY
            and receipt.get("checkedCompatibilityTheorem") == WRAPPER and receipt.get("originalArchivedTheorem") == ROOT,
            "The fresh native theorem scope changed.")
    require(set(receipt.get("objects", {})) == set(FAMILIES), "Fresh provider needs exactly four actual object families.")
    expected = {"preflight", "compile-adapter", "audit-adapter", "replay-adapter", "compile-entry", "audit-entry", "replay-entry"}
    require(set(receipt.get("executions", {})) == expected, "Fresh provider execution scope changed.")
    for label, execution in receipt["executions"].items():
        check_current_identity(execution.get("executionIdentity"), identity)
        require(execution.get("exitCode") == 0 and execution.get("timedOut") is False,
                "Incomplete fresh provider execution: " + label)


def verify_provider_bundle(repo, bundle, receipt_sha256, fresh, fixed=None, *, _receipt_name="provider-receipt.json"):
    """Authenticate a same-campaign provider for a downstream fresh proof build."""
    fixed = pins() if fixed is None else fixed
    repo, bundle = Path(repo).resolve(), Path(bundle)
    require(bundle.is_dir() and not bundle.is_symlink(), "Missing or unsafe provider bundle root.")
    bundle = bundle.resolve()
    require(_receipt_name in {"provider-receipt.json", "provider-receipt.pending.json"}, "Unsupported provider receipt path.")
    receipt = read(checked_file(bundle, _receipt_name, receipt_sha256))
    validate_provider_receipt(receipt, execution_identity(fresh, fixed), foundation_identity(fresh))
    require(receipt.get("sourceBinding") == source_binding(repo, fixed), "Provider source binding differs.")
    manifest_path = checked_file(bundle, "provider-payload-manifest.json", receipt["payloadManifestSha256"])
    actual = file_manifest(bundle)
    for name in (_receipt_name, "provider-result.json", "provider-payload-manifest.json"):
        actual.pop(name, None)
    require(actual == read(manifest_path), "Fresh provider payload files changed or are incomplete.")
    for execution in receipt["executions"].values():
        checked_file(bundle, execution["log"], execution["logSha256"])
        checked_file(bundle, execution["resources"], execution["resourcesSha256"])
    candidate = read(checked_file(bundle / "fresh-candidate-evidence", "candidate-receipt.json", receipt["candidateReceiptSha256"]))
    relocations = candidate_object_relocations(candidate)
    require(receipt.get("candidateEvidenceObjectRelocations") == relocations,
            "Fresh candidate evidence object storage changed.")
    with complete_candidate_evidence(bundle, relocations) as complete:
        carried = verify_candidate_bundle(repo, complete, receipt["candidateReceiptSha256"], fresh, fixed)
        require(receipt["freshOriginalChecks"] == carried["freshOriginalChecks"], "Fresh original gate records changed.")
        with validators(repo, complete / "control") as loaded:
            e, issuer, bridge, probe, _, _, _, _ = loaded
            preflight = bundle / "preflight"
            inputs = read(preflight / "iff-inputs.json")
            bridge.validate_preflight(inputs, read(preflight / "iff-rhs-inputs.json"), read(preflight / "iff-rhs-comparison.json"))
            adapter = bundle / "adapter-audit"
            bridge.validate_prerequisites(read(adapter / "inspected-prerequisites.json"), inputs)
            adapter_rows = read(adapter / "theorems.json")
            bridge.validate_audit(read(adapter / "audit-complete.json"), adapter_rows)
            checked_adapter = {"theoremExpressionSha256": {
                row["name"]: {field: e.text_hash(row[field]) for field in ("typeExpr", "proofExpr")} for row in adapter_rows}}
            for directory in (preflight, adapter):
                root = read(directory / "original-root-types.json")
                probe.validate_roots(root)
                require(e.text_hash(root.get("originalRootProofExpr")) == fixed["originalRootProofExprSha256"],
                        "Fresh original root proof changed in retained provider evidence.")
            audit = bundle / "native-audit"
            rows = read(audit / "theorems.json")
            issuer.validate_fresh_audit(read(audit / "audit-complete.json"), rows,
                                       read(audit / "original-root-types.json"), checked_adapter, probe, bridge)
            require(receipt["freshAxiomReports"] == {row["name"]: sorted(row["axioms"]) for row in rows}
                    and receipt["freshTheoremExpressionSha256"] == {
                        row["name"]: {field: e.text_hash(row[field]) for field in ("typeExpr", "proofExpr")} for row in rows},
                    "Fresh theorem/axiom records do not match the retained audited proofs.")
            for label, module in (("replay-adapter", FAMILIES[2]), ("replay-entry", FAMILIES[3])):
                require((bundle / receipt["executions"][label]["log"]).read_text().splitlines().count("KERNEL_REPLAY " + module) == 1,
                        "Fresh module replay is missing from retained provider evidence.")
    objects = object_manifest(bundle / "objects")
    require(objects == receipt["objects"]
            and {module: objects[module] for module in FAMILIES[:2]} == candidate["objects"],
            "Provider objects differ from the actual newly checked families.")
    manifest = read(checked_file(bundle, "object-manifest.json", receipt["objectManifestSha256"]))
    require(manifest == {"schema": "hu-fresh-provider-objects-v1", "modules": list(FAMILIES), "objects": objects,
                        "allObjectsBuiltInCurrentCampaign": True, "candidateRenamed": False},
            "Fresh provider complete object manifest differs.")
    return receipt


def provider(repo, output, bundle, candidate_receipt_sha256, foundation_receipt, dependency_objects):
    fixed = pins()
    bound_sources = source_binding(repo, fixed)
    fresh = foundation(repo, foundation_receipt, dependency_objects, fixed)
    identity = execution_identity(fresh, fixed)
    candidate_receipt = verify_candidate_bundle(repo, bundle, candidate_receipt_sha256, fresh, fixed)
    require(not output.exists() and not output.is_symlink(), "Fresh provider output directory already exists.")
    output.mkdir(parents=True)
    report = {"schema": "hu-fresh-provider-v1", "accepted": False, "providerIssued": False,
              "executionIdentity": identity, "foundation": foundation_identity(fresh), "sourceBinding": bound_sources,
              "candidateReceiptSha256": candidate_receipt_sha256, "candidateExecutionIdentity": candidate_receipt["executionIdentity"],
              "priorHuObjectsImported": False, "historicalProviderUsedForAcceptance": False,
              "originalExportUsedAsSource": True, "originalIssuerPassed": False, "originalIssuerInvoked": False,
              "originalRelocatedRootDefinitionallyEqual": False, "downstreamConsumerUpdated": False,
              "freshOriginalChecks": candidate_receipt["freshOriginalChecks"],
              "freshCandidateIndependentReplayPassed": True, "candidateGateRecords": {name: candidate_receipt[name] for name in CANDIDATE_GATES},
              "nativeStatement": STATEMENT, "canonicalEntry": ENTRY, "checkedCompatibilityTheorem": WRAPPER,
              "originalArchivedTheorem": ROOT, "executions": {}, **{name: False for name in PROVIDER_GATES}}
    runner = Runner(repo, output, report, "provider-result.json", 70 * 60)
    runner.checkpoint()
    objects = output / "objects"
    objects.mkdir()
    control = bundle / "control"
    lean = Path(fresh["leanPrefix"]) / "bin/lean"
    try:
        for module, origin in ((FAMILIES[0], bundle / "candidate-work/objects"),
                               (FAMILIES[1], bundle / "candidate-work/quarantine")):
            for filename in candidate_receipt["objects"][module]:
                shutil.copyfile(origin / filename, objects / filename)
        base_objects = object_manifest(objects, FAMILIES[:2])
        require(base_objects == candidate_receipt["objects"], "Same-campaign staging changed the fresh candidate.")
        env = lean_environment(fresh, [objects])
        flags = [lean, "-j1", "-M12000", "--tstack=65536", "-DwarningAsError=true"]
        candidate_path, challenge_path = objects / "HuTransportedCandidate.olean", objects / "HeckeStableChallenge.olean"
        adapter_dir, entry_dir = CONTROL_REPO / "verification/hu-native-compatibility", CONTROL_REPO / "verification/hu-compatible-provider"
        auditor = adapter_dir / "AuditCompatibility.lean"
        preflight = output / "preflight"
        preflight.mkdir()
        runner.command("preflight", [*flags, "--run", auditor, "preflight", candidate_path, challenge_path, preflight], env, 180)
        runner.passed("preflight")
        with validators(repo, control) as loaded:
            e, issuer, bridge, probe, native, _, _, _ = loaded
            inputs = read(preflight / "iff-inputs.json")
            bridge.validate_preflight(inputs, read(preflight / "iff-rhs-inputs.json"), read(preflight / "iff-rhs-comparison.json"))
            preflight_roots = read(preflight / "original-root-types.json")
            probe.validate_roots(preflight_roots)
            require(e.text_hash(preflight_roots.get("originalRootProofExpr")) == fixed["originalRootProofExprSha256"],
                    "Freshly reconstructed original Hu proof differs from the preserved source expression.")
            require(runner.log("preflight").splitlines().count("HU_COMPATIBILITY_PREFLIGHT common-rhs-checked; providerIssued=false") == 1,
                    "Fresh compatibility preflight completion is absent.")
            report["freshActualIffPreflightPassed"] = True
            adapter_path = objects / "HuDifferentiabilityCompatibility.olean"
            require(not adapter_path.exists(), "Adapter object exists before fresh compilation.")
            runner.command("compile-adapter", [*flags, f"--root={adapter_dir}", "-o", adapter_path,
                                               adapter_dir / "HuDifferentiabilityCompatibility.lean"], env, 10 * 60)
            runner.passed("compile-adapter")
            report["freshAdapterCompiled"] = True
            adapter_objects = object_family(objects, FAMILIES[2])
            audit = output / "adapter-audit"
            audit.mkdir()
            runner.command("audit-adapter", [*flags, "--run", auditor, "inspect", candidate_path, challenge_path, adapter_path, audit], env, 5 * 60)
            runner.passed("audit-adapter")
            bridge.validate_roots(read(audit / "original-root-types.json"), probe)
            require(e.text_hash(read(audit / "original-root-types.json").get("originalRootProofExpr")) == fixed["originalRootProofExprSha256"],
                    "Fresh adapter audit changed the original root proof.")
            bridge.validate_prerequisites(read(audit / "inspected-prerequisites.json"), inputs)
            rows = read(audit / "theorems.json")
            bridge.validate_audit(read(audit / "audit-complete.json"), rows)
            require(runner.log("audit-adapter").splitlines().count("HU_COMPATIBILITY_AUDIT_COMPLETE targets=5 providerIssued=false") == 1,
                    "Fresh exact compatibility audit completion is absent.")
            adapter_checked = {"theoremExpressionSha256": {
                row["name"]: {field: e.text_hash(row[field]) for field in ("typeExpr", "proofExpr")} for row in rows}}
            report["freshAdapterTypeAxiomAuditPassed"] = True
            replay(runner, "replay-adapter", lean, env, control / "ReplayOne.lean", FAMILIES[2], adapter_path, 15 * 60)
            bridge.validate_replay(report["executions"]["replay-adapter"], runner.log("replay-adapter"))
            require(object_family(objects, FAMILIES[2]) == adapter_objects, "Fresh adapter object changed after audit/replay.")
            report["freshAdapterIndependentReplayPassed"] = True
            entry_path = objects / "HeckeSevenEighthsSolution.olean"
            require(not entry_path.exists(), "Native entry object exists before fresh compilation.")
            runner.command("compile-entry", [*flags, f"--root={entry_dir}", "-o", entry_path,
                                             entry_dir / "HeckeSevenEighthsSolution.lean"], env, 10 * 60)
            runner.passed("compile-entry")
            formulas = native.theorem_axioms(output / "commands/compile-entry.log")
            require(set(formulas) == {ENTRY} and set(formulas[ENTRY]) == STANDARD, "Fresh native entry axiom scope changed.")
            report["freshNativeEntryCompiled"] = True
            complete_objects = object_manifest(objects)
            require({name: complete_objects[name] for name in FAMILIES[:2]} == base_objects
                    and complete_objects[FAMILIES[2]] == adapter_objects, "Native entry compilation changed a prior fresh object.")
            native_audit = output / "native-audit"
            native_audit.mkdir()
            runner.command("audit-entry", [*flags, "--run", entry_dir / "AuditProvider.lean", "inspect", objects, native_audit], env, 5 * 60)
            runner.passed("audit-entry")
            native_rows = read(native_audit / "theorems.json")
            issuer.validate_fresh_audit(read(native_audit / "audit-complete.json"), native_rows,
                                       read(native_audit / "original-root-types.json"), adapter_checked, probe, bridge)
            require(runner.log("audit-entry").splitlines().count("HU_COMPATIBLE_PROVIDER_ENTRY_AUDIT_COMPLETE targets=6 providerIssued=false") == 1,
                    "Fresh canonical native audit completion is absent.")
            report["freshNativeTypeAxiomDependencyAuditPassed"] = True
            replay(runner, "replay-entry", lean, env, control / "ReplayOne.lean", FAMILIES[3], entry_path, 15 * 60)
            issuer.validate_replay(report["executions"]["replay-entry"], runner.log("replay-entry"))
            report["freshNativeEntryIndependentReplayPassed"] = True
            require(object_manifest(objects) == complete_objects, "Fresh provider objects changed after final replay.")
            report["objects"] = complete_objects
            report["freshAxiomReports"] = {row["name"]: sorted(row["axioms"]) for row in native_rows}
            report["freshTheoremExpressionSha256"] = {
                row["name"]: {field: e.text_hash(row[field]) for field in ("typeExpr", "proofExpr")} for row in native_rows}
            report["completeObjectManifestVerified"] = True
        require(source_binding(repo, fixed) == bound_sources, "Fresh Hu sources changed during provider construction.")
        require(foundation_identity(foundation(repo, foundation_receipt, dependency_objects, fixed)) == report["foundation"],
                "Fresh foundation changed during provider construction.")
        verify_candidate_bundle(repo, bundle, candidate_receipt_sha256, fresh, fixed)
        require(all(report[name] is True for name in PROVIDER_GATES), "An incomplete fresh provider cannot be accepted.")
        relocations = candidate_object_relocations(candidate_receipt)
        copy_tree_files(bundle, output / "fresh-candidate-evidence", excluded=set(relocations))
        report["candidateEvidenceObjectRelocations"] = relocations
        write(output / "object-manifest.json", {"schema": "hu-fresh-provider-objects-v1", "modules": list(FAMILIES),
                                               "objects": report["objects"], "allObjectsBuiltInCurrentCampaign": True,
                                               "candidateRenamed": False})
        report["objectManifestSha256"] = digest(output / "object-manifest.json")
        report["historicalProvider"] = fixed["historicalProviderForComparisonOnly"]
        payload = file_manifest(output)
        payload.pop("provider-result.json", None)
        write(output / "provider-payload-manifest.json", payload)
        report["payloadManifestSha256"] = digest(output / "provider-payload-manifest.json")
        report.update(accepted=True, providerIssued=True)
        validate_provider_receipt(report, identity, report["foundation"])
        pending = output / "provider-receipt.pending.json"
        write(pending, report)
        verify_provider_bundle(repo, output, digest(pending), fresh, fixed, _receipt_name=pending.name)
        pending.replace(output / "provider-receipt.json")
        runner.checkpoint()
        print("HU_FRESH_PROVIDER_ISSUED receiptSha256=" + digest(output / "provider-receipt.json"), flush=True)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
                stream.write("provider_receipt_sha256=" + digest(output / "provider-receipt.json") + "\n")
        return report
    except BaseException as error:
        report.update(accepted=False, providerIssued=False)
        (output / "provider-receipt.pending.json").unlink(missing_ok=True)
        (output / "provider-receipt.json").unlink(missing_ok=True)
        report["error"] = str(error)
        (output / "failure.txt").write_text(traceback.format_exc())
        runner.checkpoint()
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("candidate", "provider"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--foundation-receipt", type=Path, required=True)
    parser.add_argument("--dependency-objects", type=Path, required=True)
    parser.add_argument("--candidate-bundle", type=Path)
    parser.add_argument("--candidate-receipt-sha256")
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.out.absolute()
    if args.phase == "candidate":
        candidate(repo, output, args.foundation_receipt, args.dependency_objects)
    else:
        require(args.candidate_bundle and args.candidate_receipt_sha256, "Fresh provider needs its same-campaign candidate and exact receipt digest.")
        provider(repo, output, args.candidate_bundle, args.candidate_receipt_sha256,
                 args.foundation_receipt, args.dependency_objects)


if __name__ == "__main__":
    main()
