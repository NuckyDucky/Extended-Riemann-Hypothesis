"""Fresh Axiom source replay, compatibility proof and native provider.

Only the exact original textual proof export and the same-campaign source-built
foundation are inputs. No old compiled candidate, adapter or native entry is
downloaded or loaded. Original semantic validators and kernel auditors remain
unchanged; this distinct receipt binds freshly produced objects to this run.
"""

from __future__ import annotations

import argparse
from hashlib import file_digest, sha256
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
CANDIDATE_SCHEMA = "erh-axiom-fresh-candidate-v1"
PROVIDER_SCHEMA = "erh-axiom-fresh-provider-v1"
SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
SOURCE_PINS = {
    "verification/axiom-main-native/axiom_main_gate.py": "6873029eb373ca43a242621973f7b968cfd3a9795ebcda107311f818a24f8654",
    "verification/axiom-compatible-provider/evidence.py": "d969204c32f84d30c4325ab70b86f7dc09940740267e4018e188b2d132ae6338",
    "verification/axiom-compatible-provider/provider.py": "abfce75d65b17689e14593f9b1be46e342cb1ded253ca86287d02f960cb571d2",
    "verification/axiom-compatible-provider/AuditProvider.lean": "b1da99e56a9e628086f65e5ade966ea1020b724c91502f0f5247f8054c546643",
}
CAMPAIGN_KEYS = ("runId", "runAttempt", "workflowSha")
RECEIPT_NAMES = {"candidate": "fresh-candidate-receipt.json", "provider": "fresh-provider-receipt.json"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def read(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=unique_object)


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def inventory(directory, excluded=()):
    result = {}
    for path in sorted(directory.rglob("*")):
        require(not path.is_symlink(), "Symlink in fresh evidence: " + str(path))
        if path.is_file() and path.relative_to(directory).as_posix() not in excluded:
            result[path.relative_to(directory).as_posix()] = digest(path)
    return result


def controls(changes):
    for relative, expected in SOURCE_PINS.items():
        path = changes / relative
        require(path.is_file() and not path.is_symlink() and digest(path) == expected,
                "An unchanged Axiom proof/audit control changed: " + relative)
    sys.path.insert(0, str(changes / "verification/axiom-main-native"))
    sys.path.insert(0, str(changes / "verification/axiom-compatible-provider"))
    ev = load_module("evidence", changes / "verification/axiom-compatible-provider/evidence.py")
    provider = load_module("axiom_fresh_original_provider", changes / "verification/axiom-compatible-provider/provider.py")
    bridge, previous, auth, runner, native = ev.load_controls(changes)
    ev.verify_entry_sources(changes)
    gate = load_module("axiom_fresh_original_stream", changes / "verification/axiom-main-native/axiom_main_gate.py")
    gate.exact_sources()
    # Source hashes are archival identity constraints, not old proof receipts.
    sources = dict(SOURCE_PINS)
    sources.update(ev.PROTECTED)
    sources.update(previous.PROTECTED)
    sources.update(bridge.PROTECTED)
    for directory in ("axiom-main-native", "axiom-main-continuation", "axiom-compatibility-bridge",
                      "axiom-compatible-provider/entries", "axiom-fresh-provider"):
        for path in (changes / "verification" / directory).rglob("*"):
            if path.is_file() and path.suffix in {".lean", ".py", ".json", ".ndjson"} and "__pycache__" not in path.parts:
                sources[path.relative_to(changes).as_posix()] = digest(path)
    return ev, provider, bridge, previous, auth, runner, native, sources


def foundation(args):
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Execute Lean only in GitHub Actions.")
    actual = subprocess.check_output(["git", "-C", str(args.changes), "rev-parse", "HEAD"], text=True).strip()
    require(actual == os.environ.get("GITHUB_SHA"), "Controls are not the exact current workflow checkout.")
    relative = "verification/axiom-fresh-provider/fresh.py"
    require(Path(__file__).resolve() == args.changes / relative,
            "The executing fresh driver is outside the current workflow checkout.")
    for source in (relative, "verification/full-rebuild/environment.py"):
        committed = subprocess.check_output(["git", "-C", str(args.changes), "show", "HEAD:" + source])
        require(sha256(committed).hexdigest() == digest(args.changes / source),
                "The executing fresh driver/foundation differs from its committed source: " + source)
    module = load_module("axiom_fresh_foundation", args.changes / "verification/full-rebuild/environment.py")
    result = module.verify_fresh_environment(args.repo, args.fresh_environment, args.dependency_objects)
    require(result.get("accepted") is True and result.get("sourceCommit") == SOURCE_COMMIT,
            "The exact same-run fresh foundation is required.")
    return result


def validate_candidate_checkpoint(record, ev):
    require(record.get("schemaVersion") == 1 and record.get("accepted") is False
            and record.get("candidateModule") == ev.CANDIDATE
            and record.get("sourceIdentityChecksPassed") is True
            and record.get("kernelReplayCompleted") is True
            and record.get("independentReplayCompleted") is False
            and record.get("exactTargetChecked") is False
            and record.get("expectedStatementName") == ev.STATEMENT
            and all(record.get(key) == 113343 for key in
                    ("selectedDeclarations", "relocatedDeclarations", "savedDeclarations")),
            "The complete original 113,343-declaration source replay/identity checkpoint did not finish.")


def validate_interface(target, comparison, axioms, execution, ev):
    verdict = comparison.get("kernelExactComparison", {})
    require(verdict in (ev.EXACT_MATCH, ev.EXACT_MISMATCH)
            and execution.get("timedOut") is False
            and execution.get("exitCode") == (0 if verdict == ev.EXACT_MATCH else 1)
            and comparison.get("target") == target
            and comparison.get("expectedStatement") == ev.STATEMENT
            and comparison.get("standardAxiomsOnly") is True
            and comparison.get("accepted") is False and comparison.get("providerIssued") is False
            and axioms.get("target") == target and axioms.get("standardAxiomsOnly") is True
            and len(axioms.get("axioms", [])) == 3 and set(axioms["axioms"]) == ev.STANDARD,
            "The exact original interface/axiom comparison is incomplete or changed.")
    return verdict


def validate_candidate_receipt(receipt, current, sources):
    require(receipt.get("schema") == CANDIDATE_SCHEMA and receipt.get("accepted") is False
            and receipt.get("providerIssued") is False and receipt.get("candidateReady") is True
            and receipt.get("freshOriginalSourceReplayPassed") is True
            and receipt.get("independentCandidateReplayPassed") is True
            and receipt.get("previousCompiledProofObjectsUsed") is False,
            "The candidate is not a completed fresh-source candidate.")
    require(all(receipt.get(key) == current.get(key) for key in CAMPAIGN_KEYS)
            and receipt.get("foundationReceiptSha256") == current.get("receiptSha256")
            and receipt.get("sourceManifest") == sources,
            "Candidate and provider differ in campaign, foundation or proof/audit sources.")
    require(receipt.get("originalSourceReceiptsUsedForInputAuthenticationOnly") is True,
            "Old source receipts may authenticate the textual source, not replace fresh replay.")
    original = receipt.get("originalSourceExport", {})
    require(original.get("originalExportSha256") == "0b5d603685aa6785090d5cd192cc658f36910579b30da7d9bf787737059603ee"
            and original.get("originalExportBytes") == 4154021888
            and original.get("officialRun") == 47328804222 and original.get("officialJob") == 145026803859
            and original.get("checkpointArtifact") == 15839238982 and original.get("verdictArtifact") == 15843690701,
            "Fresh replay did not use the exact authenticated original textual source.")
    require(receipt.get("sourceTransport", {}).get("sourceStreamExitCode") == 0,
            "The original full export and Axiom prefix checksums did not complete.")


def verified_receipt(directory, expected_sha, name):
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(), "Missing or symlinked fresh evidence directory.")
    receipt_path = directory / name
    require(isinstance(expected_sha, str) and len(expected_sha) == 64
            and all(c in "0123456789abcdef" for c in expected_sha)
            and not receipt_path.is_symlink() and digest(receipt_path) == expected_sha,
            "Fresh receipt differs from the current producing job output.")
    receipt = read(receipt_path)
    files = receipt.get("files", {})
    require(isinstance(files, dict) and files, "The fresh candidate has no complete evidence inventory.")
    for name in files:
        path = PurePosixPath(name)
        require(not path.is_absolute() and path.as_posix() == name
                and all(part not in {"", ".", ".."} for part in path.parts), "Unsafe fresh evidence path.")
    require(inventory(directory, (receipt_path.name,)) == files,
            "Fresh candidate evidence or object bytes changed, disappeared, or acquired extra files.")
    return receipt


def verify_candidate_bundle(directory, expected_sha, current, sources):
    receipt = verified_receipt(directory, expected_sha, RECEIPT_NAMES["candidate"])
    validate_candidate_receipt(receipt, current, sources)
    return receipt


def verify_fresh_provider_bundle(directory, expected_sha256, current, changes):
    """Authenticate a same-run provider before another lane stages its objects.

    The caller must first obtain ``current`` from verify_fresh_environment and
    pass the provider job's receipt SHA256 output. Absolute producer import paths
    are preserved as evidence; consumers compare their current object bytes at
    their own verified foundation roots rather than reuse those old paths.
    """
    directory, changes = Path(directory), Path(changes)
    ev, original, bridge, previous, _, _, native, sources = controls(changes)
    receipt = verified_receipt(directory, expected_sha256, RECEIPT_NAMES["provider"])
    require(receipt.get("schema") == PROVIDER_SCHEMA and receipt.get("accepted") is True
            and receipt.get("providerIssued") is True
            and all(receipt.get(k) == current.get(k) for k in CAMPAIGN_KEYS)
            and receipt.get("foundationReceiptSha256") == current.get("receiptSha256")
            and receipt.get("sourceManifest") == sources,
            "The Axiom provider differs in campaign, foundation, sources or acceptance.")
    require(all(receipt.get(key) is True for key in
                ("freshOriginalSourceReplayPassed", "freshCompatibilityProofAndReplayPassed",
                 "bothFreshEntryReplaysPassed", "finalNativeAuditPassed", "bothOriginalWrapperObligationsRetained"))
            and all(receipt.get(key) is False for key in
                    ("previousCompiledProofObjectsUsed", "newMathematicalPremiseIntroduced", "oldProviderReceiptWritten",
                     "downstreamConsumerOrAnalyticAcceptanceClaimed"))
            and receipt.get("nativeStatement") == ev.STATEMENT
            and receipt.get("publicTheorems") == [ev.INNER, ev.OUTER]
            and receipt.get("allFiveModuleFamilies") == list(ev.FAMILIES),
            "The Axiom fresh provider omitted or changed a required proof or scope gate.")
    candidate_path = directory / "candidate-receipt.json"
    require(digest(candidate_path) == receipt.get("candidateReceiptSha256"), "The fresh candidate receipt chain changed.")
    candidate_record = read(candidate_path)
    validate_candidate_receipt(candidate_record, current, sources)
    validate_candidate_checkpoint(candidate_record["candidateCheckpoint"], ev)
    require(receipt.get("originalInterfaceComparisons") == candidate_record["originalInterfaceComparisons"],
            "The original completed native comparisons changed in the provider.")
    require(set(receipt["originalInterfaceComparisons"]) == set(ev.ARCHIVED),
            "Both original interface comparisons are required.")
    for verdict in receipt["originalInterfaceComparisons"].values():
        require(verdict in (ev.EXACT_MATCH, ev.EXACT_MISMATCH), "Incomplete original native comparison.")
    objects = directory / "objects"
    families = ev.family_manifest(objects)
    require(families == receipt.get("objectFamiliesSha256")
            and {name: families[name] for name in (ev.CHALLENGE, ev.CANDIDATE)} == candidate_record["candidateObjectFamilies"],
            "The exact freshly checked Axiom object families changed.")
    audit, compatibility, logs = directory / "audit", directory / "compatibility-audit", directory / "logs"
    bridge.validate_roots(read(compatibility / "original-root-types.json"), previous)
    bridge.validate_prerequisites(read(compatibility / "inspected-prerequisites.json"))
    bridge.validate_audit(read(compatibility / "audit-complete.json"), read(compatibility / "theorems.json"))
    original.validate_provider_audit(read(audit / "audit-complete.json"), read(audit / "theorems.json"),
                                    read(audit / "original-roots.json"), read(audit / "imports.json"),
                                    read(compatibility / "theorems.json"))
    executions = receipt["executions"]
    for label in ("compile-compatibility", "audit-compatibility", "replay-compatibility"):
        ev.check_execution(executions[label], logs, label)
    bridge.validate_replay(executions["replay-compatibility"], (logs / "replay-compatibility.log").read_text())
    labels = ("build-quantitative", "replay-quantitative", "build-main", "replay-main", "native-audit", "provider-audit")
    require(original.validate_fresh_executions({k: executions[k] for k in labels}, logs, native)
            == receipt["freshNativeAxiomReports"], "The fresh native axiom reports changed.")
    manifest_path = directory / "import-object-manifest.json"
    require(digest(manifest_path) == receipt["importObjectManifestSha256"], "The imported object manifest changed.")
    manifest = read(manifest_path)
    require(set(manifest) == {r["module"] for r in read(audit / "imports.json")}
            and len(manifest) == receipt["importedModuleCount"], "Incomplete imported object inventory.")
    roots = [Path(p) for p in current["leanPath"].split(os.pathsep)]
    for module, record in manifest.items():
        if module in ev.FAMILIES:
            require(record.get("role") == "provider-family" and record.get("objectsSha256") == families[module]
                    and record.get("cacheMetadataSha256") == {}, "Provider family import bytes changed: " + module)
        else:
            relative = Path(*module.split(".")).with_suffix(".olean")
            owners = [root for root in roots if (root / relative).is_file()]
            require(len(owners) == 1, "Fresh foundation import is absent or ambiguous: " + module)
            actual = ev.dependency_object_family(owners[0], module)
            require(record.get("role") == "pinned-compiler-or-package-dependency"
                    and all(record.get(key) == value for key, value in actual.items()),
                    "Current foundation object bytes differ from the fresh provider audit: " + module)
    return receipt


class Session:
    def __init__(self, args, phase):
        self.args = args
        self.deadline = time.monotonic() + args.budget_seconds
        self.ev, self.provider, self.bridge, self.previous, self.auth, self.runner, self.native, self.sources = controls(args.changes)
        self.foundation = foundation(args)
        args.out.mkdir(parents=True, exist_ok=False)
        self.logs = args.out / "logs"
        self.logs.mkdir()
        self.objects = args.out / "objects"
        self.objects.mkdir()
        self.lean = Path(self.foundation["leanPrefix"]) / "bin/lean"
        self.env = dict(os.environ, LEAN_SYSROOT=self.foundation["leanPrefix"], LEAN_NUM_THREADS="1",
                        LEAN_PATH=str(self.objects) + os.pathsep + self.foundation["leanPath"])
        self.env.pop("LEAN_SRC_PATH", None)
        self.flags = [self.lean, "-j1", "-M12000", "--tstack=65536", "-DwarningAsError=true"]
        self.status = {"phase": phase, "accepted": False, "providerIssued": False,
                       **{key: self.foundation[key] for key in CAMPAIGN_KEYS},
                       "foundationReceiptSha256": self.foundation["receiptSha256"],
                       "sourceManifest": self.sources, "previousCompiledProofObjectsUsed": False,
                       "executions": {}}
        write(args.out / "fresh-environment-verification.json", self.foundation)
        self.save()

    def save(self):
        write(self.args.out / "status.json", self.status)

    def remaining(self, requested):
        seconds = min(requested, int(self.deadline - time.monotonic()) - 120)
        require(seconds > 0, "The bounded fresh-job budget is exhausted; evidence remains unaccepted.")
        return seconds

    def command(self, arguments, label, seconds, env=None, require_success=True):
        print(label, flush=True)
        result = self.runner.command(arguments, self.args.repo, env or self.env, self.logs, label, self.remaining(seconds))
        self.status["executions"][label] = result
        self.save()
        if require_success:
            self.ev.check_execution(result, self.logs, label)
        return result

    def compile(self, module, source, root, label):
        target = (self.objects / Path(*module.split("."))).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        require(not target.exists(), "A module object exists before its fresh source compilation.")
        self.command([*self.flags, f"--root={root}", "-o", target, source], label, 15 * 60)
        require(target.is_file(), "Fresh compilation produced no object: " + module)
        return target

    def replay(self, module, label, seconds=15 * 60):
        target = (self.objects / Path(*module.split("."))).with_suffix(".olean")
        before = self.ev.object_family(self.objects, module)
        env = dict(self.env, ERH_BATCH_MODULE=module, ERH_BATCH_OLEAN=str(target))
        self.command([*self.flags, self.args.changes / "verification/axiom-main-native/ReplayOne.lean"],
                     label, seconds, env=env)
        require((self.logs / (label + ".log")).read_text().splitlines().count("KERNEL_REPLAY " + module) == 1
                and self.ev.object_family(self.objects, module) == before,
                "Fresh exact-object replay failed or changed its object: " + module)


def stream_source(session, source_input, quarantine):
    """Run the unchanged checksum-verifying source streamer and kernel driver."""
    args, logs = session.args, session.logs
    control = args.changes / "verification/axiom-main-native"
    commands = [sys.executable, control / "axiom_main_gate.py", "stream", source_input]
    target = args.out / "unused-direct-provider.olean"
    execution = ["/usr/bin/time", "-v", "-o", logs / "transport.resources.txt",
                 session.lean, "-j1", "-M11500", "--tstack=65536", "--run",
                 control / "AxiomMainNativeReplay.lean", "proof-stdin", target, quarantine]
    started = time.monotonic()
    limit = session.remaining(180 * 60)
    with (logs / "source-stream.log").open("wb") as errors, (logs / "transport.log").open("wb") as output:
        producer = subprocess.Popen(list(map(str, commands)), cwd=args.repo, env=session.env,
                                    stdout=subprocess.PIPE, stderr=errors, start_new_session=True)
        consumer = subprocess.Popen(list(map(str, execution)), cwd=args.repo, env=session.env,
                                    stdin=producer.stdout, stdout=output, stderr=subprocess.STDOUT,
                                    start_new_session=True)
        producer.stdout.close()
        try:
            consumer_code = consumer.wait(timeout=limit)
            producer_code = producer.wait(timeout=120)
        except BaseException:
            for process in (producer, consumer):
                if process.poll() is None:
                    os.killpg(process.pid, signal.SIGTERM)
            for process in (producer, consumer):
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
            raise
    result = {"sourceStreamExitCode": producer_code, "transportExitCode": consumer_code,
              "elapsedSeconds": round(time.monotonic() - started, 3),
              "transportLogSha256": digest(logs / "transport.log"),
              "sourceStreamLogSha256": digest(logs / "source-stream.log"),
              "resourceLogSha256": digest(logs / "transport.resources.txt")}
    session.status["sourceTransport"] = result
    session.save()
    require(producer_code == 0, "The complete original export/prefix checksum stream did not finish.")
    return result


def candidate(session):
    s, args, ev = session, session.args, session.ev
    require(args.source_archive and args.source_verdict, "Both original textual-export authentication archives are required.")
    control = args.changes / "verification/axiom-main-native"
    s.native.unpack(args.source_archive, args.source_verdict, args.out / "input")
    s.compile(ev.CHALLENGE, control / (ev.CHALLENGE + ".lean"), control, "build-challenge")
    s.replay(ev.CHALLENGE, "replay-challenge")
    quarantine = args.out / "quarantine"
    quarantine.mkdir()
    transport = stream_source(s, args.out / "input", quarantine)
    checkpoint = read(quarantine / "candidate-checkpoint.json")
    validate_candidate_checkpoint(checkpoint, ev)
    lines = (s.logs / "transport.log").read_text().splitlines()
    require(lines.count("AXIOM_MAIN_ORIGINAL_NATIVE_TYPE " + ev.OUTER + " " + ev.STATEMENT) == 1
            and lines.count("AXIOM_MAIN_QUARANTINED_CANDIDATE " + ev.CANDIDATE + " accepted=false") == 1,
            "Fresh original native signature or saved candidate marker is absent/ambiguous.")
    ev.copy_family(quarantine, s.objects, ev.CANDIDATE)
    s.replay(ev.CANDIDATE, "replay-candidate", 120 * 60)
    interfaces = {}
    for label, target in ev.ARCHIVED.items():
        directory = args.out / "interface" / label
        directory.mkdir(parents=True)
        execution = s.command([*s.flags, "--run", args.changes / "verification/axiom-main-continuation/CandidateInterface.lean",
                               "inspect", label, s.objects / (ev.CANDIDATE + ".olean"),
                               s.objects / (ev.CHALLENGE + ".olean"), directory],
                              "interface-" + label, 10 * 60, require_success=False)
        interfaces[label] = validate_interface(target, read(directory / "comparison.json"),
                                               read(directory / "axioms.json"), execution, ev)
    s.status.update(candidateReady=True, freshOriginalSourceReplayPassed=True,
                    independentCandidateReplayPassed=True, originalInterfaceComparisons=interfaces,
                    candidateObjectFamilies=ev.family_manifest(s.objects, (ev.CHALLENGE, ev.CANDIDATE)))
    s.save()
    # The exact compressed SOURCE remains recoverable from its authenticated
    # archival source artifacts. It is not another compiled proof input.
    (args.out / "input/original.ndjson.zst").unlink()
    receipt = {**s.status, "schema": CANDIDATE_SCHEMA, "accepted": False, "providerIssued": False,
               "sourceTransport": transport, "candidateCheckpoint": checkpoint,
               "originalSourceExport": read(args.out / "input/authenticated.json"),
               "originalSourceReceiptsUsedForInputAuthenticationOnly": True,
               "files": inventory(args.out)}
    write(args.out / "fresh-candidate-receipt.json", receipt)
    print("AXIOM_FRESH_CANDIDATE_READY providerIssued=false", flush=True)
    return args.out / "fresh-candidate-receipt.json"


def provider(session):
    s, args, ev = session, session.args, session.ev
    require(args.candidate is not None, "A candidate produced in this same workflow run is required.")
    candidate_receipt = verify_candidate_bundle(args.candidate, args.candidate_receipt_sha256,
                                                 s.foundation, s.sources)
    shutil.copyfile(args.candidate / RECEIPT_NAMES["candidate"], args.out / "candidate-receipt.json")
    validate_candidate_checkpoint(candidate_receipt["candidateCheckpoint"], ev)
    for module in (ev.CHALLENGE, ev.CANDIDATE):
        ev.copy_family(args.candidate / "objects", s.objects, module)
    before = ev.family_manifest(s.objects, (ev.CHALLENGE, ev.CANDIDATE))
    require(before == candidate_receipt["candidateObjectFamilies"], "Staged fresh candidate objects differ.")
    bridge_root = args.changes / "verification/axiom-compatibility-bridge"
    s.compile(ev.ADAPTER, bridge_root / (ev.ADAPTER + ".lean"), bridge_root, "compile-compatibility")
    adapter_audit = args.out / "compatibility-audit"
    adapter_audit.mkdir()
    s.command([*s.flags, "--run", bridge_root / "AuditCompatibility.lean", "inspect",
               s.objects / (ev.CANDIDATE + ".olean"), s.objects / (ev.CHALLENGE + ".olean"),
               s.objects / (ev.ADAPTER + ".olean"), adapter_audit], "audit-compatibility", 10 * 60)
    s.bridge.validate_roots(read(adapter_audit / "original-root-types.json"), s.previous)
    s.bridge.validate_prerequisites(read(adapter_audit / "inspected-prerequisites.json"))
    s.bridge.validate_audit(read(adapter_audit / "audit-complete.json"), read(adapter_audit / "theorems.json"))
    require((s.logs / "audit-compatibility.log").read_text().splitlines().count(
        "AXIOM_COMPATIBILITY_AUDIT_COMPLETE targets=6 providerIssued=false") == 1,
        "The exact six-theorem compatibility audit marker is missing.")
    s.replay(ev.ADAPTER, "replay-compatibility", 45 * 60)
    entries = args.changes / "verification/axiom-compatible-provider/entries"
    for label, module in (("quantitative", ev.QUANTITATIVE), ("main", ev.MAIN)):
        source = (entries / Path(*module.split("."))).with_suffix(".lean")
        s.compile(module, source, entries, "build-" + label)
        s.replay(module, "replay-" + label)
    objects_before = ev.family_manifest(s.objects)
    s.command([*s.flags, args.changes / "verification/axiom-main-native/AuditAxiomMain.lean"], "native-audit", 10 * 60)
    audit = args.out / "audit"
    audit.mkdir()
    s.command([*s.flags, "--run", args.changes / "verification/axiom-compatible-provider/AuditProvider.lean",
               "inspect", s.objects, audit], "provider-audit", 15 * 60)
    s.provider.validate_provider_audit(read(audit / "audit-complete.json"), read(audit / "theorems.json"),
                                      read(audit / "original-roots.json"), read(audit / "imports.json"),
                                      read(adapter_audit / "theorems.json"))
    labels = ("build-quantitative", "replay-quantitative", "build-main", "replay-main", "native-audit", "provider-audit")
    executions = {label: s.status["executions"][label] for label in labels}
    axioms = s.provider.validate_fresh_executions(executions, s.logs, s.native)
    imported = s.provider.import_manifest(read(audit / "imports.json"), s.objects,
                                          [Path(path) for path in s.foundation["leanPath"].split(os.pathsep)])
    write(args.out / "import-object-manifest.json", imported)
    require(ev.family_manifest(s.objects) == objects_before
            and {name: ev.object_family(s.objects, name) for name in (ev.CHALLENGE, ev.CANDIDATE)} == before,
            "The exact freshly audited/replayed provider families changed.")
    require(controls(args.changes)[-1] == s.sources, "Proof/audit sources changed during the fresh provider job.")
    # Reverify all imported object bytes at the end, including the foundation.
    require(s.provider.import_manifest(read(audit / "imports.json"), s.objects,
            [Path(path) for path in s.foundation["leanPath"].split(os.pathsep)]) == imported,
            "The complete fresh provider import inventory changed after audit.")
    s.status.update(accepted=True, providerIssued=True, freshOriginalSourceReplayPassed=True,
                    freshCompatibilityProofAndReplayPassed=True, bothFreshEntryReplaysPassed=True,
                    finalNativeAuditPassed=True, candidateReceiptSha256=args.candidate_receipt_sha256)
    s.save()
    receipt = {**s.status, "schema": PROVIDER_SCHEMA,
               "nativeStatement": ev.STATEMENT, "publicTheorems": [ev.INNER, ev.OUTER],
               "freshNativeAxiomReports": axioms, "objectFamiliesSha256": objects_before,
               "allFiveModuleFamilies": list(ev.FAMILIES), "importedModuleCount": len(imported),
               "importObjectManifestSha256": digest(args.out / "import-object-manifest.json"),
               "originalInterfaceComparisons": candidate_receipt["originalInterfaceComparisons"],
               "bothOriginalWrapperObligationsRetained": True, "newMathematicalPremiseIntroduced": False,
               "oldProviderReceiptWritten": False, "downstreamConsumerOrAnalyticAcceptanceClaimed": False,
               "files": inventory(args.out)}
    write(args.out / "fresh-provider-receipt.json", receipt)
    verify_fresh_provider_bundle(args.out, digest(args.out / "fresh-provider-receipt.json"),
                                 s.foundation, args.changes)
    print("AXIOM_FRESH_COMPATIBILITY_PROVIDER_ISSUED", flush=True)
    return args.out / "fresh-provider-receipt.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("check", "candidate", "provider"))
    for name in ("repo", "changes", "fresh-environment", "dependency-objects", "out",
                 "source-archive", "source-verdict", "candidate"):
        parser.add_argument("--" + name, type=Path, required=name == "changes")
    parser.add_argument("--candidate-receipt-sha256")
    parser.add_argument("--budget-seconds", type=int, default=300 * 60)
    args = parser.parse_args()
    args.changes = args.changes.resolve()
    if args.phase == "check":
        result = controls(args.changes)
        print(json.dumps({"checkedOriginalSources": result[-1], "accepted": False, "providerIssued": False}, indent=2))
        return
    require(all(getattr(args, name) is not None for name in
                ("repo", "fresh_environment", "dependency_objects", "out")), "All hosted paths are required.")
    require(300 <= args.budget_seconds <= 330 * 60,
            "Fresh-job budget must leave room for hosted artifact retention (300..19800 seconds).")
    # Preserve artifact-root symlinks for the verifiers to reject before resolve.
    for name in ("repo", "out", "fresh_environment", "source_archive", "source_verdict"):
        if getattr(args, name) is not None:
            setattr(args, name, getattr(args, name).resolve())
    session = None
    try:
        session = Session(args, args.phase)
        receipt = candidate(session) if args.phase == "candidate" else provider(session)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as output:
                output.write("receipt_sha256=" + digest(receipt) + "\n")
    except BaseException as error:
        if session is not None:
            receipt = args.out / RECEIPT_NAMES[args.phase]
            if receipt.exists():
                receipt.rename(args.out / ("rejected-" + receipt.name))
            session.status.update(accepted=False, providerIssued=False, error=str(error))
            session.save()
            (args.out / "failure.txt").write_text(traceback.format_exc())
        raise


if __name__ == "__main__":
    main()
