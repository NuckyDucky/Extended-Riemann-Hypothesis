"""Issue a distinct Hu compatibility provider only after every carried and fresh gate."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys
import traceback

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import evidence as E

WORKFLOW = ".github/workflows/hu-compatible-provider.yml"
JOB_NAME = "Issue exact Hu compatibility provider"
SOURCE_FILES = [WORKFLOW, *["verification/hu-compatible-provider/" + name for name in (
    "AuditProvider.lean", "HeckeSevenEighthsSolution.lean", "provider.py", "evidence.py",
    "input-pins.json", "README.md", "tests/test_provider.py")]]
SUFFIXES = (".olean", ".olean.server", ".olean.private")


def source_binding(repo):
    files = {relative: E.digest(repo / relative) for relative in SOURCE_FILES}
    return {"filesSha256": files,
            "sourceSetSha256": sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()}


def family(directory, module):
    found = sorted(p for p in directory.iterdir() if p.name.startswith(module + ".olean"))
    E.require(any(p.name == module + ".olean" for p in found), "Missing base object: " + module)
    E.require(all(p.is_file() and not p.is_symlink() and p.name in {module + s for s in SUFFIXES}
                  for p in found), "Unknown or unsafe object sidecar: " + module)
    return {p.name: {"sha256": E.digest(p), "bytes": p.stat().st_size} for p in found}


def object_manifest(directory, modules=E.FAMILIES):
    result = {module: family(directory, module) for module in modules}
    expected = {filename for entries in result.values() for filename in entries}
    actual = {p.name for p in directory.iterdir()}
    E.require(actual == expected, "Unexplained staged object family or missing sidecar.")
    return result


def stage_family(source, destination, module, expected):
    observed = family(source, module)
    E.require({name: row["sha256"] for name, row in observed.items()} == expected,
              "A staged input family differs from its completed replay receipt: " + module)
    for filename in observed:
        # Hard links save a second large local candidate copy; no symlink or renamed module is allowed.
        try:
            os.link(source / filename, destination / filename)
        except OSError:
            shutil.copyfile(source / filename, destination / filename)
    E.require(family(destination, module) == observed, "Staging changed an authenticated object family.")


def validate_fresh_audit(report, rows, roots, carried_adapter, previous, bridge):
    targets = [*bridge.TARGETS, E.ENTRY]
    E.require(report.get("schema") == "hu-compatible-provider-audit-v1"
              and report.get("accepted") is False and report.get("providerIssued") is False
              and report.get("nativeEntryAuditCompleted") is True
              and report.get("freshOriginalWitnessChecksPerformed") is False
              and report.get("originalMismatchRechecked") is False
              and report.get("independentEntryReplayPerformed") is False
              and report.get("expectedStatementName") == E.STATEMENT
              and report.get("targets") == targets and report.get("resolvedObjectFamilies") == E.FAMILIES,
              "Fresh canonical entry audit is incomplete or claims an unperformed original gate.")
    previous.validate_roots(roots)
    E.require(E.text_hash(roots.get("originalRootProofExpr")) == E.ROOT_PROOF_SHA256,
              "Fresh native entry import no longer contains the exact original proof.")
    E.require([row.get("name") for row in rows] == targets, "Fresh dependency audit dropped a checked theorem.")
    for row in rows:
        name = row["name"]
        is_entry = name == E.ENTRY
        E.require(row.get("owner") == (E.ENTRY_MODULE if is_entry else E.ADAPTER_MODULE)
                  and row.get("standardAxiomsOnly") is True and set(row.get("axioms", [])) <= E.STANDARD
                  and isinstance(row.get("proofConstants"), list)
                  and isinstance(row.get("typeExpr"), str) and bool(row["typeExpr"])
                  and isinstance(row.get("proofExpr"), str) and bool(row["proofExpr"])
                  and row.get("canonicalEntry") is is_entry
                  and row.get("nativeWrapper") is (name == E.WRAPPER),
                  "Fresh theorem type, owner, proof or axiom set is invalid.")
        if is_entry or name == E.WRAPPER:
            E.require(row.get("exactNativeComparison") == E.EXACT_MATCH
                      and len(row["axioms"]) == 3 and set(row["axioms"]) == E.STANDARD,
                      "Canonical entry or checked wrapper failed its exact full native type/axiom gate.")
        else:
            E.require(row.get("exactNativeComparison") is None, "A helper was presented as the native entry.")
        if is_entry:
            E.require(row.get("proofIsDirectWrapperConstant") is True and row["proofConstants"] == [E.WRAPPER],
                      "Canonical entry must directly use the checked nativeHecke proof.")
        else:
            expected = carried_adapter["theoremExpressionSha256"][name]
            E.require({key: E.text_hash(row[key]) for key in ("typeExpr", "proofExpr")} == expected,
                      "A checked compatibility theorem type or proof changed in the new entry environment.")
    dependencies = {
        bridge.TARGETS[0]: {"HuArchived.hasFDerivAtFilter_iff_isLittleO", "hasFDerivAtFilter_iff_isLittleO"},
        bridge.TARGETS[1]: {bridge.TARGETS[0]},
        bridge.TARGETS[2]: {bridge.TARGETS[1]},
        bridge.TARGETS[3]: {bridge.TARGETS[2]},
        E.WRAPPER: {E.ROOT, bridge.TARGETS[3]},
        E.ENTRY: {E.WRAPPER},
    }
    for row in rows:
        E.require(dependencies[row["name"]] <= set(row["proofConstants"]),
                  "A required original-to-wrapper-to-entry proof dependency was lost.")


def validate_replay(execution, text):
    E.require(execution.get("exitCode") == 0 and execution.get("timedOut") is False
              and text.splitlines().count("KERNEL_REPLAY " + E.ENTRY_MODULE) == 1,
              "The exact new canonical entry did not complete its independent named replay.")


def current_identity(auth):
    run_id = int(os.environ["GITHUB_RUN_ID"])
    attempt = int(os.environ["GITHUB_RUN_ATTEMPT"])
    run = auth.api_json(f"actions/runs/{run_id}/attempts/{attempt}")
    E.require(run.get("head_sha") == os.environ["GITHUB_SHA"] and run.get("path") == WORKFLOW
              and run.get("run_attempt") == attempt and run.get("head_branch") == auth.BRANCH
              and run.get("repository", {}).get("id") == auth.REPOSITORY_ID
              and run.get("head_repository", {}).get("id") == auth.REPOSITORY_ID,
              "New provider run is not the exact authorized checkout/workflow.")
    jobs = auth.api_json(f"actions/runs/{run_id}/attempts/{attempt}/jobs")["jobs"]
    own = [job for job in jobs if job.get("name") == JOB_NAME and job.get("head_sha") == os.environ["GITHUB_SHA"]
           and job.get("run_id") == run_id and job.get("run_attempt") == attempt]
    E.require(len(own) == 1, "Cannot bind new provider checks to one exact GitHub job.")
    return {"runId": run_id, "jobId": own[0]["id"], "runAttempt": attempt,
            "sourceCommit": os.environ["GITHUB_SHA"], "workflow": WORKFLOW,
            "runUrl": f"https://github.com/{auth.REPOSITORY}/actions/runs/{run_id}",
            "jobUrl": f"https://github.com/{auth.REPOSITORY}/actions/runs/{run_id}/job/{own[0]['id']}"}


def run(repo, work, inputs, stage, output, expected_sources):
    output.mkdir(parents=True, exist_ok=False)
    receipt = {"schema": "hu-compatible-provider-v1", "schemaVersion": 1,
               "accepted": False, "providerIssued": False,
               "scope": "Exact native Hecke seven-eighths statement through a checked compatibility adapter",
               "originalIssuerPassed": False, "originalIssuerInvoked": False,
               "originalRelocatedRootDefinitionallyEqual": False,
               "freshOriginalWitnessChecksPerformed": False, "freshCandidateReplayPerformed": False,
               "freshAdapterCompilationPerformed": False, "freshAdapterReplayPerformed": False,
               "canonicalEntryCompiled": False, "freshNativeTypeAxiomDependencyAuditPassed": False,
               "canonicalEntryIndependentReplayPassed": False, "completeObjectManifestVerified": False,
               "downstreamConsumerUpdated": False, "executions": {}}
    E.write(output / "provider-result.json", receipt)
    try:
        protected = E.load_protected(repo)
        bridge, previous, auth, runner, _, native = protected
        E.require(repo == HERE.parents[1] and runner.capture(["git", "rev-parse", "HEAD"], repo)
                  == os.environ.get("GITHUB_SHA"), "Provider source is not the current workflow checkout.")
        binding = source_binding(repo)
        E.require(binding["sourceSetSha256"] == expected_sources,
                  "Provider sources differ from the exact cheap-smoke source binding.")
        receipt["sourceBinding"] = binding
        receipt["currentExecution"] = current_identity(auth)
        for label, record in E.pins()["inputs"].items():
            download = E.read(inputs / (label + "-download.json"))
            E.check_metadata(record, download["artifact"], download["run"], download["job"])
            E.require(download.get("authenticated") is True
                      and E.digest(inputs / (label + ".zip")) == record["sha256"],
                      "Completed input artifact authentication was lost.")
        sealed = auth.verify_bundle(repo, work)
        carried_original = E.verify_original(repo, inputs / "original", protected)
        carried_adapter = E.verify_adapter(inputs / "adapter", protected)
        E.require(E.digest(work / "quarantine/hygiene-manifest.json")
                  == E.digest(inputs / "original/hu-memory-provider/quarantine/hygiene-manifest.json"),
                  "Original checks and candidate objects refer to different manifests.")
        receipt["carriedGates"] = {"original": carried_original, "adapter": carried_adapter}
        receipt["candidateManifestSha256"] = auth.MANIFEST_SHA256
        receipt["candidateArtifactId"] = auth.ARTIFACT_ID
        receipt["candidateArtifactSha256"] = auth.ARTIFACT_SHA256
        receipt["candidateObjectSha256"] = auth.CANDIDATE_SHA256
        receipt["nativeStatement"] = E.STATEMENT
        receipt["canonicalEntry"] = E.ENTRY
        receipt["checkedCompatibilityTheorem"] = E.WRAPPER
        receipt["originalArchivedTheorem"] = E.ROOT
        receipt["sourceExportSha256"] = native.EXPORT_SHA
        receipt["stableLeanCommit"] = auth.LEAN_COMMIT
        receipt["stableMathlibCommit"] = auth.MATHLIB_COMMIT
        receipt["originalProtectedSourcesSha256"] = auth.PROTECTED
        receipt["completedCompatibilitySourcesSha256"] = E.PROTECTED
        receipt["configurationSha256"] = auth.CONFIGURATIONS
        E.write(output / "provider-result.json", receipt)
        prefix = Path(runner.capture(["lake", "env", "lean", "--print-prefix"], repo))
        lean = prefix / "bin/lean"
        E.require(runner.capture([lean, "--version"], repo) == auth.VERSION
                  and runner.capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
                  == auth.MATHLIB_COMMIT, "Unexpected provider compiler or Mathlib revision.")
        stage.mkdir(parents=True, exist_ok=False)
        for module, origin, root in ((auth.CHALLENGE, work / "objects", "objects"),
                                     (auth.CANDIDATE, work / "quarantine", "quarantine")):
            expected = {Path(path).name: value for path, value in sealed["files"].items()
                        if path.startswith(root + "/" + module + ".olean")}
            stage_family(origin, stage, module, expected)
        stage_family(inputs / "adapter/objects", stage, E.ADAPTER_MODULE,
                     carried_adapter["adapterObjectsSha256"])
        prior_objects = object_manifest(stage, E.FAMILIES[:-1])
        paths = [stage, *sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean"))]
        env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(map(str, paths)))
        env.pop("LEAN_SRC_PATH", None)
        flags = [lean, "-j1", "-M12000", "--tstack=65536", "-DwarningAsError=true"]
        entry_object = stage / (E.ENTRY_MODULE + ".olean")
        execution = runner.command([*flags, f"--root={HERE}", "-o", entry_object,
                                    HERE / "HeckeSevenEighthsSolution.lean"], repo, env, output, "compile-entry", 10 * 60)
        receipt["executions"]["compile"] = execution
        E.write(output / "provider-result.json", receipt)
        E.require(execution["exitCode"] == 0 and execution["timedOut"] is False and entry_object.is_file(),
                  "Canonical entry did not compile; no provider may be issued.")
        formulas = native.theorem_axioms(output / "compile-entry.log")
        E.require(set(formulas) == {E.ENTRY} and set(formulas[E.ENTRY]) == E.STANDARD,
                  "Canonical entry build has an unexpected transitive axiom report.")
        receipt["canonicalEntryCompiled"] = True
        manifest = object_manifest(stage)
        E.require({key: manifest[key] for key in E.FAMILIES[:-1]} == prior_objects,
                  "Entry compilation changed a previously checked provider object family.")
        receipt["objects"] = manifest
        audit = output / "audit"
        audit.mkdir()
        execution = runner.command([*flags, "--run", HERE / "AuditProvider.lean", "inspect", stage, audit],
                                   repo, env, output, "audit-entry", 5 * 60)
        receipt["executions"]["audit"] = execution
        E.write(output / "provider-result.json", receipt)
        E.require(execution["exitCode"] == 0 and execution["timedOut"] is False,
                  "Fresh canonical native type/axiom/dependency audit did not complete.")
        rows = E.read(audit / "theorems.json")
        validate_fresh_audit(E.read(audit / "audit-complete.json"), rows,
                             E.read(audit / "original-root-types.json"), carried_adapter, previous, bridge)
        E.require((output / "audit-entry.log").read_text().splitlines().count(
            "HU_COMPATIBLE_PROVIDER_ENTRY_AUDIT_COMPLETE targets=6 providerIssued=false") == 1,
            "Fresh entry audit completion marker is absent or ambiguous.")
        receipt["freshNativeTypeAxiomDependencyAuditPassed"] = True
        receipt["freshAxiomReports"] = {row["name"]: sorted(row["axioms"]) for row in rows}
        receipt["freshTheoremExpressionSha256"] = {
            row["name"]: {field: E.text_hash(row[field]) for field in ("typeExpr", "proofExpr")} for row in rows}
        receipt["auditFilesSha256"] = {path.name: E.digest(path) for path in audit.iterdir()}
        E.write(output / "provider-result.json", receipt)
        replay_env = dict(env, ERH_BATCH_MODULE=E.ENTRY_MODULE, ERH_BATCH_OLEAN=str(entry_object))
        execution = runner.command([*flags, repo / "verification/hu-native/ReplayOne.lean"],
                                   repo, replay_env, output, "replay-entry", 15 * 60)
        receipt["executions"]["replay"] = execution
        E.write(output / "provider-result.json", receipt)
        validate_replay(execution, (output / "replay-entry.log").read_text())
        E.require(object_manifest(stage) == manifest, "Audited and independently replayed object families differ.")
        auth.verify_bundle(repo, work)
        E.load_protected(repo)
        E.require(source_binding(repo) == binding, "Smoke-bound provider sources changed during execution.")
        receipt["canonicalEntryIndependentReplayPassed"] = True
        receipt["completeObjectManifestVerified"] = True
        receipt["objectStorage"] = {
            auth.CANDIDATE: {"kind": "authenticated-existing-candidate-artifact", "artifactId": auth.ARTIFACT_ID,
                "archiveSha256": auth.ARTIFACT_SHA256, "archivePath": "quarantine/" + auth.CANDIDATE + ".olean",
                "alreadyRetainedCopy": E.read(inputs / "adapter/compatibility-result.json")["alreadyRetainedCandidate"],
                "copiedAgainByProviderWorkflow": False},
            **{module: {"kind": "this-provider-artifact", "directory": "objects"}
               for module in E.FAMILIES if module != auth.CANDIDATE},
        }
        # Complete four-family manifest, while retaining only new/small objects in this artifact.
        objects = output / "objects"
        objects.mkdir()
        for module in E.FAMILIES:
            if module == auth.CANDIDATE:
                continue
            for filename in manifest[module]:
                shutil.copyfile(stage / filename, objects / filename)
            E.require(family(objects, module) == manifest[module], "Retained provider object differs from checked bytes.")
        E.write(output / "object-manifest.json", {"schema": "hu-compatible-provider-objects-v1",
                "modules": E.FAMILIES, "objects": manifest, "storage": receipt["objectStorage"],
                "candidateRenamed": False, "selfContainedWithoutCandidateArtifact": False})
        receipt["objectManifestSha256"] = E.digest(output / "object-manifest.json")
        receipt.update(accepted=True, providerIssued=True)
        E.write(output / "provider-receipt.json", receipt)
    except BaseException as error:
        receipt["error"] = str(error)
        (output / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
    finally:
        E.write(output / "provider-result.json", receipt)
    print("HU_COMPATIBLE_PROVIDER_ISSUED originalIssuerPassed=false originalRootDefinitionalMatch=false")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-sources", type=Path)
    parser.add_argument("--fetch-evidence", action="store_true")
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--expected-source-set-sha256")
    args = parser.parse_args()
    if args.verify_sources:
        E.load_protected(args.verify_sources.resolve())
        print("HU_COMPATIBLE_PROVIDER_PROTECTED_SOURCES_UNCHANGED")
    elif args.fetch_evidence:
        E.require(args.repo and args.inputs, "Missing completed-evidence download arguments.")
        E.fetch(args.repo.resolve(), args.inputs.resolve())
    else:
        E.require(all((args.repo, args.work, args.inputs, args.stage, args.out, args.expected_source_set_sha256)),
                  "Missing compatible-provider run arguments.")
        run(args.repo.resolve(), args.work.resolve(), args.inputs.resolve(), args.stage.resolve(),
            args.out.resolve(), args.expected_source_set_sha256)


if __name__ == "__main__":
    main()
