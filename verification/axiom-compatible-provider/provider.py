"""Issue a distinct compatibility provider only after every carried and fresh gate.

Original issuers, receipts and failed archived-root comparisons remain unchanged.
The provider artifact retains new entry objects; its complete five-family
manifest explicitly references the already-retained candidate and adapter.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import traceback
import zipfile

import evidence as ev

HERE = Path(__file__).resolve().parent
SCHEMA = "erh-axiom-compatible-provider-v1"
RECEIPT = "axiom-compatible-provider-receipt.json"
TARGETS = [
    (ev.INNER, ev.QUANTITATIVE, ev.ADAPTER + ".nativeQuantitative"),
    (ev.OUTER, ev.MAIN, ev.INNER),
    (ev.ADAPTER + ".nativeMain", ev.ADAPTER, ev.ARCHIVED["main"]),
    (ev.ADAPTER + ".nativeQuantitative", ev.ADAPTER, ev.ARCHIVED["quantitative"]),
]


def source_bytes(manifest):
    return (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()


def require_source_binding(repo, expected):
    manifest = ev.source_manifest(repo)
    ev.require(sha256(source_bytes(manifest)).hexdigest() == expected,
               "Provider source bytes differ from the exact hosted smoke-bound sources.")
    return manifest


def validate_archive_copy(bundle):
    archive_path = bundle.parent / "archive.zip"
    spec = ev.ARTIFACTS["bridge"]
    ev.require(archive_path.stat().st_size == spec["bytes"] and ev.digest(archive_path) == spec["sha256"],
               "Authenticated successful adapter ZIP changed after download.")
    with zipfile.ZipFile(archive_path) as archive:
        expected = {i.filename: sha256(archive.read(i)).hexdigest() for i in archive.infolist() if not i.is_dir()}
    actual = {str(p.relative_to(bundle)): ev.digest(p) for p in bundle.rglob("*") if p.is_file()}
    ev.require(expected == actual and not any(p.is_symlink() for p in bundle.rglob("*")),
               "Extracted compatibility evidence differs from its authenticated ZIP members.")


def validate_provider_audit(report, theorems, roots, imports, bridge_theorems):
    ev.require(report.get("schema") == "axiom-compatible-provider-audit-v1"
               and report.get("auditCompleted") is True and report.get("providerIssued") is False
               and report.get("privateImportsRequested") is True
               and report.get("allFiveFamilyPathsChecked") is True
               and report.get("originalNativeDefinitionalComparisonsRepeated") is False
               and report.get("families") == list(ev.FAMILIES)
               and report.get("targets") == [x[0] for x in TARGETS]
               and report.get("expectedStatementName") == ev.STATEMENT,
               "Final audit omitted or changed an exact target, object-family or scope gate.")
    ev.require(roots.get("originalMainName") == ev.ARCHIVED["main"]
               and roots.get("originalQuantitativeName") == ev.ARCHIVED["quantitative"]
               and roots.get("expectedStatementName") == ev.STATEMENT
               and roots.get("originalNativeDefinitionalComparisonsRepeated") is False
               and ev.string_hash(roots.get("originalMainTypeExpr")) == ev.ROOT_TYPE_SHA256
               and ev.string_hash(roots.get("originalQuantitativeTypeExpr")) == ev.ROOT_TYPE_SHA256
               and ev.string_hash(roots.get("expectedExpandedExpr")) == ev.NATIVE_TYPE_SHA256
               and all(ev.string_hash(roots.get(key)) == value for key, value in ev.ROOT_PROOFS.items()),
               "The actual original proof/type or unchanged native statement differs from the authenticated wrapper evidence.")
    ev.require([r.get("name") for r in theorems] == [x[0] for x in TARGETS], "Both new entries and both verified wrappers are required.")
    original_wrappers = {r["name"]: r for r in bridge_theorems if r["nativeWrapper"]}
    for record, (name, module, dependency) in zip(theorems, TARGETS):
        ev.require(record.get("owner") == module and record.get("requiredDirectDependency") == dependency
                   and dependency in record.get("proofConstants", [])
                   and record.get("exactNativeComparison") == ev.EXACT_MATCH
                   and len(record.get("axioms", [])) == 3 and set(record.get("axioms", [])) == ev.STANDARD
                   and isinstance(record.get("typeExpr"), str) and bool(record["typeExpr"])
                   and isinstance(record.get("proofExpr"), str) and bool(record["proofExpr"]),
                   "An exact entry/wrapper type, proof dependency or axiom gate failed: " + name)
        if name in original_wrappers:
            prior = original_wrappers[name]
            ev.require(record["typeExpr"] == prior["typeExpr"] and record["proofExpr"] == prior["proofExpr"]
                       and record["proofConstants"] == prior["proofConstants"],
                       "A previously verified Main or quantitative wrapper was substituted.")
    names = [r.get("module") for r in imports]
    ev.require(report.get("importedModuleCount") == len(names) and len(names) == len(set(names))
               and set(ev.FAMILIES) <= set(names) and all(isinstance(n, str) and n for n in names),
               "The final import inventory omits or duplicates actual modules.")


def import_manifest(imports, staged, dependency_roots):
    result = {}
    staged = staged.resolve()
    allowed = [p.resolve() for p in dependency_roots]
    for record in imports:
        module = record["module"]
        path = Path(record["olean"])
        ev.require(path.is_absolute() and path.is_file() and not path.is_symlink()
                   and path.resolve() == path, "An import path is missing or is not its recorded real path.")
        relative = Path(*module.split(".")).with_suffix(".olean")
        if module in ev.FAMILIES:
            root = staged
            ev.require(path == root / relative, "A provider import was shadowed by another module object.")
            role = "provider-family"
            inventory = {"objectsSha256": ev.object_family(root, module), "cacheMetadataSha256": {}}
        else:
            roots = [p for p in allowed if path == p / relative]
            ev.require(len(roots) == 1, "An imported module lies outside the exact compiler/package object roots: " + module)
            root, role = roots[0], "pinned-compiler-or-package-dependency"
            inventory = ev.dependency_object_family(root, module)
        result[module] = {"role": role, "resolvedOlean": str(path), **inventory}
    ev.require(set(result) == {r["module"] for r in imports}, "The import hash manifest is incomplete.")
    return result


def validate_fresh_executions(executions, output, native):
    expected = {"build-quantitative", "replay-quantitative", "build-main", "replay-main", "native-audit", "provider-audit"}
    ev.require(set(executions) == expected, "A fresh entry build/replay/type/axiom execution was omitted.")
    for label, execution in executions.items():
        ev.check_execution(execution, output, label)
    for label, module in (("quantitative", ev.QUANTITATIVE), ("main", ev.MAIN)):
        ev.require((output / ("replay-" + label + ".log")).read_text().splitlines().count("KERNEL_REPLAY " + module) == 1,
                   "A fresh named entry replay is absent or ambiguous: " + module)
    axioms = native.theorem_axioms(output / "native-audit.log")
    ev.require(set(axioms) == {ev.INNER, ev.OUTER}
               and all(len(a) == 3 and set(a) == ev.STANDARD for a in axioms.values()),
               "The unchanged native audit did not report exactly both public entries with standard axioms.")
    ev.require((output / "provider-audit.log").read_text().splitlines().count(
        "AXIOM_COMPATIBLE_PROVIDER_AUDIT_COMPLETE targets=4 families=5") == 1,
        "The final four-target/five-family audit marker is missing or ambiguous.")
    return axioms


def prepare(repo, inputs, expected):
    require_source_binding(repo, expected)
    bridge, previous, auth, _, _ = ev.load_controls(repo)
    ev.validate_carried_evidence(repo, auth)
    inputs.mkdir(parents=True, exist_ok=False)
    bundle = ev.fetch_artifact("bridge", inputs / "bridge", auth)
    validate_archive_copy(bundle)
    receipt = ev.validate_bridge(bundle, bridge, previous, auth)
    ev.write(inputs / "prepared.json", {"accepted": False, "providerIssued": False,
        "compatibilityVerified": receipt["compatibilityVerified"], "sourceManifestSha256": expected,
        "bridgeArtifact": ev.ARTIFACTS["bridge"], "carriedLedgerCommit": ev.CARRIED_LEDGER_COMMIT,
        "oldContinuationArchivesDownloaded": False})
    print("AXIOM_COMPATIBLE_PROVIDER_INPUTS_AUTHENTICATED providerIssued=false")


def issue_evidence(repo, work, bundle, staged, output, source_hash, executions, controls):
    bridge, previous, auth, _, native = controls
    sources = require_source_binding(repo, source_hash)
    original = ev.carried_original(repo, work, auth)
    carried = ev.validate_carried_evidence(repo, auth)
    validate_archive_copy(bundle)
    compatibility = ev.validate_bridge(bundle, bridge, previous, auth)
    axioms = validate_fresh_executions(executions, output, native)
    audit = output / "audit"
    reports, roots, imports = ev.read(audit / "theorems.json"), ev.read(audit / "original-roots.json"), ev.read(audit / "imports.json")
    validate_provider_audit(ev.read(audit / "audit-complete.json"), reports, roots, imports,
                            ev.read(bundle / "audit/theorems.json"))
    objects = ev.family_manifest(staged)
    ev.require(objects[ev.CANDIDATE] == {ev.CANDIDATE + ".olean": auth.CANDIDATE_SHA256}
               and objects[ev.CHALLENGE] == ev.object_family(work / "objects", ev.CHALLENGE)
               and objects[ev.ADAPTER] == {ev.ADAPTER + ".olean": ev.ADAPTER_SHA256},
               "A carried original or verified adapter object was altered in provider staging.")
    new_objects = ev.family_manifest(output / "new-objects", (ev.QUANTITATIVE, ev.MAIN))
    ev.require(new_objects == {name: objects[name] for name in (ev.QUANTITATIVE, ev.MAIN)},
               "Retained new entry objects differ from the audited and replayed objects.")
    imported = ev.read(output / "import-object-manifest.json")
    ev.require(set(imported) == {r["module"] for r in imports}, "Retained import manifest lost modules.")
    for module, record in imported.items():
        expected_path = Path(record["resolvedOlean"])
        base = expected_path
        for _ in module.split("."):
            base = base.parent
        actual_inventory = ({"objectsSha256": ev.object_family(base, module), "cacheMetadataSha256": {}}
                            if record["role"] == "provider-family" else ev.dependency_object_family(base, module))
        ev.require(record["objectsSha256"] == actual_inventory["objectsSha256"]
                   and record["cacheMetadataSha256"] == actual_inventory["cacheMetadataSha256"],
                   "An imported object family changed after audit: " + module)
    return {
        "schema": SCHEMA, "accepted": True, "providerIssued": True,
        "scope": "Exact native Axiom Main and quantitative public entries through independently checked compatibility wrappers; no unconditional ERH or downstream analytic acceptance",
        "repository": ev.REPOSITORY, "currentRun": os.environ.get("GITHUB_RUN_ID"),
        "currentCommit": os.environ.get("GITHUB_SHA"), "currentWorkflowJob": os.environ.get("GITHUB_JOB"),
        "originalIssuerInvoked": False, "oldProviderReceiptWritten": False,
        "originalArchivedRootNativeComparison": {name: ev.EXACT_MISMATCH for name in ev.ARCHIVED.values()},
        "newPublicEntryNativeComparison": {ev.INNER: ev.EXACT_MATCH, ev.OUTER: ev.EXACT_MATCH},
        "nativeStatement": ev.STATEMENT, "publicTheorems": [ev.INNER, ev.OUTER],
        "bothOriginalWrapperObligationsRetained": True,
        "upstreamMainSourceSha256": ev.MAIN_SOURCE_SHA256,
        "publicEntrySourceSha256": {module: ev.digest(HERE / "entries" / Path(*module.split(".")).with_suffix(".lean"))
                                   for module in (ev.QUANTITATIVE, ev.MAIN)},
        "mainSourceTransformation": "Exact pinned module header adapted to ordinary imports: remove initial module and expose/public section, public import -> import; complete namespace/theorem/proof body unchanged",
        "quantitativeSourceTransformation": "Exact pinned module header adapted to ordinary imports; import AxiomDedekindTransportedProof -> AxiomDifferentiabilityCompatibility and original quantitative RHS -> nativeQuantitative; exact theorem statement unchanged",
        "lean": auth.VERSION, "mathlib": auth.MATHLIB_COMMIT,
        "sourceManifestSha256": source_hash, "sourceSha256": sources,
        "configurationSha256": {name: ev.digest(repo / name) for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")},
        "carriedOriginalGates": original,
        "carriedIndependentReplayAndMismatches": carried,
        "checkedCompatibility": {"artifact": ev.ARTIFACTS["bridge"], "receiptSha256": ev.BRIDGE_RECEIPT_SHA256,
            "candidateSha256": auth.CANDIDATE_SHA256, "adapterObjectsSha256": compatibility["adapterObjectsSha256"],
            "originalRootProofExprSha256": compatibility["originalRootProofExprSha256"],
            "exactNativeWrapperTypeMatched": True, "checkedCompatibilityProofPassed": True,
            "adapterIndependentReplayPassed": True, "compatibilityReplayedAgain": False},
        "freshEntryExecutions": executions, "freshNativeAxiomReports": axioms,
        "freshEntryReplayedModules": [ev.QUANTITATIVE, ev.MAIN],
        "freshAuditedTargets": [x[0] for x in TARGETS],
        "allFiveModuleFamilies": list(ev.FAMILIES), "objectFamiliesSha256": objects,
        "retainedNewObjectFamiliesSha256": new_objects,
        "objectRetention": {"newEntryObjects": "new-objects/", "completeCandidateCopiedAgain": False,
            "originalCandidateArtifactId": auth.ARTIFACT_ID, "originalCandidateArtifactSha256": auth.ARTIFACT_SHA256,
            "alreadyRetainedCandidateCopyArtifactId": 16005951567,
            "alreadyRetainedCandidateCopyOuterZipSha256": "b00d5099cbe2a4b91073f6f6bf53c7cb72b6fbab249b163da85e48802141c89c",
            "alreadyRetainedCandidateCopyAuthentication": "GitHub-reported outer digest from recorded retention metadata; that outer ZIP is not redownloaded here",
            "adapterArtifactId": ev.ARTIFACTS["bridge"]["id"],
            "assemblyRequirement": "Explicit compatibility consumers must authenticate the original candidate bundle, checked adapter and this new receipt, then stage all five exact module families/sidecars; the old provider schema is not compatible"},
        "importedModuleCount": len(imported), "importObjectManifestSha256": ev.digest(output / "import-object-manifest.json"),
        "auditFilesSha256": {str(p.relative_to(audit)): ev.digest(p) for p in sorted(audit.rglob("*")) if p.is_file()},
        "oldRootDefinitionalMismatchesReplayed": False,
        "newMathematicalPremiseIntroduced": False,
        "downstreamConsumerOrAnalyticAcceptanceClaimed": False,
        "localLeanExecuted": False,
    }


def run(repo, work, bundle, staged, output, expected):
    output.mkdir(parents=True, exist_ok=False)
    status = {"schema": SCHEMA, "accepted": False, "providerIssued": False,
              "currentCommit": os.environ.get("GITHUB_SHA"), "currentRun": os.environ.get("GITHUB_RUN_ID"),
              "executions": {}, "sourceManifestSha256": expected}
    ev.write(output / "provider-status.json", status)
    controls = None
    try:
        sources = require_source_binding(repo, expected)
        controls = ev.load_controls(repo)
        bridge, previous, auth, runner, native = controls
        ev.require(repo == HERE.parents[1] and runner.capture(["git", "rev-parse", "HEAD"], repo) == os.environ.get("GITHUB_SHA"),
                   "The provider driver is not running from the exact current workflow checkout.")
        original = ev.carried_original(repo, work, auth)
        carried = ev.validate_carried_evidence(repo, auth)
        validate_archive_copy(bundle)
        compatibility = ev.validate_bridge(bundle, bridge, previous, auth)
        toolchain = Path(runner.capture(["lake", "env", "lean", "--print-prefix"], repo)).resolve()
        lean = toolchain / "bin/lean"
        ev.require(runner.capture([lean, "--version"], repo) == auth.VERSION
                   and runner.capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo) == auth.MATHLIB_COMMIT,
                   "The actual provider compiler or Mathlib revision changed.")
        staged.mkdir(parents=True, exist_ok=False)
        ev.copy_family(work / "objects", staged, ev.CHALLENGE)
        ev.copy_family(work / "quarantine", staged, ev.CANDIDATE)
        ev.copy_family(bundle / "objects", staged, ev.ADAPTER)
        carried_objects = ev.family_manifest(staged, ev.FAMILIES[:3])
        packages = sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean"))
        env = dict(os.environ, LEAN_SYSROOT=str(toolchain), LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(map(str, [staged, *packages])))
        env.pop("LEAN_SRC_PATH", None)
        flags = [lean, "-j1", "-M12000", "--tstack=65536", "-DwarningAsError=true"]
        ev.write(output / "source-manifest.json", sources)
        ev.write(output / "carried-original-gates.json", original)
        ev.write(output / "carried-continuation-evidence.json", carried)
        ev.write(output / "checked-compatibility-receipt.json", compatibility)
        retained_inputs = output / "authenticated-small-input"
        retained_inputs.mkdir()
        shutil.copyfile(bundle.parent / "archive.zip", retained_inputs / "compatibility-artifact.zip")
        shutil.copyfile(bundle.parent / "provenance.json", retained_inputs / "compatibility-artifact-provenance.json")
        for label, module in (("quantitative", ev.QUANTITATIVE), ("main", ev.MAIN)):
            relative = Path(*module.split("."))
            source = (HERE / "entries" / relative).with_suffix(".lean")
            target = (staged / relative).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            execution = runner.command([*flags, f"--root={HERE / 'entries'}", "-o", target, source],
                                       repo, env, output, "build-" + label, 5 * 60)
            status["executions"]["build-" + label] = execution
            ev.write(output / "provider-status.json", status)
            ev.check_execution(execution, output, "build-" + label)
            ev.require(target.is_file(), "Successful entry compilation did not create its exact object.")
            before = ev.object_family(staged, module)
            replay_env = dict(env, ERH_BATCH_MODULE=module, ERH_BATCH_OLEAN=str(target))
            execution = runner.command([*flags, repo / "verification/axiom-main-native/ReplayOne.lean"],
                                       repo, replay_env, output, "replay-" + label, 10 * 60)
            status["executions"]["replay-" + label] = execution
            ev.write(output / "provider-status.json", status)
            ev.check_execution(execution, output, "replay-" + label)
            ev.require((output / ("replay-" + label + ".log")).read_text().splitlines().count("KERNEL_REPLAY " + module) == 1
                       and ev.object_family(staged, module) == before, "Exact entry replay or object stability gate failed.")
        objects_before_audit = ev.family_manifest(staged)
        ev.require({name: objects_before_audit[name] for name in ev.FAMILIES[:3]} == carried_objects,
                   "The new entry compiler altered a carried input object.")
        execution = runner.command([*flags, repo / "verification/axiom-main-native/AuditAxiomMain.lean"],
                                   repo, env, output, "native-audit", 5 * 60)
        status["executions"]["native-audit"] = execution
        ev.write(output / "provider-status.json", status)
        ev.check_execution(execution, output, "native-audit")
        audit = output / "audit"
        audit.mkdir()
        execution = runner.command([*flags, "--run", HERE / "AuditProvider.lean", "inspect", staged, audit],
                                   repo, env, output, "provider-audit", 10 * 60)
        status["executions"]["provider-audit"] = execution
        ev.write(output / "provider-status.json", status)
        ev.check_execution(execution, output, "provider-audit")
        validate_provider_audit(ev.read(audit / "audit-complete.json"), ev.read(audit / "theorems.json"),
                                ev.read(audit / "original-roots.json"), ev.read(audit / "imports.json"),
                                ev.read(bundle / "audit/theorems.json"))
        imported = import_manifest(ev.read(audit / "imports.json"), staged, [toolchain / "lib/lean", *packages])
        ev.write(output / "import-object-manifest.json", imported)
        ev.require(ev.family_manifest(staged) == objects_before_audit, "The exact audited/replayed provider objects changed.")
        new_objects = output / "new-objects"
        new_objects.mkdir()
        for module in (ev.QUANTITATIVE, ev.MAIN):
            ev.copy_family(staged, new_objects, module)
        receipt = issue_evidence(repo, work, bundle, staged, output, expected, status["executions"], controls)
        # Recompute the deterministic receipt from every authenticated gate.
        ev.require(receipt == issue_evidence(repo, work, bundle, staged, output, expected,
                   status["executions"], controls), "Deterministic compatibility-provider receipt verification failed.")
        ev.write(output / RECEIPT, receipt)
        status.update(accepted=True, providerIssued=True, receipt=RECEIPT,
                      receiptSha256=ev.digest(output / RECEIPT), allFiveObjectFamiliesChecked=True,
                      bothFreshEntryReplaysPassed=True, finalNativeAuditPassed=True)
        print("AXIOM_COMPATIBLE_PROVIDER_ISSUED schema=" + SCHEMA)
    except BaseException as error:
        status["error"] = str(error)
        (output / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        # A failed final recomputation must not leave an accepted provider receipt.
        receipt_path = output / RECEIPT
        if receipt_path.exists():
            receipt_path.rename(output / "rejected-provider-receipt.json")
        raise
    finally:
        if not status["providerIssued"] and staged.is_dir():
            # Retain any new partial or completed entry bytes for diagnosis,
            # explicitly outside the accepted provider object directory.
            try:
                retained = {}
                for module in (ev.QUANTITATIVE, ev.MAIN):
                    base = (staged / Path(*module.split("."))).with_suffix(".olean")
                    for part in base.parent.glob(base.name + "*"):
                        if part.is_file() and not part.is_symlink():
                            relative = part.relative_to(staged)
                            target = output / "quarantined-new-objects" / relative
                            target.parent.mkdir(parents=True, exist_ok=True)
                            shutil.copyfile(part, target)
                            retained[str(relative)] = ev.digest(target)
                if retained:
                    status["quarantinedNewObjectSha256"] = retained
                    status["quarantinedNewObjectsAccepted"] = False
            except BaseException as retention_error:
                status["newObjectRetentionError"] = str(retention_error)
        ev.write(output / "provider-status.json", status)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("sources", "prepare", "run"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--inputs", type=Path)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--staged", type=Path)
    parser.add_argument("--expected-source-sha256")
    args = parser.parse_args()
    repo = args.repo.resolve()
    if args.phase == "sources":
        sources = ev.source_manifest(repo)
        _, _, auth, _, _ = ev.load_controls(repo)
        ev.validate_carried_evidence(repo, auth)
        if args.out:
            args.out.mkdir(parents=True, exist_ok=False)
            ev.write(args.out / "source-manifest.json", sources)
        print("AXIOM_COMPATIBLE_PROVIDER_SOURCES_BOUND " + sha256(source_bytes(sources)).hexdigest())
    elif args.phase == "prepare":
        ev.require(args.inputs and args.expected_source_sha256, "Missing preparation arguments.")
        prepare(repo, args.inputs.resolve(), args.expected_source_sha256)
    else:
        ev.require(all((args.inputs, args.work, args.staged, args.out, args.expected_source_sha256)), "Missing provider run arguments.")
        run(repo, args.work.resolve(), args.inputs.resolve() / "bridge/bundle", args.staged.resolve(), args.out.resolve(), args.expected_source_sha256)


if __name__ == "__main__":
    main()
