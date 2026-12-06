"""Check exact complex compatibility wrappers, without issuing the original provider."""

from __future__ import annotations

import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import sys
import traceback

HERE = Path(__file__).resolve().parent
MODULE = "HuDifferentiabilityCompatibility"
FRONTIER_COMMIT = "fe938d658a87f51d399ac89f9ffbc1fb47930818"
FRONTIER_RUN = 47691136584
FRONTIER_JOB = 146213769379
FRONTIER_ARTIFACT = 16005750388
FRONTIER_ARTIFACT_SHA256 = "98921e9e3dd903fc0b4631ccdc7b55de25096282875ab1acfb8b95b3a0fe02d1"
FRONTIER_PLAN_SHA256 = "a734d4cad1f17385b8e62008c0c5f39471bdc906c4b762c89ade95f769eb5375"
PROTECTED = {
    "verification/hu-declaration-probe/probe.py":
        "19134212a313f4e1829c1ebb166b0686ae10a04ed9699d91c385e093652a897d",
    "verification/hu-declaration-probe/candidate_inputs.py":
        "77e14d64ff822ba9fb67d8f337510bc676f4ba97ca31cdb4bfe0e70adfb163fd",
    "verification/hu-declaration-probe/DeclarationProbe.lean":
        "1d2ddfe563654fa659188530f2bdde348c18b063c9a7f5483f2e2f2691f9064e",
}
INDUCTIVE_TYPE_SHA256 = "469d4e82b3df8134e41ac5df84f6d0f05ac51c45f3a837eb30f530c95293eb1a"
IFF_ARCHIVED = "HuArchived.hasFDerivAtFilter_iff_isLittleO"
IFF_NATIVE = "hasFDerivAtFilter_iff_isLittleO"
TARGETS = [MODULE + "." + name for name in (
    "hasFDerivAtFilter_iff", "hasFDerivWithinAt_iff", "differentiableWithinAt_iff",
    "differentiableOn_iff", "nativeHecke")]
ORIGINALS = {TARGETS[-1]: "HuArchived.HeckeSevenEighths.heckeL_zeroFree"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXACT_MATCH = {"status": "match", "comparisonCompleted": True, "matches": True}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def string_hash(value):
    return sha256(value.encode()).hexdigest() if isinstance(value, str) else None


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def read(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def write(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def load_original(repo):
    for relative, expected in PROTECTED.items():
        path = repo / relative
        require(path.is_file() and digest(path) == expected, "Protected declaration/authentication source changed: " + relative)
    # Register the protected authenticator under the exact name imported by the
    # previous probe, without relying on ambient Python search paths.
    for name, filename in (("candidate_inputs", "candidate_inputs.py"),
                           ("hu_declaration_probe_original", "probe.py")):
        spec = importlib.util.spec_from_file_location(name, repo / "verification/hu-declaration-probe" / filename)
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
    previous = sys.modules["hu_declaration_probe_original"]
    auth = previous.load_original(repo)
    return previous, auth, previous


def validate_preflight(inputs, rhs_inputs, result):
    require(inputs.get("accepted") is False and inputs.get("providerIssued") is False
            and inputs.get("archivedName") == IFF_ARCHIVED and inputs.get("nativeName") == IFF_NATIVE
            and isinstance(inputs.get("archivedTypeExpr"), str) and bool(inputs["archivedTypeExpr"])
            and isinstance(inputs.get("nativeTypeExpr"), str) and bool(inputs["nativeTypeExpr"])
            and isinstance(inputs.get("archivedLevelParameters"), list)
            and isinstance(inputs.get("nativeLevelParameters"), list)
            and len(inputs["archivedLevelParameters"]) == len(inputs["nativeLevelParameters"])
            and inputs.get("extraction") == "all original forall domains and binder order retained; final Iff RHS only",
            "Actual iff theorem input types or full-hypothesis scope are missing.")
    require(all(rhs_inputs.get(key) == value for key, value in inputs.items())
            and rhs_inputs.get("universeAlignment") == "positional native level parameters"
            and isinstance(rhs_inputs.get("archivedRhsPropExpr"), str) and bool(rhs_inputs["archivedRhsPropExpr"])
            and isinstance(rhs_inputs.get("nativeRhsPropExpr"), str) and bool(rhs_inputs["nativeRhsPropExpr"]),
            "Extracted RHS propositions are not bound to their actual full theorem types.")
    require(result.get("accepted") is False and result.get("providerIssued") is False
            and result.get("bothClosedPropsKernelChecked") is True
            and result.get("exactLevelParameterScopesKernelChecked") is True
            and result.get("ephemeralDefinitionsExported") is False
            and result.get("newCompatibilityProofChecked") is False
            and result.get("comparison") == EXACT_MATCH,
            "The actual closed RHS propositions did not kernel-check and complete an exact match.")


def validate_prerequisites(records, preflight_inputs):
    expected = {"HasFDerivAtFilter", "HuArchived.HasFDerivAtFilter", IFF_ARCHIVED, IFF_NATIVE}
    require(len(records) == 4 and {r.get("name") for r in records} == expected,
            "An actual inspected prerequisite was dropped or substituted.")
    for record in records:
        name = record["name"]
        if name in {"HasFDerivAtFilter", "HuArchived.HasFDerivAtFilter"}:
            require(record.get("kind") == "inductive" and record.get("valueExpr") is None
                    and string_hash(record.get("typeExpr")) == INDUCTIVE_TYPE_SHA256,
                    "An actual inductive type differs from the completed Hu declaration diagnostic.")
        else:
            key = "archivedTypeExpr" if name == IFF_ARCHIVED else "nativeTypeExpr"
            require(record.get("kind") == "theorem" and record.get("typeExpr") == preflight_inputs[key]
                    and isinstance(record.get("valueExpr"), str) and bool(record["valueExpr"]),
                    "An actual iff theorem differs from the preflight input.")


def validate_roots(record, previous):
    previous.validate_roots(record)


def validate_audit(report, theorems):
    require(report.get("accepted") is False and report.get("providerIssued") is False
            and report.get("compatibilityAuditCompleted") is True
            and report.get("independentReplayPerformed") is False
            and report.get("originalProviderGatesRun") is False
            and report.get("originalCandidateUnchanged") is True
            and report.get("adapterModule") == MODULE
            and report.get("expectedStatementName") == "HeckeSevenEighths.heckeL_zeroFreeStatement"
            and report.get("targets") == TARGETS, "The compatibility audit scope or exact native target changed.")
    require([x.get("name") for x in theorems] == TARGETS, "The exact five checked theorems are required.")
    for theorem in theorems:
        name = theorem["name"]
        require(theorem.get("owner") == MODULE and theorem.get("standardAxiomsOnly") is True
                and set(theorem.get("axioms", [])) <= STANDARD
                and isinstance(theorem.get("typeExpr"), str) and bool(theorem["typeExpr"])
                and isinstance(theorem.get("proofExpr"), str) and bool(theorem["proofExpr"])
                and isinstance(theorem.get("proofConstants"), list),
                "A theorem lacks its exact type/proof or has an unexpected axiom.")
        if name in ORIGINALS:
            require(theorem.get("nativeWrapper") is True
                    and theorem.get("exactNativeComparison") == EXACT_MATCH
                    and len(theorem["axioms"]) == 3 and set(theorem["axioms"]) == STANDARD
                    and ORIGINALS[name] in theorem["proofConstants"],
                    "A native wrapper weakened the exact target, lost its own source proof, or failed a gate.")
        else:
            require(theorem.get("nativeWrapper") is False and theorem.get("exactNativeComparison") is None,
                    "A helper was mislabeled as a complete native wrapper.")
    require({"HuArchived.hasFDerivAtFilter_iff_isLittleO", "hasFDerivAtFilter_iff_isLittleO"}
            <= set(theorems[0]["proofConstants"]), "Both actually inspected equivalences are required.")


def validate_replay(execution, log):
    marker = "KERNEL_REPLAY " + MODULE
    require(execution.get("exitCode") == 0 and execution.get("timedOut") is False
            and log.splitlines().count(marker) == 1,
            "Fresh exact compatibility-module replay did not complete.")


def run(repo, work, output, expected_proof_sha256, expected_audit_sha256):
    output.mkdir(parents=True, exist_ok=False)
    previous, auth, runner = load_original(repo)
    require(repo == HERE.parents[1] and runner.capture(["git", "rev-parse", "HEAD"], repo)
            == os.environ.get("GITHUB_SHA"), "Compatibility source is not the current workflow checkout.")
    source = HERE / (MODULE + ".lean")
    auditor = HERE / "AuditCompatibility.lean"
    require(digest(source) == expected_proof_sha256 and digest(auditor) == expected_audit_sha256,
            "Compatibility sources differ from the exact smoke-bound bytes.")
    auth.verify_bundle(repo, work)
    prefix = Path(runner.capture(["lake", "env", "lean", "--print-prefix"], repo))
    lean = prefix / "bin/lean"
    require(runner.capture([lean, "--version"], repo) == auth.VERSION, "Unexpected compatibility compiler.")
    require(runner.capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
            == auth.MATHLIB_COMMIT, "Unexpected compatibility Mathlib revision.")
    objects = output / "objects"
    objects.mkdir()
    import shutil
    native_imports = output / "native-imports"
    native_imports.mkdir()
    for file in (work / "objects").glob(auth.CHALLENGE + ".olean*"):
        shutil.copyfile(file, native_imports / file.name)
    paths = [objects, work / "quarantine", native_imports]
    paths.extend(sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, paths)))
    env.pop("LEAN_SRC_PATH", None)
    candidate = work / "quarantine" / (auth.CANDIDATE + ".olean")
    challenge = native_imports / (auth.CHALLENGE + ".olean")
    adapter = objects / (MODULE + ".olean")
    flags = [lean, "-j1", "-M12000", "--tstack=65536", "-DwarningAsError=true"]
    receipt = {
        "schemaVersion": 1, "accepted": False, "providerIssued": False,
        "compatibilityVerified": False, "originalProviderGatesRun": False,
        "exactNativeWrapperTypeMatched": False, "checkedCompatibilityProofPassed": False,
        "adapterIndependentReplayPassed": False,
        "originalRelocatedRootDefinitionallyEqual": False,
        "originalRelocatedRootEqualityEvidence": "Completed prior native-interface comparisons, not rerun here",
        "scope": "Complex differentiability equivalence and the exact Hu native wrapper; no original native provider issuance",
        "currentRun": os.environ.get("GITHUB_RUN_ID"), "currentCommit": os.environ.get("GITHUB_SHA"),
        "frontierRun": FRONTIER_RUN, "frontierJob": FRONTIER_JOB, "frontierSourceCommit": FRONTIER_COMMIT,
        "frontierArtifact": FRONTIER_ARTIFACT, "frontierArtifactSha256": FRONTIER_ARTIFACT_SHA256,
        "frontierPlanSha256": FRONTIER_PLAN_SHA256, "actualIffRhsPreflightPassed": False,
        "alreadyRetainedCandidate": {'artifactId': 16004797063, 'runId': 47691136584, 'sourceCommit': 'fe938d658a87f51d399ac89f9ffbc1fb47930818', 'outerZipBytes': 760266668, 'githubOuterZipSha256': '6154d2ace42eaa95d71be9329dbe05cde20991c3fb1b8b6b5c850518a6cb9a16', 'expiresAtUTC': '2027-01-05T19:24:32Z', 'containedOriginalArchiveSha256': '47938d7d180b10380bf3f583d9e20c7aba7db33b4ce52da834849ef4535761e2', 'copiedAgainByCompatibilityWorkflow': False, 'reason': 'The exact candidate was already authenticated and reuploaded by the completed declaration workflow; retain new adapter objects and evidence without another 760 MB duplicate.'},
        "candidateSourceRun": auth.RUN_ID, "candidateSourceCommit": auth.COMMIT,
        "candidateArtifactId": auth.ARTIFACT_ID, "candidateArtifactSha256": auth.ARTIFACT_SHA256,
        "candidateSha256": auth.CANDIDATE_SHA256, "candidateManifestSha256": auth.MANIFEST_SHA256,
        "priorIndependentCandidateReplay": {"runId": 47652015879, "jobId": 146090129672,
            "freshReplayOfCandidateClaimedHere": False},
        "lean": auth.VERSION, "mathlib": auth.MATHLIB_COMMIT,
        "proofSourceSha256": expected_proof_sha256, "auditSourceSha256": expected_audit_sha256,
        "originalRootExpressionSha256": previous.ROOT_EXPR_HASHES,
        "previouslyInspectedInductiveTypeSha256": INDUCTIVE_TYPE_SHA256,
        "protectedFrontierSourcesSha256": PROTECTED,
        "originalCandidateChanged": False, "originalRootDefinitionalMismatchesRechecked": False,
        "independentAdapterReplayPassed": False, "exactNativeWrappersAndAxiomsPassed": False,
        "remainingProviderGates": ["Explicit compatibility-provider integration retaining every original identity/helper/auxiliary/anchor/native-target/axiom/replay obligation",
            "Native provider and entry object independent replay",
            "The original issuer remains unchanged and unissued; its archived-root definitional mismatch remains recorded"],
        "executions": {},
    }
    write(output / "compatibility-result.json", receipt)
    try:
        preflight = output / "preflight"
        preflight.mkdir()
        execution = runner.command([*flags, "--run", auditor, "preflight", candidate, challenge, preflight],
                                   repo, env, output, "preflight-iff", 180)
        receipt["executions"]["preflight"] = execution
        if (preflight / "iff-rhs-comparison.json").is_file():
            receipt["actualIffRhsComparison"] = read(preflight / "iff-rhs-comparison.json")
        write(output / "compatibility-result.json", receipt)
        require(execution["exitCode"] == 0 and not execution["timedOut"],
                "Actual iff preflight did not complete; retain exact declarations and mismatch/error status.")
        preflight_roots = read(preflight / "original-root-types.json")
        previous.validate_roots(preflight_roots)
        receipt["originalRootProofExprSha256"] = string_hash(preflight_roots.get("originalRootProofExpr"))
        require(receipt["originalRootProofExprSha256"] is not None, "Actual original Hu root proof expression is missing.")
        preflight_inputs = read(preflight / "iff-inputs.json")
        validate_preflight(preflight_inputs, read(preflight / "iff-rhs-inputs.json"),
                           read(preflight / "iff-rhs-comparison.json"))
        require((output / "preflight-iff.log").read_text().splitlines().count(
            "HU_COMPATIBILITY_PREFLIGHT common-rhs-checked; providerIssued=false") == 1,
            "Actual iff preflight marker is absent or ambiguous.")
        receipt["actualIffRhsPreflightPassed"] = True
        receipt["preflightFilesSha256"] = {p.name: digest(p) for p in preflight.iterdir() if p.is_file()}
        write(output / "compatibility-result.json", receipt)
        execution = runner.command([*flags, f"--root={HERE}", "-o", adapter, source],
                                   repo, env, output, "compile-compatibility", 10 * 60)
        receipt["executions"]["compile"] = execution
        write(output / "compatibility-result.json", receipt)
        require(execution["exitCode"] == 0 and not execution["timedOut"] and adapter.is_file(),
                "Compatibility source did not compile; preserve the exact compiler error.")
        receipt["adapterObjectsSha256"] = {p.name: digest(p) for p in objects.iterdir() if p.is_file()}
        audit = output / "audit"
        audit.mkdir()
        execution = runner.command([*flags, "--run", auditor, "inspect", candidate, challenge, adapter, audit],
                                   repo, env, output, "audit-compatibility", 5 * 60)
        receipt["executions"]["audit"] = execution
        write(output / "compatibility-result.json", receipt)
        require(execution["exitCode"] == 0 and not execution["timedOut"],
                "Compatibility type/axiom audit did not complete.")
        original_roots = read(audit / "original-root-types.json")
        validate_roots(original_roots, previous)
        require(string_hash(original_roots.get("originalRootProofExpr")) == receipt["originalRootProofExprSha256"],
                "The original Hu root proof differs between preflight and adapter audit.")
        validate_prerequisites(read(audit / "inspected-prerequisites.json"), preflight_inputs)
        validate_audit(read(audit / "audit-complete.json"), read(audit / "theorems.json"))
        require((output / "audit-compatibility.log").read_text().splitlines().count(
            "HU_COMPATIBILITY_AUDIT_COMPLETE targets=5 providerIssued=false") == 1,
            "Exact compatibility audit marker absent or ambiguous.")
        receipt["exactNativeWrappersAndAxiomsPassed"] = True
        receipt.update(exactNativeWrapperTypeMatched=True, checkedCompatibilityProofPassed=True)
        write(output / "compatibility-result.json", receipt)
        replay_env = dict(env, ERH_BATCH_MODULE=MODULE, ERH_BATCH_OLEAN=str(adapter))
        execution = runner.command([*flags, repo / "verification/hu-native/ReplayOne.lean"],
                                   repo, replay_env, output, "replay-compatibility", 15 * 60)
        receipt["executions"]["replay"] = execution
        write(output / "compatibility-result.json", receipt)
        validate_replay(execution, (output / "replay-compatibility.log").read_text())
        require(receipt["adapterObjectsSha256"] == {p.name: digest(p) for p in objects.iterdir() if p.is_file()},
                "The audited and independently replayed adapter objects differ.")
        auth.verify_bundle(repo, work)
        receipt.update(independentAdapterReplayPassed=True, adapterIndependentReplayPassed=True,
                       compatibilityVerified=True)
        receipt["auditFilesSha256"] = {p.name: digest(p) for p in audit.iterdir() if p.is_file()}
    except BaseException as error:
        receipt["error"] = str(error)
        (output / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
    finally:
        write(output / "compatibility-result.json", receipt)
    print("HU_COMPATIBILITY_VERIFIED providerIssued=false")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-sources", type=Path)
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--expected-proof-sha256")
    parser.add_argument("--expected-audit-sha256")
    args = parser.parse_args()
    if args.verify_sources:
        load_original(args.verify_sources.resolve())
        print("HU_COMPATIBILITY_PROTECTED_SOURCES_UNCHANGED")
    else:
        require(all((args.repo, args.work, args.out, args.expected_proof_sha256, args.expected_audit_sha256)),
                "Missing compatibility run arguments.")
        run(args.repo.resolve(), args.work.resolve(), args.out.resolve(),
            args.expected_proof_sha256, args.expected_audit_sha256)
