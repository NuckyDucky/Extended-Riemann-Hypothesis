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
MODULE = "AxiomDifferentiabilityCompatibility"
FRONTIER_COMMIT = "9e208fdc451169e650f9a4b6dc7cfdb6b4c2757c"
FRONTIER_RUN = 47690519228
FRONTIER_JOB = 146211856623
FRONTIER_ARTIFACT = 16005431281
FRONTIER_ARTIFACT_SHA256 = "296b9d87e6eebd683cf623ae8b1d71a21cb1ba4882d834056f3efaf4db2801b0"
PROTECTED = {
    "verification/axiom-frontier-probe/frontier.py":
        "f5f1a6264272f225d1b9b7946c6d6521dac8f59e324b71424102f5c27ce94f70",
    "verification/axiom-frontier-probe/FrontierProbe.lean":
        "7f727da6f48d8585f62929ec51cd0f4157cf15f0399c36f7784efc7866cb5994",
}
PREREQUISITES = {
    "HasFDerivAtFilter": ("inductive", "469d4e82b3df8134e41ac5df84f6d0f05ac51c45f3a837eb30f530c95293eb1a", None),
    "AxiomMainArchived.HasFDerivAtFilter": ("inductive", "469d4e82b3df8134e41ac5df84f6d0f05ac51c45f3a837eb30f530c95293eb1a", None),
    "hasFDerivAtFilter_iff_isLittleO": ("theorem", "c7d63d138606680d61508b52622a8b75f2ee461d9974d1d5babd9d4160f76f22", "e751f664c259994a1fc215b353e4903a00fb3590715095993a7fd30b66ee7741"),
    "AxiomMainArchived.hasFDerivAtFilter_iff_isLittleO": ("theorem", "1d1a72a47813b79aca8e6c15b4a75ac184df69dac828204a31f5600bf82f623a", "216dc1de903e91db40a3e1ebfd5bc78d71c4a77c97075d7a1c8047bea1ae417f"),
}
TARGETS = [MODULE + "." + name for name in (
    "hasFDerivAtFilter_iff", "hasFDerivWithinAt_iff", "differentiableWithinAt_iff",
    "differentiableOn_iff", "nativeMain", "nativeQuantitative")]
ORIGINALS = {
    TARGETS[-2]: "AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero",
    TARGETS[-1]: "AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero",
}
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
        require(path.is_file() and digest(path) == expected, "Protected frontier source changed: " + relative)
    spec = importlib.util.spec_from_file_location("axiom_frontier_original",
        repo / "verification/axiom-frontier-probe/frontier.py")
    frontier = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = frontier
    spec.loader.exec_module(frontier)
    return frontier.load_original(repo)


def validate_prerequisites(records):
    require(len(records) == len(PREREQUISITES) and {r.get("name") for r in records} == set(PREREQUISITES),
            "An actually inspected frontier prerequisite was dropped or substituted.")
    for record in records:
        kind, type_hash, value_hash = PREREQUISITES[record["name"]]
        require(record.get("kind") == kind and string_hash(record.get("typeExpr")) == type_hash
                and string_hash(record.get("valueExpr")) == value_hash,
                "An actual prerequisite kind, type, or proof differs from the successful frontier inspection.")


def validate_roots(record, previous):
    # The sole new import is the compatibility module; all previous root fields
    # and expression pins remain exactly those of the completed mismatch.
    require(record.get("accepted") is False and record.get("providerIssued") is False
            and record.get("transportedName") == previous.ROOT
            and record.get("quantitativeName") == previous.QUANTITATIVE
            and record.get("expectedStatementName") == previous.STATEMENT
            and record.get("rootTypesIdentical") is True
            and record.get("privateImportsRequested") is True
            and record.get("importedModuleCount") == 5212,
            "Unexpected compatibility roots, scope, or import closure.")
    for key, expected in previous.ROOT_EXPR_HASHES.items():
        require(string_hash(record.get(key)) == expected,
                "An original root expression differs from the authenticated completed mismatch.")


def validate_audit(report, theorems):
    require(report.get("accepted") is False and report.get("providerIssued") is False
            and report.get("compatibilityAuditCompleted") is True
            and report.get("independentReplayPerformed") is False
            and report.get("originalProviderGatesRun") is False
            and report.get("originalCandidateUnchanged") is True
            and report.get("adapterModule") == MODULE
            and report.get("expectedStatementName") == "AxiomDedekindStableChallenge.statement"
            and report.get("targets") == TARGETS, "The compatibility audit scope or exact native target changed.")
    require([x.get("name") for x in theorems] == TARGETS, "The exact six checked theorems are required.")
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
    require({"AxiomMainArchived.hasFDerivAtFilter_iff_isLittleO", "hasFDerivAtFilter_iff_isLittleO"}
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
    paths = [objects, work / "quarantine", work / "objects"]
    paths.extend(sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, paths)))
    env.pop("LEAN_SRC_PATH", None)
    candidate = work / "quarantine" / (auth.CANDIDATE + ".olean")
    challenge = work / "objects" / (auth.CHALLENGE + ".olean")
    adapter = objects / (MODULE + ".olean")
    flags = [lean, "-j1", "-M14000", "--tstack=65536", "-DwarningAsError=true"]
    receipt = {
        "schemaVersion": 1, "accepted": False, "providerIssued": False,
        "compatibilityVerified": False, "originalProviderGatesRun": False,
        "exactNativeWrapperTypeMatched": False, "checkedCompatibilityProofPassed": False,
        "adapterIndependentReplayPassed": False,
        "originalRelocatedRootDefinitionallyEqual": False,
        "originalRelocatedRootEqualityEvidence": "Completed prior native-interface comparisons, not rerun here",
        "scope": "Complex differentiability equivalence and two exact native wrappers; no original native provider issuance",
        "currentRun": os.environ.get("GITHUB_RUN_ID"), "currentCommit": os.environ.get("GITHUB_SHA"),
        "frontierRun": FRONTIER_RUN, "frontierJob": FRONTIER_JOB, "frontierSourceCommit": FRONTIER_COMMIT,
        "frontierArtifact": FRONTIER_ARTIFACT, "frontierArtifactSha256": FRONTIER_ARTIFACT_SHA256,
        "candidateSourceRun": auth.RUN_ID, "candidateSourceCommit": auth.COMMIT,
        "candidateArtifactId": auth.ARTIFACT_ID, "candidateArtifactSha256": auth.ARTIFACT_SHA256,
        "candidateSha256": auth.CANDIDATE_SHA256, "candidateManifestSha256": auth.MANIFEST_SHA256,
        "priorIndependentCandidateReplay": {"runId": 47644316753, "jobId": 146065724119,
            "freshReplayOfCandidateClaimedHere": False},
        "lean": auth.VERSION, "mathlib": auth.MATHLIB_COMMIT,
        "proofSourceSha256": expected_proof_sha256, "auditSourceSha256": expected_audit_sha256,
        "originalRootExpressionSha256": previous.ROOT_EXPR_HASHES,
        "inspectedPrerequisitePins": PREREQUISITES,
        "protectedFrontierSourcesSha256": PROTECTED,
        "originalCandidateChanged": False, "originalRootDefinitionalMismatchesRechecked": False,
        "independentAdapterReplayPassed": False, "exactNativeWrappersAndAxiomsPassed": False,
        "remainingProviderGates": [
            "Design and verify an explicit compatibility-aware provider protocol; the original direct-definitional-equality issuer is unchanged and remains failed",
            "Retain original source-identity, exact native target, transitive axiom, saved-object hash and independent object/entry replay obligations under that protocol",
            "Freshly compile/replay the unchanged quantitative entry and upstream Main and issue a source-bound compatibility-provider receipt only after every obligation is accounted for"],
        "executions": {},
    }
    write(output / "compatibility-result.json", receipt)
    try:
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
        receipt["originalRootProofExprSha256"] = {key: string_hash(original_roots.get(key))
            for key in ("originalMainProofExpr", "originalQuantitativeProofExpr")}
        require(all(receipt["originalRootProofExprSha256"].values()), "Exact original proof evidence is missing.")
        validate_prerequisites(read(audit / "inspected-prerequisites.json"))
        validate_audit(read(audit / "audit-complete.json"), read(audit / "theorems.json"))
        require((output / "audit-compatibility.log").read_text().splitlines().count(
            "AXIOM_COMPATIBILITY_AUDIT_COMPLETE targets=6 providerIssued=false") == 1,
            "Exact compatibility audit marker absent or ambiguous.")
        receipt["exactNativeWrappersAndAxiomsPassed"] = True
        receipt.update(exactNativeWrapperTypeMatched=True, checkedCompatibilityProofPassed=True)
        write(output / "compatibility-result.json", receipt)
        replay_env = dict(env, ERH_BATCH_MODULE=MODULE, ERH_BATCH_OLEAN=str(adapter))
        execution = runner.command([*flags, repo / "verification/axiom-main-native/ReplayOne.lean"],
                                   repo, replay_env, output, "replay-compatibility", 45 * 60)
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
    print("AXIOM_COMPATIBILITY_VERIFIED providerIssued=false")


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
        print("AXIOM_COMPATIBILITY_PROTECTED_SOURCES_UNCHANGED")
    else:
        require(all((args.repo, args.work, args.out, args.expected_proof_sha256, args.expected_audit_sha256)),
                "Missing compatibility run arguments.")
        run(args.repo.resolve(), args.work.resolve(), args.out.resolve(),
            args.expected_proof_sha256, args.expected_audit_sha256)
