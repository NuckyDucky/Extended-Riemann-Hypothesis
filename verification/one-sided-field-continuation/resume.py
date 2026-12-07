"""Rebuild all 945 project dependencies and check PR 179's exact original source.

No prior project object, provider receipt or dependency checkpoint is consumed.
Completed compilation outputs are retained for diagnosis, never restored here.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
import tomllib
import traceback

SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
ATTEMPT_COMMIT = "ad3a3d72eae88eed7826c0e63edd4f48dbed147c"
HELPER_COMMIT = "861e578f6a6584245425b1e1c5578b3846d94d8d"
PREVIOUS_ACCEPTED_HELPER_COMMIT = "faa1acd572d93b10c0a7b9883e394eb7ba0a2473"
ATTEMPT_PATH = "verification/one-sided-field/OneSidedFieldClosure.lean"
ATTEMPT_SHA256 = "4c172673640b3f639cb584ee5a9f39d4d2c2acd0eb641051846d1f81bf2d50bc"
ORIGINAL_PLAN_SOURCE_SHA256 = "217d10306522f21a7f1aa5c7a9b381d6e4e5dda92bf8a4a930275fa1b30e8008"
SOURCE_CONFIGURATION = {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lakefile.toml": "d42a54f2b6c4682f1c81ef4f5056447c3fb1553cd70902c022ed4ad58fa98e7f",
    "lake-manifest.json": "3cb1f8cd0b6af6bf1a5f7c9d11f5dd726eaf6cf2c23c5218db431f9f29037ac5",
}
HELPERS = {
    "verification/spectral-memory-repair/checkpoint.py":
        "aff3ecb655f01d7206fa1a807118600334e7bb70b7f07b5eb7c57f30aa4ff7ab",
    "verification/spectral-memory-repair/checkpoint_inputs.py":
        "adc61fe597b78fd329b89082d164bfd57954dc5c8c0de67ba00723bf5935d831",
    "verification/spectral-provenance/build_and_audit.py":
        "a086bbde8fe51253fb42d104b4f478566f233264ee684a6d9360bca6f60cd852",
    "verification/dottie-certificate-reinforcement/run_audit.py":
        "ae39e7fa4efec6cf347c6d61662b73474cadb831389d13247caf28bad844fd2e",
}
ROOTS = ("GaussianPrimeOnlyWindow", "CompactDirichletFieldLink")
PREFIX = "AlpogeSuperZeta.OneSidedFieldClosure."
TARGETS = tuple(PREFIX + name for name in (
    "RationalStar.primeError_of_weakStar", "RationalStar.nonvanishing_of_weakStar",
    "RationalStar.rh_and_dirichlet_grh_of_weakStar", "RationalStar.published_weakStar",
    "RationalStar.rational_chain_checked", "gaussianEpsilonUpper_iff",
    "rational_dirichlet_control", "ordinary_rh_control", "quartic_rh_of_epsilon_upper",
    "quartic_rh_from_existing_results",
))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def verify_sources(changes, helpers):
    source = changes / ATTEMPT_PATH
    require(source.is_file() and not source.is_symlink() and digest(source) == ATTEMPT_SHA256,
            "The exact existing one-file attempt changed.")
    for relative, expected in HELPERS.items():
        path = helpers / relative
        require(path.is_file() and not path.is_symlink() and digest(path) == expected,
                "Pinned checkpoint/build helper changed: " + relative)


def verify_configuration(repo):
    """Reject config or package-pin drift before any dependency download."""
    for name, expected in SOURCE_CONFIGURATION.items():
        path = repo / name
        require(path.is_file() and not path.is_symlink() and digest(path) == expected,
                "The original dependency configuration changed: " + name)
    require((repo / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0",
            "The exact source checkout requires Lean 4.35.0.")
    config = tomllib.loads((repo / "lakefile.toml").read_text())
    require(config.get("name") == "erh" and isinstance(config.get("lean_lib"), list),
            "The original source-owner configuration is invalid.")
    manifest = json.loads((repo / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(pins.get("mathlib") == "56a005855ea17e0b0958f73ec801ae140b0a1679"
            and pins.get("GRH") == "72fead102f663d5c7a407964a13dc0cf9d977207",
            "The pinned original Mathlib/GRH inputs changed.")
    return dict(SOURCE_CONFIGURATION)


def verify_plan_sources(plan):
    sources = {name: digest(entry["source"]) for name, entry in plan.items()}
    payload = (json.dumps(sources, sort_keys=True, separators=(",", ":")) + "\n").encode()
    require(sha256(payload).hexdigest() == ORIGINAL_PLAN_SOURCE_SHA256,
            "The dependency plan differs from the authenticated original 945-module attempt.")


def validate_plan(plan):
    require(len(plan) == 945 and all(name in plan for name in ROOTS),
            "The existing 945-module dependency scope changed.")
    verify_plan_sources(plan)


def checked_axiom_reports(text, serial):
    reports = {}
    for name, names in serial.REPORT.findall(text):
        require(name not in reports, "Duplicate theorem axiom report: " + name)
        reports[name] = [x.strip() for x in names.split(",") if x.strip()]
    require(set(reports) == set(TARGETS), "The full exact source did not report every named theorem.")
    require(all(set(values) <= serial.ALLOWED_AXIOMS for values in reports.values()),
            "A theorem depends on an additional axiom.")
    return reports


def load_helpers(helpers):
    sys.path.insert(0, str(helpers / "verification/spectral-memory-repair"))
    import checkpoint
    import checkpoint_inputs
    path = helpers / "verification/spectral-provenance/build_and_audit.py"
    spec = importlib.util.spec_from_file_location("original_one_sided_dependency_builder", path)
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    return builder, checkpoint, checkpoint_inputs


def setup_fresh_environment(audit, args, serial):
    """Use only the verified foundation built from source in this campaign.

    This replaces the old builder's setup explicitly; its cache-fetching setup
    is never called. Source ownership and compiler options remain unchanged.
    """
    path = args.changes / "verification/full-rebuild/environment.py"
    spec = importlib.util.spec_from_file_location("erh_one_sided_fresh_environment", path)
    environment = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = environment
    spec.loader.exec_module(environment)
    foundation = environment.verify_fresh_environment(
        args.repo, args.fresh_environment, args.dependency_objects)
    require(foundation.get("accepted") is True,
            "The current-campaign source-built foundation was not accepted.")
    require(foundation.get("mathlibCommit") == serial.MATHLIB_COMMIT,
            "The fresh foundation uses a different Mathlib pin.")
    require(not any(audit.objects.iterdir()), "The project object directory must start empty.")
    for name in SOURCE_CONFIGURATION:
        source = audit.repo / name
        shutil.copyfile(source, audit.evidence / name)
        audit.context[name + "Sha256"] = digest(source)
    config = tomllib.loads((audit.repo / "lakefile.toml").read_text())
    # Exact owner/option rules of the byte-pinned SpectralBuild.setup, without
    # its old package-cache step or any prior project objects.
    for library in config["lean_lib"]:
        root = audit.repo / library.get("srcDir", ".")
        names = library.get("roots", [library["name"]]) + [
            name for name in library.get("globs", []) if not name.endswith((".+", ".*"))]
        for name in dict.fromkeys(names):
            require(name not in audit.owners, "Multiple registered source owners for " + name)
            audit.owners[name] = {
                "source": (root / Path(*name.split("."))).with_suffix(".lean"),
                "root": root, "kind": "registered", "args": library.get("moreLeanArgs", []),
            }
    audit.prefix = Path(foundation["leanPrefix"])
    audit.lean = audit.prefix / "bin/lean"
    audit.env.update(LEAN_SYSROOT=str(audit.prefix),
                     LEAN_PATH=f"{audit.objects}{os.pathsep}{foundation['leanPath']}")
    version = audit.capture([audit.lean, "--version"])
    require(version == foundation["leanVersion"]
            and version == f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {serial.LEAN_COMMIT}, Release)",
            "The actual compiler differs from the current fresh foundation.")
    mathlib = audit.capture(["git", "-C", audit.repo / ".lake/packages/mathlib", "rev-parse", "HEAD"])
    require(mathlib == serial.MATHLIB_COMMIT, "The restored Mathlib source pin changed.")
    audit.context.update(
        lean=version, mathlib=mathlib,
        manifestPins=json.loads((audit.repo / "lake-manifest.json").read_text()),
        freshEnvironment=foundation,
        freshEnvironmentVerifierSha256=digest(path),
        externalDependenciesFreshlyBuiltThisCampaign=True,
        externalDependencyPolicy="Same-run source-built foundation; no prior-run compiled inputs",
    )
    serial.save(audit.evidence / "fresh-environment-verification.json", foundation)
    audit.state("same-run fresh foundation verified; ready for all 945 original project source modules")
    return foundation


def retain_completed(args, checkpoint, serial):
    """Package fresh completed records for diagnosis after failure/interruption."""
    records_path = args.evidence / "build-records.json"
    manifest_path = args.evidence / "manifest.json"
    if not records_path.is_file() or not manifest_path.is_file():
        return None
    records = json.loads(records_path.read_text(), object_pairs_hook=checkpoint.unique_object)
    context = json.loads(manifest_path.read_text(), object_pairs_hook=checkpoint.unique_object)
    require(all(r.get("restoreVerified") is not True and r.get("compiledInCurrentRun") is not False
                for r in records.values()), "A fresh run cannot retain restored project objects.")
    # The target itself is never represented as an accepted dependency here.
    new_records = {name: record for name, record in records.items()
                   if name != "OneSidedFieldClosure"}
    if not new_records:
        return None
    context.update(acceptedTheoremClaim=False,
                   freshSourceValidationRequiresFullNewRun=True,
                   checkpointScope="Fresh completed dependencies for diagnosis; this workflow never restores them")
    metadata = args.evidence / "new-dependency-records"
    serial.save(metadata / "manifest.json", context)
    serial.save(metadata / "build-records.json", new_records)
    return checkpoint.pack(metadata, args.objects, args.new_checkpoint / "one-sided-fresh-dependencies.zip")


def run(args):
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Run Lean only in GitHub Actions.")
    verify_sources(args.changes, args.helpers)
    verify_configuration(args.repo)
    for path, expected in ((args.changes, os.environ.get("GITHUB_SHA")),
                           (args.helpers, HELPER_COMMIT), (args.repo, SOURCE_COMMIT)):
        actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        require(expected and actual == expected, "An exact checkout revision changed.")
    for path in (args.evidence, args.objects):
        require(not path.exists() or not any(path.iterdir()), "Fresh evidence/object directories are required.")
    builder, checkpoint, inputs = load_helpers(args.helpers)
    serial = builder.serial
    inputs.verify_sources(args.helpers)
    args.mode = "core"
    audit = builder.SpectralBuild(args)
    result = {"accepted": False, "sourceUnchanged": True, "originalAttemptCommit": ATTEMPT_COMMIT,
              "sourceSha256": ATTEMPT_SHA256, "currentCommit": os.environ["GITHUB_SHA"],
              "currentRun": os.environ.get("GITHUB_RUN_ID"), "mathematicalPremisesChanged": False,
              "proofSourceCommit": SOURCE_COMMIT, "helperCommit": HELPER_COMMIT,
              "helperSourcesSha256": HELPERS, "dependencyConfigurationSha256": SOURCE_CONFIGURATION,
              "freshProjectSourceBuild": True, "reusedProjectObjects": False,
              "oldAcceptanceReceiptsUsed": False, "compiledProjectModuleCount": 0,
              "partialTheoremAcceptanceClaimed": False, "exactSourceCompilationReached": False}
    try:
        shutil.copyfile(args.changes / ATTEMPT_PATH, args.evidence / "OneSidedFieldClosure.lean")
        shutil.copyfile(Path(__file__), args.evidence / "resume.py")
        serial.save(args.evidence / "result.json", result)
        for manifest in (None, "verification/stable-gaussian-pair-upstream/source-inputs.json",
                         "verification/stable-gaussian-pair-landau/source-inputs.json"):
            command = [sys.executable, str((audit.repo / "verification/stable-discriminant23-frontier/fetch_landau.py").resolve())]
            if manifest:
                command += ["--manifest", manifest]
            audit.command(command, "fetch-" + (Path(manifest).parent.name if manifest else "Landau"))
        foundation = setup_fresh_environment(audit, args, serial)
        result["freshEnvironmentReceiptSha256"] = foundation["receiptSha256"]
        require(audit.memory_mib == 11000, "The runner cannot reproduce the pinned compiler options.")
        audit.roots = ROOTS
        audit.context.update(audit="unchanged one-sided field attempt", requestedRoots=list(ROOTS),
                             scope="Exact original source verdict; no premise or theorem substitution",
                             continuationDriverSha256=digest(Path(__file__)),
                             originalAttemptSourceSha256=ATTEMPT_SHA256,
                             freshRepoBuild=True, reusedProjectObjects=False,
                             oldAcceptanceReceiptsUsed=False)
        plan = audit.closure(ROOTS)
        validate_plan(plan)
        serial.save(args.evidence / "source-plan.json", {
            name: {"sourceSha256": digest(entry["source"]), "kind": entry["kind"],
                   "imports": serial.imports(entry["source"])} for name, entry in plan.items()})
        audit.context.update(restoredModuleCount=0, plannedProjectModules=len(plan),
                             compiledProjectModuleCount=0)
        audit.state("fresh build of all 945 exact project dependencies")
        print("Compiling all 945 original ERH/GRH dependencies from source; zero restored project objects.", flush=True)
        for index, (name, entry) in enumerate(plan.items(), start=1):
            print(f"Fresh dependency {index}/{len(plan)}: {name}", flush=True)
            audit.compile(name, entry)
            audit.records[name]["compiledInCurrentRun"] = True
            for extension in (".ir", ".ir.sig"):
                relative = str(checkpoint.module_path(name, extension))
                if (audit.objects / relative).is_file():
                    audit.records[name]["objects"][relative] = digest(audit.objects / relative)
            result["compiledProjectModuleCount"] = index
            audit.context["compiledProjectModuleCount"] = index
            serial.save(args.evidence / "result.json", result)
            audit.state("completed fresh dependency " + name)
        require(len(audit.records) == 945 and result["compiledProjectModuleCount"] == 945,
                "Every original dependency must be freshly compiled before checking the target.")
        result["allOriginalProjectDependenciesFreshlyCompiled"] = True
        source = args.changes / ATTEMPT_PATH
        require(digest(source) == ATTEMPT_SHA256, "The original attempt changed before compilation.")
        shutil.copyfile(source, args.evidence / source.name)
        obj = audit.objects / "OneSidedFieldClosure.olean"
        arguments = ["-j1", "-M11000", "--tstack=65536", f"--root={source.parent}", "-o", str(obj), str(source)]
        log = args.evidence / "exact-original-verdict.log"
        start = time.monotonic()
        result["exactSourceCompilationReached"] = True
        serial.save(args.evidence / "result.json", result)
        with log.open("wb") as output:
            completed = subprocess.run(["/usr/bin/time", "-v", "-o", str(log.with_suffix(".resources.txt")),
                                        str(audit.lean), *arguments], cwd=audit.repo, env=audit.env,
                                       stdout=output, stderr=subprocess.STDOUT)
        result.update(compilerExitCode=completed.returncode, compilerSeconds=time.monotonic()-start,
                      compilerLogSha256=digest(log), compilerVerdictComplete=True)
        serial.save(args.evidence / "result.json", result)
        print(log.read_text(encoding="utf-8", errors="replace")[-30000:], flush=True)
        require(completed.returncode == 0, "The unchanged one-file attempt did not compile; inspect its exact Lean verdict.")
        require(obj.is_file(), "The exact source compiler produced no object.")
        reports = checked_axiom_reports(log.read_text(), serial)
        parts = [p for p in obj.parent.glob(obj.name + "*") if p.is_file()]
        before = {str(p.relative_to(audit.objects)): digest(p) for p in parts}
        audit.records["OneSidedFieldClosure"] = {
            "source": str(source), "sourceSha256": ATTEMPT_SHA256, "kind": "new-adapter",
            "imports": serial.imports(source), "compilerArguments": arguments, "objects": before}
        audit.replay("OneSidedFieldClosure")
        require(before == {str(p.relative_to(audit.objects)): digest(p) for p in parts},
                "The exact replayed object changed.")
        replay_log = audit.logs / "replay-OneSidedFieldClosure.log"
        require(replay_log.read_text().splitlines().count("KERNEL_REPLAY OneSidedFieldClosure") == 1,
                "The exact named replay marker is absent or duplicated.")
        for part in parts:
            shutil.copyfile(part, args.evidence / part.name)
        result.update(accepted=True, fullOriginalSourceCompiled=True, independentExactObjectReplayPassed=True,
                      theoremAxiomReports=reports, objectsSha256=before, replayLogSha256=digest(replay_log))
        serial.save(args.evidence / "accepted.json", result)
        audit.state("exact original one-file source accepted")
    except BaseException as error:
        result.update(accepted=False, error=str(error))
        (args.evidence / "failure.txt").write_text(traceback.format_exc())
        audit.context["error"] = str(error)
        audit.state("incomplete or exact source rejected; no theorem acceptance")
        raise
    finally:
        serial.save(args.evidence / "result.json", result)
        if result.get("exactSourceCompilationReached") and not result["accepted"]:
            quarantine = args.evidence / "quarantined-target-objects"
            for part in audit.objects.glob("OneSidedFieldClosure.*"):
                if part.is_file():
                    quarantine.mkdir(exist_ok=True)
                    shutil.copyfile(part, quarantine / part.name)
            if quarantine.exists():
                serial.save(quarantine / "status.json", {
                    "accepted": False, "reason": "Full-source compilation/axiom/replay gates did not all pass",
                    "sourceSha256": ATTEMPT_SHA256,
                })
        retain_completed(args, checkpoint, serial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--retain", action="store_true",
                       help="Package only completed new dependencies; never execute Lean.")
    for name in ("repo", "changes", "helpers", "evidence", "objects", "new-checkpoint",
                 "fresh-environment", "dependency-objects"):
        parser.add_argument("--" + name, type=Path, required=name in ("changes", "helpers"))
    args = parser.parse_args()
    args.changes, args.helpers = args.changes.resolve(), args.helpers.resolve()
    if args.check:
        verify_sources(args.changes, args.helpers)
        require(args.repo is not None, "The original source configuration is required for preflight.")
        verify_configuration(args.repo)
        print("ONE_SIDED_FRESH_SOURCE_CONFIGURATION_AND_HELPERS_VERIFIED")
        return
    if args.retain:
        require(all(getattr(args, name) is not None for name in ("evidence", "objects", "new_checkpoint")),
                "Retention requires explicit evidence, object and checkpoint directories.")
        verify_sources(args.changes, args.helpers)
        builder, checkpoint, _ = load_helpers(args.helpers)
        receipt = retain_completed(args, checkpoint, builder.serial)
        print(json.dumps({"retainedNewDependencies": receipt, "acceptedTheoremClaim": False}, indent=2))
        return
    require(all(getattr(args, name) is not None for name in (
        "repo", "evidence", "objects", "new_checkpoint", "fresh_environment", "dependency_objects")),
        "The hosted fresh build requires every explicit input/output path.")
    def interrupted(signum, frame):
        raise TimeoutError("The bounded fresh-source verification budget was exhausted.")
    signal.signal(signal.SIGTERM, interrupted)
    run(args)


if __name__ == "__main__":
    main()
