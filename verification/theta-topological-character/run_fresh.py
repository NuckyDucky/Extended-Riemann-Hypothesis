"""Rebuild all theta stages from source against this run's fresh foundation.

The setup is explicit and never invokes the historical cache/downloader/setup
path.  Existing source ownership, compiler arguments, exact type/axiom checks,
stage receipts, and independent root replay methods remain inherited unchanged.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import sys
import tomllib
import traceback

from source_guard import validate


HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "theta-character-bridge"
CM = HERE.parent / "theta-cm-character"
CONJUGATION = HERE.parent / "theta-conjugation-character"
# Verify the inherited Python implementations before importing/executing them.
INITIAL_SOURCE_REPORT = validate(HERE.parent.parent)
sys.path.insert(0, str(OLD))


def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


base = load_module("erh_original_theta_audit", OLD / "run_audit.py")
serial = base.serial
environment = load_module("erh_full_rebuild_environment", HERE.parent / "full-rebuild" / "environment.py")
cm_guard = load_module("erh_theta_cm_source_guard", CM / "source_guard.py")
conjugation_guard = load_module("erh_theta_conjugation_source_guard", CONJUGATION / "source_guard.py")

EXPECTED_ROOTS = (
    "ThetaClassCharacterBridge", "Discriminant23ThetaCharacter",
    "Discriminant23FiniteIdeleCharacter", "Discriminant23TopologicalCharacter",
    "Discriminant23CMHeckeCharacter",
    "Discriminant23ClassConjugation", "Discriminant23AnticyclotomicCharacter",
)
EXPECTED_TARGET_COUNTS = (12, 9, 13, 24, 11, 6, 12)
TOTAL_TARGET_COUNT = sum(EXPECTED_TARGET_COUNTS)
EXPECTED_ADAPTER_SOURCES = {
    **{name: f"verification/theta-character-bridge/source/{name}.lean"
       for name in EXPECTED_ROOTS[:3]},
    EXPECTED_ROOTS[3]: "verification/theta-topological-character/source/Discriminant23TopologicalCharacter.lean",
    EXPECTED_ROOTS[4]: "verification/theta-cm-character/source/Discriminant23CMHeckeCharacter.lean",
    **{name: f"verification/theta-conjugation-character/source/{name}.lean"
       for name in EXPECTED_ROOTS[5:]},
}


def stage_plan(topological, cm, conjugation):
    """Retain the preceding 69 targets and append the concrete arithmetic chain."""
    selected = (*base.STAGES, *(
        (spec["stage"], spec["roots"][0], tuple(spec["targets"]), tuple(spec["printDefinitions"]))
        for spec in (topological, cm)
    ), *(
        (spec["stage"], spec["root"], tuple(spec["targets"]), tuple(spec["printDefinitions"]))
        for spec in conjugation["stages"]
    ))
    if tuple(module for _, module, _, _ in selected) != EXPECTED_ROOTS:
        raise ValueError("The seven exact theta roots must be retained in order.")
    if len({stage for stage, _, _, _ in selected}) != len(EXPECTED_ROOTS):
        raise ValueError("Every theta stage must have its own receipt identity.")
    targets = [target for _, _, names, _ in selected for target in names]
    if (tuple(len(names) for _, _, names, _ in selected) != EXPECTED_TARGET_COUNTS
            or len(targets) != TOTAL_TARGET_COUNT or len(set(targets)) != TOTAL_TARGET_COUNT):
        raise ValueError("All preceding 69 targets and 18 unique conjugation/character targets are required.")
    owners = {}
    for spec in (topological, cm, conjugation):
        for key in ("priorAdapterSources", "newModuleSources"):
            for module, relative in spec.get(key, {}).items():
                if module in owners:
                    raise ValueError(f"Multiple continuation source owners for {module}")
                owners[module] = relative
    if owners != EXPECTED_ADAPTER_SOURCES:
        raise ValueError("Every adapter must retain its exact reviewed source owner.")
    return selected, owners


class FreshThetaAudit(base.ThetaAudit):
    def __init__(self, options):
        # Check the raw checkout paths before the inherited constructor resolves
        # them, so a symlinked source root cannot evade the CM source guard.
        cm_guard.validate(options.changes, options.repo, options.changes)
        conjugation_guard.validate(options.changes, options.repo, options.changes)
        # The old constructor only initializes state. Its setup, checkpoint
        # restoration and cache path are not called by this subclass.
        options.stage = "finite-idele"
        options.checkpoint_zip = None
        options.checkpoint_receipt = None
        options.allow_fresh = True
        super().__init__(options)
        self.specification = json.loads((HERE / "stage.json").read_text())
        self.cm_specification = json.loads((CM / "stage.json").read_text())
        self.conjugation_specification = json.loads((CONJUGATION / "stage.json").read_text())
        self.selected, self.adapter_sources = stage_plan(
            self.specification, self.cm_specification, self.conjugation_specification)
        self.roots = tuple(module for _, module, _, _ in self.selected)
        self.options.stage = "all-seven-fresh"
        self.context.update(
            audit="full clean theta character rebuild",
            mode="full-clean-theta", selectedStage="all-seven-fresh",
            requestedRoots=list(self.roots),
            freshNamedTargetCount=TOTAL_TARGET_COUNT, freshIndependentRootReplayCount=len(self.roots),
            continuationRunnerSha256=serial.digest(Path(__file__)),
            environmentVerifierSha256=serial.digest(HERE.parent / "full-rebuild" / "environment.py"),
            cmStageManifestSha256=serial.digest(CM / "stage.json"),
            cmSourceGuardSha256=serial.digest(CM / "source_guard.py"),
            conjugationStageManifestSha256=serial.digest(CONJUGATION / "stage.json"),
            conjugationSourceGuardSha256=serial.digest(CONJUGATION / "source_guard.py"),
            checkpointRestorationAllowed=False,
            priorTheoremAcceptanceReused=False,
        )

    def verified_foundation(self):
        foundation = environment.verify_fresh_environment(
            self.repo, self.options.fresh_environment,
            self.options.dependency_objects)
        if foundation.get("accepted") is not True:
            raise ValueError("This run's source-built dependency foundation was not accepted.")
        if foundation.get("sourceCommit") != serial.SOURCE_COMMIT:
            raise ValueError("The source-built foundation belongs to a different theorem checkout.")
        for key, variable in (("runId", "GITHUB_RUN_ID"), ("runAttempt", "GITHUB_RUN_ATTEMPT"),
                              ("workflowSha", "GITHUB_SHA")):
            if str(foundation.get(key)) != os.environ.get(variable):
                raise ValueError(f"The foundation is not from this workflow execution: {key}")
        if foundation.get("mathlibCommit") != serial.MATHLIB_COMMIT:
            raise ValueError("The fresh Mathlib source revision differs from the accepted theta pin.")
        if serial.LEAN_COMMIT not in foundation.get("leanVersion", ""):
            raise ValueError("The fresh foundation uses a different pinned compiler.")
        return foundation

    def setup(self):
        if self.records or any(self.objects.iterdir()):
            raise ValueError("The clean theta closure requires an empty project-object directory.")
        if self.options.checkpoint_zip or self.options.checkpoint_receipt:
            raise ValueError("Historical dependency checkpoints are forbidden in this full rebuild.")
        source_report = validate(self.changes)
        serial.save(self.evidence / "source-boundary-checks.json", source_report)
        cm_source_report = cm_guard.validate(self.changes, self.repo, self.changes)
        serial.save(self.evidence / "cm-source-boundary-checks.json", cm_source_report)
        conjugation_source_report = conjugation_guard.validate(self.changes, self.repo, self.changes)
        serial.save(self.evidence / "conjugation-source-boundary-checks.json", conjugation_source_report)
        actual_changes = self.capture(["git", "-C", self.changes, "rev-parse", "HEAD"])
        if actual_changes != os.environ.get("GITHUB_SHA"):
            raise ValueError("The continuation checkout is not the current workflow source SHA.")
        self.context["auditBranchCommit"] = actual_changes
        if self.capture(["git", "rev-parse", "HEAD"]) != serial.SOURCE_COMMIT:
            raise ValueError("The original mathematical source pin changed.")

        foundation = self.verified_foundation()
        self.prefix = Path(foundation["leanPrefix"])
        self.lean = self.prefix / "bin/lean"
        self.env.update(
            LEAN_SYSROOT=str(self.prefix),
            LEAN_PATH=f"{self.objects}{os.pathsep}{foundation['leanPath']}",
        )
        # The verifier authenticates the complete foundation object inventory.
        # This path includes only source-built support packages from this run
        # and the pinned Lean distribution, never GRH/project proof objects.
        self.context.update(
            lean=foundation["leanVersion"], mathlib=foundation["mathlibCommit"],
            freshFoundation=foundation,
            manifestPins=json.loads((self.repo / "lake-manifest.json").read_text()),
            freshRepoBuild=True, reusedProjectObjects=False,
            mathematicalSourcePin=serial.SOURCE_COMMIT,
            sourceBoundaryReportSha256=serial.digest(self.evidence / "source-boundary-checks.json"),
            cmSourceBoundaryReportSha256=serial.digest(self.evidence / "cm-source-boundary-checks.json"),
            conjugationSourceBoundaryReportSha256=serial.digest(self.evidence / "conjugation-source-boundary-checks.json"),
            scope={
                "proofs": "complete fresh source closure of all seven theta stages",
                "sourcePin": serial.SOURCE_COMMIT,
                "acceptance": "fresh exact types, standard-three axiom reports, exact emitted root replay",
                "assumptions": "the original abstract cubic and anticyclotomic hypotheses remain explicit; the concrete character stages prove those inputs for the original field",
                "claimLimit": "the concrete CM, conjugation, anticyclotomic and base-change realizations do not supply quantitative theta estimates or an RH conclusion",
                "dependencyReuse": "only the authenticated source-built Mathlib/support foundation from this same workflow run and attempt",
                "freshTargets": "all original and new adapters compile and replay afresh",
            },
        )
        shutil.copyfile(self.options.fresh_environment, self.evidence / "foundation-receipt.json")
        for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            source = self.repo / name
            shutil.copyfile(source, self.evidence / name)
            self.context[name + "Sha256"] = serial.digest(source)
        config = tomllib.loads((self.repo / "lakefile.toml").read_text())
        for library in config["lean_lib"]:
            root = self.repo / library.get("srcDir", ".")
            names = library.get("roots", [library["name"]]) + [
                name for name in library.get("globs", []) if not name.endswith((".+", ".*"))]
            for name in dict.fromkeys(names):
                if name in self.owners:
                    raise ValueError(f"Multiple original source owners for {name}")
                self.owners[name] = {
                    "source": (root / Path(*name.split("."))).with_suffix(".lean"),
                    "root": root, "kind": "registered", "args": library.get("moreLeanArgs", []),
                }

        character_owner = self.owner("Lib.ClassField.HeckeCharacter.CharacterDefs")
        compact_root = self.repo / ".lake/packages/GRH/grh-compact"
        compact_config = compact_root / "lakefile.toml"
        compact_settings = tomllib.loads(compact_config.read_text())
        expected_character = compact_root / "src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean"
        if (compact_settings.get("srcDir") != "src" or character_owner is None
                or character_owner["source"].resolve() != expected_character.resolve()
                or self.context.get("GRH") != serial.GRH_COMMIT):
            raise ValueError("The original compact Hecke-character owner or source revision changed.")
        self.context["compactCharacterSource"] = {
            "module": "Lib.ClassField.HeckeCharacter.CharacterDefs",
            "source": str(expected_character), "sha256": serial.digest(expected_character),
            "GRH": serial.GRH_COMMIT, "packageConfiguration": str(compact_config),
            "packageConfigurationSha256": serial.digest(compact_config),
            "packageSourceDirectory": compact_settings["srcDir"],
            "declaredLeanOptions": compact_settings.get("leanOptions", {}),
            "declaredMoreLeanArgs": compact_settings.get("moreLeanArgs", []),
            "resolvedOwnerArguments": character_owner["args"],
        }
        shutil.copyfile(compact_config, self.evidence / "GRH-compact-lakefile.toml")

        self.definitions = {}
        for stage, module, targets, definitions in self.selected:
            relative = self.adapter_sources.get(module)
            if relative is None:
                raise ValueError(f"No exact source owner for audited adapter {module}")
            source = self.changes / relative
            self.add(module, source, source.parent, "new-adapter")
            self.definitions[stage] = definitions
            if not targets or len(targets) != len(set(targets)):
                raise ValueError("Every selected stage needs its unique exact declaration inventory.")
            target = self.evidence / "bridge-source" / source.name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        evidence_code = self.evidence / "audit-source"
        evidence_code.mkdir()
        for path in (Path(__file__), HERE / "stage.json", HERE / "source_guard.py",
                     CM / "stage.json", CM / "source_guard.py",
                     CONJUGATION / "stage.json", CONJUGATION / "source_guard.py",
                     OLD / "run_audit.py", OLD / "checkpoint.py",
                     base.SHARED_SETUP, base.shared.REINFORCEMENT):
            # Include the parent directory to distinguish the inherited runners.
            destination = evidence_code / path.parent.name / path.name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, destination)
        planned = self.closure(self.roots)
        unexpected = base.UNREQUESTED_PROOF_ROOTS.intersection(planned)
        unexpected.update(name for name in planned if name.startswith("ERH.StableCompactDirichlet"))
        if unexpected:
            raise ValueError(f"The character-only closure reached unrelated proof roots: {sorted(unexpected)}")
        serial.save(self.evidence / "full-source-plan.json", {
            name: {"source": str(entry["source"]), "sourceSha256": serial.digest(entry["source"]),
                   "kind": entry["kind"], "imports": serial.imports(entry["source"]),
                   "arguments": entry["args"]}
            for name, entry in planned.items()
        })
        self.context["buildPreflight"] = {
            "totalProjectModules": len(planned), "restoredProjectModules": 0,
            "pendingProjectModules": len(planned), "pendingOrder": list(planned),
            "freshNamedTargets": sum(len(targets) for _, _, targets, _ in self.selected),
            "freshReplayRoots": list(self.roots),
            "foundationSeparate": "complete Mathlib/support rebuild authenticated from this same run",
        }
        print(f"Full clean theta: {len(planned)} project/GRH modules; "
              f"{sum(len(targets) for _, _, targets, _ in self.selected)} targets; "
              f"{len(self.roots)} independent root replays", flush=True)
        self.state("fresh source and foundation preflight passed")

    def run(self):
        super().run()
        original = json.loads((self.evidence / "accepted.json").read_text())
        expected_targets = {stage: list(targets) for stage, _, targets, _ in self.selected}
        expected_names = {name for targets in expected_targets.values() for name in targets}
        if (original.get("accepted") is not True
                or original.get("selectedStage") != "all-seven-fresh"
                or original.get("independentReplayRoots") != list(EXPECTED_ROOTS)
                or original.get("targets") != expected_targets
                or original.get("axioms") != self.axioms):
            raise ValueError("The inherited exact-root acceptance gates did not all pass.")
        if set(self.axioms) != expected_names or len(self.axioms) != TOTAL_TARGET_COUNT:
            raise ValueError("The full fresh theta receipt is missing named axiom reports.")
        # A later stage must not change any of the source inputs checked before
        # the seven builds. The common foundation and inherited replay gates
        # retain their existing identity and behavior.
        source_report = self.evidence / "source-boundary-checks.json"
        cm_source_report = self.evidence / "cm-source-boundary-checks.json"
        conjugation_source_report = self.evidence / "conjugation-source-boundary-checks.json"
        if (serial.digest(source_report) != self.context["sourceBoundaryReportSha256"]
                or serial.digest(cm_source_report) != self.context["cmSourceBoundaryReportSha256"]
                or serial.digest(conjugation_source_report) != self.context["conjugationSourceBoundaryReportSha256"]):
            raise ValueError("An initial theta source-boundary report changed during the build.")
        if (validate(self.changes) != json.loads(source_report.read_text())
                or cm_guard.validate(self.changes, self.repo, self.changes) !=
                json.loads(cm_source_report.read_text())
                or conjugation_guard.validate(self.changes, self.repo, self.changes) !=
                json.loads(conjugation_source_report.read_text())):
            raise ValueError("A reviewed theta source boundary changed during the build.")
        serial.save(self.evidence / "accepted-full-clean-theta.json", {
            **original,
            "allThetaStagesCheckedInThisJob": True,
            "fullCleanThetaAccepted": True,
            "freshProjectSourceClosure": True,
            "oldProjectObjectsRestored": False,
            "freshFoundationReceiptSha256": self.context["freshFoundation"]["receiptSha256"],
            "runId": os.environ["GITHUB_RUN_ID"],
            "runAttempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "workflowSha": os.environ["GITHUB_SHA"],
            "freshNamedTargetCount": TOTAL_TARGET_COUNT,
            "freshIndependentRootReplayCount": len(EXPECTED_ROOTS),
            "sourceBoundaryReportSha256": self.context["sourceBoundaryReportSha256"],
            "cmSourceBoundaryReportSha256": self.context["cmSourceBoundaryReportSha256"],
            "conjugationSourceBoundaryReportSha256": self.context["conjugationSourceBoundaryReportSha256"],
            "unselectedStageConclusion": "all three original character stages and the topological, CM, class-conjugation and actual anticyclotomic/base-change stages were checked",
        })


def main():
    def interrupted(signum, frame):
        raise TimeoutError("The bounded clean theta build exhausted its hosted execution budget.")
    signal.signal(signal.SIGTERM, interrupted)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("repo", "changes", "evidence", "objects", "fresh-environment", "dependency-objects"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--time-budget-seconds", type=int, default=19200)
    parser.add_argument("--reserve-seconds", type=int, default=900)
    audit = FreshThetaAudit(parser.parse_args())
    try:
        audit.run()
    except BaseException as error:
        audit.context["error"] = str(error)
        audit.state("incomplete")
        (audit.evidence / "failure.txt").write_text(traceback.format_exc())
        raise


if __name__ == "__main__":
    main()
