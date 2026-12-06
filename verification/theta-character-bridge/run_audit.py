"""Fresh exact-source Lean audit of the abstract and concrete theta characters.

Only common pinned setup and the serial compiler/replay implementation are
reused. Neither the spectral auditor nor the reinforcement/Hu pipeline runs.
The acceptance concerns the exact printed statements, including their explicit
character assumptions; it does not assert an unsupplied adelic identification.
"""

import argparse
import importlib.util
import json
from pathlib import Path
import re
import shutil
import signal
import tomllib
import traceback


HERE = Path(__file__).resolve().parent
SHARED_SETUP = HERE.parent / "spectral-provenance" / "build_and_audit.py"
spec = importlib.util.spec_from_file_location("erh_pinned_source_setup", SHARED_SETUP)
shared = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)
serial = shared.serial

ABSTRACT_PREFIX = "ERH.ThetaCharacterBridge."
ABSTRACT_NAMES = (
    "IsAnticyclotomic", "restrictToNormOne", "restrictToNormOne_apply", "toUnits_divStar",
    "baseChange_restrictToNormOne", "square_square_of_cube_eq_one", "cubicAutChar",
    "cubicAutChar_apply", "baseChange_cubicAutChar", "finPart_cubicAutChar",
    "atUnif_cubicAutChar", "cubicAutChar_ne_one",
)
CONCRETE_NAMES = (
    "discriminant23CircleCharacter", "coe_discriminant23CircleCharacter",
    "discriminant23CircleCharacter_injective", "discriminant23CircleCharacter_cube",
    "discriminant23CircleCharacter_inv_coe", "discriminant23CircleCharacter_recovery",
    "discriminant23ClassWeight_eq_circleCharacter",
    "discriminant23ClassWeight_prime_eq_circleCharacter",
    "discriminant23ClassSeries_hasProd_circleCharacter",
)
STAGES = (
    ("AbstractCharacter", "ThetaClassCharacterBridge",
     tuple(ABSTRACT_PREFIX + name for name in ABSTRACT_NAMES),
     tuple(ABSTRACT_PREFIX + name for name in ("IsAnticyclotomic", "restrictToNormOne", "cubicAutChar"))),
    ("Discriminant23Character", "Discriminant23ThetaCharacter",
     tuple("FieldTarget." + name for name in CONCRETE_NAMES),
     ("FieldTarget.discriminant23CircleCharacter",)),
)
UNREQUESTED_PROOF_ROOTS = {
    "Main", "SpectralDirichletApplication", "HuTransportedProof", "HeckeSevenEighthsSolution",
    "HeckeSevenEighthsTransfer", "DirectAbelianScope", "CompactDirichletFieldLink",
}


class ThetaAudit(shared.SpectralBuild):
    def __init__(self, options):
        evidence = options.evidence.resolve()
        if evidence.is_dir():
            permitted = {"map-validation.json", "map-validation.log"}
            stale = sorted(path.name for path in evidence.iterdir()
                           if path.name not in permitted or not path.is_file())
            if stale:
                raise ValueError(f"Use a fresh proof-evidence directory; existing entries: {stale}")
        objects = options.objects.resolve()
        if objects.is_dir() and any(objects.iterdir()):
            raise ValueError("Use an empty object directory; previous project objects cannot be reused.")
        options.mode = "theta-character-bridge"
        super().__init__(options)
        self.roots = tuple(module for _, module, _, _ in STAGES)
        self.context.update(
            audit="theta character bridge", mode="theta-character-bridge",
            requestedRoots=list(self.roots),
            commonSetupSha256=serial.digest(SHARED_SETUP),
            thetaRunnerSha256=serial.digest(Path(__file__)),
        )

    def setup(self):
        actual_changes = self.capture(["git", "-C", self.changes, "rev-parse", "HEAD"])
        declared_changes = self.context["auditBranchCommit"]
        if declared_changes is not None and actual_changes != declared_changes:
            raise ValueError("The bridge checkout differs from the GitHub event commit.")
        self.context["auditBranchCommit"] = actual_changes
        # This is pinned source-owner/cache initialization only. In particular,
        # do not call shared.SpectralBuild.run/smoke or serial.Audit.run/setup.
        super().setup()
        character_module = "Lib.ClassField.HeckeCharacter.CharacterDefs"
        character_owner = self.owner(character_module)
        compact_root = self.repo / ".lake/packages/GRH/grh-compact"
        compact_config = compact_root / "lakefile.toml"
        compact_settings = tomllib.loads(compact_config.read_text(encoding="utf-8"))
        if compact_settings.get("srcDir") != "src":
            raise ValueError("The pinned compact GRH package has a different source directory.")
        expected_character = compact_root / "src/Lib/ClassField/HeckeCharacter/CharacterDefs.lean"
        if (character_owner is None or character_owner["source"].resolve() != expected_character.resolve()
                or self.context.get("GRH") != serial.GRH_COMMIT):
            raise ValueError("The compact character definitions did not resolve to the exact pinned GRH source owner.")
        self.context["compactCharacterSource"] = {
            "module": character_module, "source": str(expected_character),
            "sha256": serial.digest(expected_character), "GRH": serial.GRH_COMMIT,
            "packageConfiguration": str(compact_config),
            "packageConfigurationSha256": serial.digest(compact_config),
            "packageSourceDirectory": compact_settings["srcDir"],
            "declaredLeanOptions": compact_settings.get("leanOptions", {}),
            "declaredMoreLeanArgs": compact_settings.get("moreLeanArgs", []),
            "resolvedOwnerArguments": character_owner["args"],
        }
        shutil.copyfile(compact_config, self.evidence / "GRH-compact-lakefile.toml")
        self.context["scope"] = {
            "proofs": "actual dependency closures of the two named new character modules",
            "sourcePin": serial.SOURCE_COMMIT,
            "compactCharacterAPI": "Lib.ClassField.HeckeCharacter.CharacterDefs at " + serial.GRH_COMMIT,
            "acceptance": "exact printed Lean statements, source/object hashes, standard-three axiom gate, and independent exact-object replay",
            "assumptions": "order-three and anticyclotomic hypotheses remain explicit in the abstract theorem types",
            "claimLimit": "no assertion that the concrete ideal-class character has already been identified with the abstract adelic input; no RH result is claimed",
            "mapValidation": "structural and link validation only, separate from Lean theorem acceptance",
        }
        extension = self.changes / "verification/theta-character-bridge"
        source_dir = extension / "source"
        self.definitions = {}
        for stage, module, targets, definitions in STAGES:
            source = source_dir / f"{module}.lean"
            self.add(module, source, source_dir, "new-adapter")
            self.definitions[stage] = definitions
            if not targets or len(targets) != len(set(targets)):
                raise ValueError(f"A unique, nonempty exact target list is required for {stage}.")
            if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", name) for name in (*targets, *definitions)):
                raise ValueError("Unexpected audit declaration syntax.")
        shutil.copytree(source_dir, self.evidence / "bridge-source")
        shutil.copyfile(Path(__file__), self.evidence / "theta-runner.py")
        for relative in ("docs/proofs/theta-lift-reinforcement-map.json",
                         "docs/proofs/theta-lift-reinforcement-map.md"):
            source = self.changes / relative
            if not source.is_file():
                raise ValueError(f"The published character map is missing: {relative}")
            shutil.copyfile(source, self.evidence / source.name)
            self.context[relative + "Sha256"] = serial.digest(source)
        self.state("ready for abstract character source closure")

    def type_audit(self, stage, modules, targets):
        # The shared implementation prints every exact type and rejects any
        # axiom beyond propext, Classical.choice, and Quot.sound.
        super().type_audit(stage, modules, targets)
        definitions = self.definitions[stage]
        source = self.evidence / f"{stage}Definitions.lean"
        source.write_text("\n".join(f"import {module}" for module in modules) + "\n\n" +
                          "\n".join(f"#print {name}" for name in definitions) + "\n", encoding="utf-8")
        log = self.command([self.lean, "-j1", f"-M{self.memory_mib}", "--tstack=65536", source],
                           f"{stage}-printed-definitions", timed=True)
        self.context.setdefault("definitionReports", {})[stage] = {
            "declarations": list(definitions), "sourceSha256": serial.digest(source),
            "logSha256": serial.digest(log),
        }

    def run(self):
        self.setup()
        for stage, module, targets, _ in STAGES:
            planned = self.closure([module])
            unexpected = UNREQUESTED_PROOF_ROOTS.intersection(planned)
            unexpected.update(name for name in planned if name.startswith("ERH.StableCompactDirichlet"))
            if unexpected:
                raise ValueError(f"This character-only job unexpectedly reached other proof roots: {sorted(unexpected)}")
            self.stage(stage, [module], targets, [module])
        self.command(["git", "diff", "--exit-code", "--", "lean-toolchain", "lake-manifest.json", "lakefile.toml"],
                     "fixed-config-unchanged")
        self.state("accepted")
        serial.save(self.evidence / "accepted.json", {
            "accepted": True, "auditedCommit": serial.SOURCE_COMMIT,
            "auditBranchCommit": self.context["auditBranchCommit"],
            "lean": self.context["lean"], "mathlib": self.context["mathlib"],
            "GRH": self.context.get("GRH"),
            "targets": {stage: list(targets) for stage, _, targets, _ in STAGES},
            "axioms": self.axioms, "independentReplayRoots": list(self.roots),
            "stageReceipts": {stage: serial.digest(self.evidence / "stage-acceptance" / f"{stage}.json")
                              for stage, _, _, _ in STAGES},
            "definitionReports": self.context["definitionReports"],
            "manifestSha256": serial.digest(self.evidence / "manifest.json"),
            "claimLimit": self.context["scope"]["claimLimit"],
        })


if __name__ == "__main__":
    def interrupted(signum, frame):
        raise TimeoutError("The bounded theta bridge verification time was exhausted.")
    signal.signal(signal.SIGTERM, interrupted)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("repo", "changes", "evidence", "objects"):
        parser.add_argument("--" + option, type=Path, required=True)
    audit = ThetaAudit(parser.parse_args())
    try:
        audit.run()
    except BaseException as error:
        audit.context["error"] = str(error)
        audit.state("incomplete")
        (audit.evidence / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
