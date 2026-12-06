"""Build pinned spectral proof owners, replay them, then run the graph auditor.

The independent matrix jobs keep a successful core result available even if the
larger imported-RH application control fails. No reinforcement provider runs in
this workflow, and no previously compiled project objects are reused.
"""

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


HERE = Path(__file__).resolve().parent
REINFORCEMENT = HERE.parent / "dottie-certificate-reinforcement" / "run_audit.py"
spec = importlib.util.spec_from_file_location("erh_serial_source_builder", REINFORCEMENT)
serial = importlib.util.module_from_spec(spec)
spec.loader.exec_module(serial)

CORE_ROOTS = ("SuperZeta.UnitSpectrum", "SuperZeta.MellinRootPeeling")
APPLICATION_ROOT = "SpectralDirichletApplication"


class SpectralBuild(serial.Audit):
    def __init__(self, options):
        super().__init__(options)
        self.mode = options.mode
        expected_smoke_source = getattr(options, "expected_auditor_sha256", None)
        if expected_smoke_source is not None:
            actual_source = serial.digest(HERE / "SpectralDependencyAudit.lean")
            if expected_smoke_source != actual_source:
                raise ValueError("The current auditor differs from the prerequisite Lean-only smoke source.")
            self.context["prerequisiteAuditorSmokeSourceSha256"] = actual_source
        self.roots = (*CORE_ROOTS, APPLICATION_ROOT) if self.mode == "with-application" else CORE_ROOTS
        self.context.update(
            audit="spectral declaration provenance", mode=self.mode,
            requestedRoots=list(self.roots),
            sourceBuilderSha256=serial.digest(REINFORCEMENT),
            orchestrationSha256=serial.digest(Path(__file__)),
            theoremBodiesDropped=False, reusedProjectObjects=False,
        )

    def setup(self):
        # Reuse the audited owner/closure/compiler/replay methods, but not the
        # reinforcement-specific setup or any of its weighted source roots.
        if self.capture(["git", "rev-parse", "HEAD"]) != serial.SOURCE_COMMIT:
            raise ValueError("The theorem checkout does not match the fixed audited source pin.")
        if any(self.objects.rglob("*.olean")):
            raise ValueError("A fresh spectral object directory is required.")
        for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            source = self.repo / name
            shutil.copyfile(source, self.evidence / name)
            self.context[name + "Sha256"] = serial.digest(source)
        config = tomllib.loads((self.repo / "lakefile.toml").read_text())
        for lib in config["lean_lib"]:
            root = self.repo / lib.get("srcDir", ".")
            names = lib.get("roots", [lib["name"]]) + [
                name for name in lib.get("globs", []) if not name.endswith((".+", ".*"))]
            for name in dict.fromkeys(names):
                if name in self.owners:
                    raise ValueError(f"Multiple registered source owners for {name}")
                self.owners[name] = {
                    "source": (root / Path(*name.split("."))).with_suffix(".lean"),
                    "root": root, "kind": "registered", "args": lib.get("moreLeanArgs", []),
                }
        # The tool's exact source and the wrapper's exact source are evidence;
        # no archived theorem source is rewritten or replaced.
        source_evidence = self.evidence / "audit-source"
        source_evidence.mkdir()
        for filename in ("SpectralDependencyAudit.lean", "run_spectral_audit.py", "build_and_audit.py"):
            shutil.copyfile(HERE / filename, source_evidence / filename)
        self.state("fetching exact Mathlib cache")
        self.command(["lake", "exe", "cache", "get", "Mathlib"], "Mathlib-cache")
        version = self.capture(["lean", "--version"])
        if ("Lean (version 4.35.0, x86_64-unknown-linux-gnu," not in version
                or serial.LEAN_COMMIT not in version):
            raise ValueError(f"Unexpected Lean compiler: {version}")
        mathlib = self.capture(["git", "-C", self.repo / ".lake/packages/mathlib", "rev-parse", "HEAD"])
        if mathlib != serial.MATHLIB_COMMIT:
            raise ValueError("Mathlib resolved to a different revision.")
        self.prefix = Path(self.capture(["lake", "env", "lean", "--print-prefix"]))
        self.lean = self.prefix / "bin/lean"
        search = self.capture(["lake", "env", "printenv", "LEAN_PATH"])
        self.env.update(LEAN_SYSROOT=str(self.prefix), LEAN_PATH=f"{self.objects}{os.pathsep}{search}")
        self.context.update(
            lean=version, mathlib=mathlib,
            manifestPins=json.loads((self.repo / "lake-manifest.json").read_text()),
            scope={
                "proofs": "only the requested spectral source closure; no weighted or Hu job is invoked",
                "kernelReplay": "independent exact-object replay for each requested original root",
                "graph": "complete type/value/constructor/recursor dependency traversal by the separately recorded auditor",
                "positiveControl": self.mode == "with-application",
                "claimLimit": "recorded declaration dependencies, not mathematical novelty or universal semantic independence",
            },
        )
        self.state("ready for early auditor smoke compilation")

    def smoke(self):
        smoke_objects = self.evidence / "smoke-objects"
        smoke_objects.mkdir()
        source = HERE / "SpectralDependencyAudit.lean"
        obj = smoke_objects / "SpectralDependencyAudit.olean"
        log = self.command(
            [self.lean, "-j1", f"-M{self.memory_mib}", "--tstack=65536",
             f"--root={HERE}", "-o", obj, source],
            "early-auditor-smoke", timed=True,
        )
        if not obj.is_file():
            raise ValueError("Auditor smoke compilation produced no object.")
        self.context["earlyAuditorSmoke"] = {
            "passed": True, "sourceSha256": serial.digest(source),
            "objectSha256": serial.digest(obj), "logSha256": serial.digest(log),
            "beforeAnyProjectProofBuild": True,
        }
        self.state("auditor smoke compilation passed")

    def run(self):
        self.setup()
        self.smoke()
        self.state("planning exact spectral source closure")
        planned = self.closure(self.roots)
        serial.save(self.evidence / "source-plan.json", {
            name: {"source": str(entry["source"]), "sourceSha256": serial.digest(entry["source"]),
                   "kind": entry["kind"], "imports": serial.imports(entry["source"])}
            for name, entry in planned.items()
        })
        self.context["plannedProjectModules"] = len(planned)
        print(f"Spectral {self.mode}: {len(planned)} selected source modules", flush=True)
        for name, entry in planned.items():
            self.compile(name, entry)
        for root in self.roots:
            self.replay(root)
            module = Path(*root.split(".")).with_suffix(".olean")
            for suffix in ("", ".private", ".server"):
                source = Path(str(self.objects / module) + suffix)
                if source.is_file():
                    target = self.evidence / "root-objects" / source.relative_to(self.objects)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(source, target)
        self.completed.append("OriginalProofRoots")
        self.state("exact spectral roots independently replayed")
        dependency_receipt = self.evidence / "dependency-build-accepted.json"
        serial.save(dependency_receipt, {
            "accepted": True, "auditedCommit": serial.SOURCE_COMMIT,
            "auditBranchCommit": self.context["auditBranchCommit"],
            "requestedRoots": list(self.roots), "lean": self.context["lean"],
            "mathlib": self.context["mathlib"], "modules": self.records,
            "independentReplayRoots": list(self.roots),
        })
        self.command(
            [sys.executable, HERE / "run_spectral_audit.py", "--repo", self.repo,
             "--out", self.evidence / "declaration-audit", "--mode", self.mode,
             "--lean", self.lean, "--objects", self.objects,
             "--dependency-provenance", dependency_receipt,
             "--memory-mib", self.memory_mib],
            "spectral-declaration-audit", timed=True,
        )
        result = json.loads((self.evidence / "declaration-audit/accepted.json").read_text())
        if (result.get("accepted") is not True
                or result.get("actualApplicationPositiveControlChecked") is not (self.mode == "with-application")):
            raise ValueError("The requested spectral audit mode did not issue its acceptance.")
        self.command(["git", "diff", "--exit-code", "--", "lean-toolchain", "lake-manifest.json", "lakefile.toml"],
                     "fixed-config-unchanged")
        self.completed.append("DeclarationGraph")
        self.state("accepted")
        serial.save(self.evidence / "accepted.json", {
            "accepted": True, "mode": self.mode, "auditedCommit": serial.SOURCE_COMMIT,
            "auditBranchCommit": self.context["auditBranchCommit"],
            "originalProofRootReplayPassed": True,
            "declarationDependencyAuditPassed": True,
            "actualApplicationPositiveControlChecked": self.mode == "with-application",
            "dependencyBuildReceiptSha256": serial.digest(dependency_receipt),
            "declarationAuditReceiptSha256": serial.digest(self.evidence / "declaration-audit/accepted.json"),
            "contextSha256": serial.digest(self.evidence / "manifest.json"),
            "otherMatrixJobRequiredForThisReceipt": False,
        })


if __name__ == "__main__":
    def interrupted(signum, frame):
        raise TimeoutError("The bounded spectral audit execution time was exhausted.")
    signal.signal(signal.SIGTERM, interrupted)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("repo", "changes", "evidence", "objects"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--mode", choices=("core", "with-application"), required=True)
    parser.add_argument("--expected-auditor-sha256",
                        help="Bind this job to the auditor source compiled by the prerequisite smoke job.")
    audit = SpectralBuild(parser.parse_args())
    try:
        audit.run()
    except BaseException as error:
        audit.context["error"] = str(error)
        audit.state("incomplete")
        (audit.evidence / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
