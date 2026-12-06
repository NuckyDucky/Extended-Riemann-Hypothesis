"""Reuse exact compiled dependencies with isolated memory-lifetime audit changes."""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import traceback

import checkpoint
import checkpoint_inputs as inputs
import source_guard

HERE = Path(__file__).resolve().parent


def load_original(changes):
    source_guard.verify(changes)
    # Materialize byte-identical gate code beside the isolated repaired auditor.
    # No tracked original source is edited; the original workflow remains idle.
    for filename in ("build_and_audit.py", "run_spectral_audit.py"):
        source = changes / "verification/spectral-provenance" / filename
        target = HERE / filename
        inputs.require(not target.exists(), "A generated gate file already exists: " + filename)
        shutil.copyfile(source, target)
        inputs.require(checkpoint.digest(target) == checkpoint.digest(source),
                       "The materialized original gate differs: " + filename)
    path = HERE / "build_and_audit.py"
    spec = importlib.util.spec_from_file_location("pinned_spectral_source_builder", path)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    return original


def continuation_class(original):
    class SpectralContinuation(original.SpectralBuild):
        # run(), replay(), owner(), smoke(), and the full graph auditor remain
        # exactly the pinned original Python implementations. The isolated Lean
        # auditor changes queue/serialization lifetime, never acceptance policy.
        # Cached compilation never substitutes for a fresh replay verdict.
        def __init__(self, options):
            inputs.require(options.mode == "with-application", "The continuation must include the real application.")
            super().__init__(options)
            self.checkpoint_path = options.checkpoint.resolve(strict=True)
            self.receipt_path = options.checkpoint_receipt.resolve(strict=True)
            receipt = json.loads(self.receipt_path.read_text(), object_pairs_hook=checkpoint.unique_object)
            inputs.require(receipt == inputs.expected_receipt(), "Checkpoint authentication receipt changed.")
            inputs.require(self.memory_mib == 11000,
                           "The runner cannot reproduce the original 11000 MiB compiler arguments.")
            self._restored_names = frozenset()
            self._restored_once = False
            self.context.update(
                continuation="authenticated 838-module input and memory-bounded full dependency audit",
                continuationDriverSha256=checkpoint.digest(Path(__file__)),
                continuationInputReceiptSha256=checkpoint.digest(self.receipt_path),
                protectedOriginalSources=inputs.PROTECTED,
                originalSourceRun=inputs.RUN_ID,
                compilationReuseIsNotAcceptance=True,
                oldRootReplayReceiptsUsed=False,
                separateCoreJobInvoked=False,
            )

        def setup(self):
            super().setup()
            saved = self.evidence / "continuation-source"
            saved.mkdir()
            for path in sorted(HERE.glob("*.py")):
                shutil.copyfile(path, saved / path.name)
            shutil.copyfile(self.receipt_path, self.evidence / "checkpoint-authentication.json")

        def closure(self, roots):
            inputs.require(not self._restored_once, "Checkpoint restoration may happen only once.")
            planned = super().closure(roots)
            inputs.verify_archive_metadata(self.checkpoint_path)
            restored, report = checkpoint.restore(
                self.checkpoint_path, inputs.CHECKPOINT_SHA256, inputs.provenance(),
                planned, self.context, self.objects, self.memory_mib, original.serial.imports,
            )
            inputs.require(len(restored) == 838 and len(planned) == 838,
                           "The exact completed 838-module checkpoint was not fully restored.")
            self.records = restored
            self._restored_names = frozenset(restored)
            self._restored_once = True
            report.update(
                plannedModuleCount=len(planned),
                remainingModuleCount=len(set(planned) - set(restored)),
                remainingModules=[name for name in planned if name not in restored],
                rootReplaysStillRequired=list(self.roots),
                actualApplicationPositiveControlStillRequired=True,
                acceptedTheoremClaim=False,
            )
            original.serial.save(self.evidence / "checkpoint-restoration.json", report)
            self.context.update(
                freshRepoBuild=False, reusedProjectObjects=bool(restored),
                restoredModuleCount=len(restored),
                remainingModuleCount=len(planned) - len(restored),
                checkpointRestorationSha256=checkpoint.digest(self.evidence / "checkpoint-restoration.json"),
            )
            self.state("authenticated completed dependencies restored; application verification pending")
            print(f"Restored {len(restored)} completed modules; {len(planned) - len(restored)} remain.", flush=True)
            return planned

        def compile(self, name, entry):
            inputs.require(self._restored_once, "Compilation cannot precede checkpoint validation.")
            if name in self._restored_names:
                inputs.require(self.records[name].get("restoreVerified") is True,
                               "A cached compilation record lost its verification mark.")
                return
            super().compile(name, entry)
            # Original source compilation records main/private/server objects.
            # If this compiler also emitted IR, bind the successful module's
            # sidecars explicitly so a subsequent checkpoint cannot lose them.
            record = self.records[name]
            for extension in (".ir", ".ir.sig"):
                relative = str(checkpoint.module_path(name, extension))
                sidecar = self.objects / relative
                if sidecar.is_file():
                    record["objects"][relative] = checkpoint.digest(sidecar)
            record["compiledInCurrentRun"] = True
            self.state("completed module " + name)

    return SpectralContinuation


def main():
    inputs.require(os.environ.get("GITHUB_ACTIONS") == "true", "Run Lean only in GitHub Actions.")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "changes", "evidence", "objects", "checkpoint", "checkpoint-receipt"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--expected-auditor-sha256", required=True)
    args = parser.parse_args()
    args.mode = "with-application"
    changes = args.changes.resolve(strict=True)
    inputs.require(changes == HERE.parents[1], "The continuation code must belong to the recorded audit checkout.")
    head = subprocess.check_output(["git", "-C", str(changes), "rev-parse", "HEAD"], text=True).strip()
    inputs.require(bool(os.environ.get("GITHUB_SHA")) and head == os.environ["GITHUB_SHA"],
                   "The continuation checkout does not match this workflow commit.")
    for path in (args.evidence, args.objects):
        inputs.require(not path.exists() or not any(path.iterdir()),
                       "Fresh evidence and object directories are required.")
    original = load_original(changes)
    audit = continuation_class(original)(args)

    def interrupted(signum, frame):
        raise TimeoutError("The bounded spectral application continuation time was exhausted.")

    signal.signal(signal.SIGTERM, interrupted)
    try:
        audit.run()
    except BaseException as error:
        audit.context["error"] = str(error)
        audit.state("incomplete")
        (audit.evidence / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise


if __name__ == "__main__":
    main()
