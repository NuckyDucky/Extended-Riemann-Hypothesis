"""Fresh, serial Lean verification of the finite-height certificate adapters.

The fixed checkout supplies proof sources. The audit branch supplies only the
new adapters and explicitly recorded count-only ports. No old project objects
are reused. Mathlib's cache is the sole precompiled proof dependency cache.
"""

import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import tomllib
import traceback


SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
GRH_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"
HU_EXPORT_SHA256 = "0b5d603685aa6785090d5cd192cc658f36910579b30da7d9bf787737059603ee"
HU_CHECKPOINT_SHA256 = "65a161f35aa265aebcd31f5cfe72aa51c89485fe22ff19d3f5c0ee53fb84bc80"
HU_RECEIPT_SHA256 = "28ad7ca231219e714fa276aec93430b63f83c87dbddde506ac3a7fe8080a954f"
WEIGHTED_PLAN_SHA256 = "8a7ee44181a98abca4bbc4e7fb9dc2d9a8e5b330e62dba80280a095a0722dc3d"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta) )*import[ \t]+([^\n]+)")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
EXTERNAL = {"Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Init", "Std", "LeanChecker"}


def lean_option_flags(options, prefix=""):
    """Preserve pinned package options, including TOML's dotted option keys."""
    result = []
    for key, value in options.items():
        name = f"{prefix}.{key}" if prefix else key
        if isinstance(value, dict):
            result.extend(lean_option_flags(value, name))
        elif isinstance(value, (bool, int, float, str)):
            rendered = str(value).lower() if isinstance(value, bool) else str(value)
            result.append(f"-D{name}={rendered}")
        else:
            raise ValueError(f"Unsupported pinned Lean option value: {name}")
    return result
NEW_MODULES = (
    "DottieReinforcementCore", "DottieHeight100Reinforcement",
    "DottieHeight31Reinforcement", "DottieCertificateReinforcement",
    "DottieLowHeightReinforcement", "Discriminant23FiniteClassExclusion",
)
BASE_TARGETS = (
    "FieldTarget.dottie_disk_nonzero_of_local_signed_boundary",
    "FieldTarget.mixedTheta_weighted_boundary_of_rational_samples",
    "FieldTarget.exists_dottieRationalWeightedSamples_of_nonzero",
    "FieldTarget.dottie_completed_weighted_samples_iff_nonzero",
    "FieldTarget.mixedTheta_ne_zero_of_dottie_weighted_samples",
    "FieldTarget.IsDottieCompletedWeightedSampleCertificate",
    "FieldTarget.HasDottieCompletedWeightedSamplesToSevenEighths",
    "FieldTarget.weighted_dottie_cover_forward_audit",
    "FieldTarget.DottieRationalWeightedCertificate.ofExists",
    "FieldTarget.DottieRationalWeightedCertificate.hasSamples",
    "FieldTarget.DottieRationalWeightedCertificate.nonzero",
    "FieldTarget.reinforcement_dottie_height100_fit",
)
HEIGHT100_TARGETS = (
    "FieldTarget.discriminant23_height100_ne_zero_strip_band",
    "FieldTarget.discriminant23Height100Certificate",
    "FieldTarget.discriminant23QuadraticHeight100Certificate",
    "FieldTarget.discriminant23_height100_certificate_valid",
    "FieldTarget.discriminant23_height100_weighted_samples",
    "FieldTarget.discriminant23_height100_nonzero_via_weighted_samples",
)
LOW_HEIGHT_TARGETS = (
    "FieldTarget.discriminant23_dedekind_ne_zero_to_seven_sixths",
    "FieldTarget.re_discriminant23_signed_base_le_on_wide_strip",
    "FieldTarget.discriminant23_quadratic_ne_zero_to_seven_sixths",
    "FieldTarget.discriminant23_low_boundary_weighted_samples",
    "FieldTarget.discriminant23_low_boundary_nonzero_via_weighted_samples",
)
FINITE_CLASS_TARGETS = (
    "FieldTarget.discriminant23_character_ne_zero_above_seven_eighths",
    "FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths",
    "FieldTarget.discriminant23_character_counts_at_thirty_one",
    "FieldTarget.discriminant23_character_line_through_thirty_one",
    "FieldTarget.discriminant23_field_counts_at_thirty_one_add_eighty_four",
    "FieldTarget.discriminant23_zero_iff_base_through_thirty_one_off_line",
    "FieldTarget.discriminant23_character_off_line_count_through_thirty_one_eq_zero",
    "FieldTarget.discriminant23_off_line_count_through_thirty_one_eq_base",
    "FieldTarget.discriminant23_count_excess_through_thirty_one_eq_base",
)
HEIGHT31_TARGETS = (
    "FieldTarget.discriminant23_character_ne_zero_above_seven_eighths",
    "FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths",
    "FieldTarget.discriminant23_character_counts_at_thirty_one",
    "FieldTarget.discriminant23_character_line_through_thirty_one",
    "FieldTarget.linked_discriminant23_base",
    "FieldTarget.discriminant23_quadratic_nonzero_right",
    "FieldTarget.discriminant23_field_nonzero_right_through_thirty_one",
    "FieldTarget.discriminant23QuadraticWeightedCertificate",
    "FieldTarget.discriminant23ThirtyOneCertificate",
    "FieldTarget.discriminant23_thirty_one_certificate_valid",
    "FieldTarget.discriminant23_thirty_one_weighted_samples",
    "FieldTarget.discriminant23ThirtyOneBoundaryCertificate",
    "FieldTarget.discriminant23_thirty_one_boundary_weighted_samples",
    "FieldTarget.discriminant23_thirty_one_boundary_nonzero_via_weighted_samples",
)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temp.replace(path)


def imports(source):
    return [word for line in IMPORT.findall(source.read_text(encoding="utf-8-sig"))
            for word in line.split("--", 1)[0].split()]


def verify_count_provenance(repo, changes, count_scope):
    manifest = json.loads((count_scope / "provenance.json").read_text())
    if manifest["schema_version"] != 1 or manifest["source_ref"] != SOURCE_COMMIT:
        raise ValueError("Unexpected count-only provenance schema or source pin.")
    expected_files = set()
    for item in manifest["files"]:
        if item["original_ref"] != SOURCE_COMMIT:
            raise ValueError("A count-only port uses a different original revision.")
        original = (repo / item["original_path"]).read_bytes()
        scoped_path = (changes / item["scoped_path"]).resolve(strict=True)
        if not scoped_path.is_relative_to(count_scope.resolve()):
            raise ValueError("Count-only source lies outside its declared scope.")
        scoped = scoped_path.read_bytes()
        expected_files.add(scoped_path)
        if (sha256(original).hexdigest() != item["original_sha256"] or
                sha256(scoped).hexdigest() != item["scoped_sha256"]):
            raise ValueError(f"Count-only whole-file hash mismatch: {item['module']}")
        blob = sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
        if blob != item["original_blob"]:
            raise ValueError(f"Count-only original Git blob mismatch: {item['module']}")
        for chunk in item["retained_chunks"]:
            left = original[chunk["original_start"]:chunk["original_end"]]
            right = scoped[chunk["scoped_start"]:chunk["scoped_end"]]
            if left != right or sha256(left).hexdigest() != chunk["sha256"]:
                raise ValueError(f"A retained count proof byte range changed: {item['module']}")
        for edit in item["edits"]:
            left = original[edit["original_start"]:edit["original_end"]]
            right = scoped[edit["scoped_start"]:edit["scoped_end"]]
            if (sha256(left).hexdigest() != edit["removed_sha256"] or
                    sha256(right).hexdigest() != edit["replacement_sha256"]):
                raise ValueError(f"Count-only edit provenance mismatch: {item['module']}")
    if expected_files != {path.resolve() for path in count_scope.rglob("*.lean")}:
        raise ValueError("An unmanifested count-only source was added or a declared source is missing.")
    for item in manifest["inspected_unchanged_dependencies"]:
        if item["original_ref"] != SOURCE_COMMIT or digest(repo / item["original_path"]) != item["sha256"]:
            raise ValueError(f"An unchanged count dependency moved: {item['module']}")
    return manifest


class Audit:
    def __init__(self, options):
        self.repo = options.repo.resolve()
        self.changes = options.changes.resolve()
        self.evidence = options.evidence.resolve()
        self.objects = options.objects.resolve()
        self.evidence.mkdir(parents=True, exist_ok=True)
        self.objects.mkdir(parents=True, exist_ok=True)
        self.logs = self.evidence / "logs"
        self.logs.mkdir(exist_ok=True)
        self.owners = {}
        self.records = {}
        self.completed = []
        self.axioms = {}
        meminfo = Path("/proc/meminfo").read_text()
        total_kib = int(re.search(r"(?m)^MemTotal:\s+(\d+)\s+kB", meminfo).group(1))
        self.memory_mib = min(11000, max(1024, total_kib // 1024 - 2500))
        self.context = {"status": "initializing", "auditedCommit": SOURCE_COMMIT,
                        "auditBranchCommit": os.environ.get("GITHUB_SHA"),
                        "platform": "Linux", "freshRepoBuild": True,
                        "reusedProjectObjects": False, "memoryMiBPerProcess": self.memory_mib,
                        "runnerMemoryMiB": total_kib // 1024,
                        "compilerProcesses": 1}
        self.env = dict(os.environ)

    def command(self, args, label, *, timed=False, env=None):
        args = [str(x) for x in args]
        log = self.logs / f"{label}.log"
        print(f"{label}: {' '.join(args[:6])}", flush=True)
        if timed:
            args = ["/usr/bin/time", "-v", "-o", str(log.with_suffix(".resources.txt")), *args]
        with log.open("wb") as stream:
            result = subprocess.run(args, cwd=self.repo, env=env or self.env,
                                    stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            print(log.read_text(encoding="utf-8", errors="replace")[-12000:], flush=True)
            raise RuntimeError(f"{label} failed with exit {result.returncode}; raw log: {log.name}")
        return log

    def capture(self, args):
        return subprocess.check_output([str(x) for x in args], cwd=self.repo,
                                       env=self.env, encoding="utf-8").strip()

    def state(self, status):
        self.context["status"] = status
        self.context["completedStages"] = self.completed
        self.context["lastUpdateUnix"] = int(time.time())
        save(self.evidence / "manifest.json", self.context)
        save(self.evidence / "build-records.json", self.records)
        save(self.evidence / "axioms.json", self.axioms)

    def add(self, name, source, root, kind, args=()):
        source = source.resolve(strict=True)
        self.owners[name] = {"source": source, "root": root.resolve(),
                             "kind": kind, "args": list(args)}

    def setup(self):
        if self.capture(["git", "rev-parse", "HEAD"]) != SOURCE_COMMIT:
            raise ValueError("The proof-source checkout is not the audited commit.")
        for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            source = self.repo / name
            shutil.copyfile(source, self.evidence / name)
            self.context[name + "Sha256"] = digest(source)
        config = tomllib.loads((self.repo / "lakefile.toml").read_text())
        for lib in config["lean_lib"]:
            root = self.repo / lib.get("srcDir", ".")
            names = lib.get("roots", [lib["name"]]) + [
                n for n in lib.get("globs", []) if not n.endswith((".+", ".*"))]
            for name in dict.fromkeys(names):
                if name in self.owners:
                    raise ValueError(f"More than one stable owner for {name}")
                source = (root / Path(*name.split("."))).with_suffix(".lean")
                # Some unrelated libraries use materialized archive sources.
                # Resolve only a selected source; never build all libraries.
                self.owners[name] = {"source": source, "root": root,
                                     "kind": "registered", "args": lib.get("moreLeanArgs", [])}

        scope = self.repo / "verification/stable-weighted-dottie-scope"
        plan_file = scope / "plan.json"
        if digest(plan_file) != WEIGHTED_PLAN_SHA256:
            raise ValueError("Unexpected weighted-source plan.")
        plan = json.loads(plan_file.read_text())
        self.weighted_public_names = set(plan["publicInputs"])
        shutil.copyfile(plan_file, self.evidence / "weighted-plan.json")
        if len(plan["publicInputs"]) != 65:
            raise ValueError("The weighted plan no longer identifies its 65 public inputs.")
        for name, record in plan["publicInputs"].items():
            source = self.repo / record["source"]
            if digest(source) != record["sha256"] or imports(source) != record["imports"]:
                raise ValueError(f"Weighted public input changed: {name}")
            if self.owners[name]["source"].resolve() != source.resolve():
                raise ValueError(f"Weighted input has a different active owner: {name}")
        for record in plan["modules"]:
            source = scope / record["isolatedSource"]
            if digest(source) != record["stableSha256"] or imports(source) != record["imports"]:
                raise ValueError(f"Scoped weighted source changed: {record['module']}")
            if digest(self.repo / record["source"]) != record["upstreamSha256"]:
                raise ValueError("The archived weighted source no longer matches its provenance.")
            self.add(record["module"], source, scope / "source", "weighted-scoped")

        extension = self.changes / "verification/dottie-certificate-reinforcement"
        for name in NEW_MODULES:
            self.add(name, extension / "source" / f"{name}.lean", extension / "source", "new-adapter")
        # Count-only ports are deliberately preferred to their historical owner.
        # Their full provenance is retained as a separate artifact.
        count_scope = extension / "scoped-count31"
        if count_scope.is_dir():
            count_manifest = verify_count_provenance(self.repo, self.changes, count_scope)
            self.context["countOnlyScope"] = {
                "sourceCount": len(count_manifest["files"]),
                "provenanceSha256": digest(count_scope / "provenance.json"),
                "byteRangeVerification": "passed",
                "necessaryAnalyticSupplier": count_manifest["necessary_analytic_supplier"],
            }
            for source in sorted(count_scope.rglob("*.lean")):
                name = ".".join(source.relative_to(count_scope).with_suffix("").parts)
                self.add(name, source, count_scope, "count-only-scoped")
            shutil.copytree(count_scope, self.evidence / "scoped-count31")
        for file in extension.glob("*manifest*.json"):
            shutil.copyfile(file, self.evidence / file.name)
        shutil.copytree(extension / "source", self.evidence / "new-source")
        shutil.copytree(scope / "source", self.evidence / "weighted-source")
        self.context["scope"] = {
            "weighted": "65 pinned public inputs and the three published scoped modules",
            "lowHeight": "existing signed strip bound through 7/6 supplies sextic and quadratic certificates before the Hu/linked-RH stages",
            "height100": "existing full-strip local band, followed by new disk/certificate adapters",
            "finiteClass": "complete height31 class count supplies off-line zero and multiplicity identities before the linked quadratic-RH stage",
            "height31": "complete class-factor count plus the actual linked quadratic result",
            "certificate": "noncomputably selected finite rational data and a proof of the existing certificate predicate",
            "notComputed": "no explicit numerical coefficient table is evaluated by this audit",
            "excludedReverseDirection": "the global weighted-cover-to-RH equivalence tail is scoped away; the outer-strip nonvanishing supplier required by the finite height31 count remains in its dependency closure and is separately axiom-gated",
            "completion": "accepted.json exists only after all four finite-region/exclusion stages, the final entry point, exact axiom audits and independent replays succeed; stage-acceptance/*.json records only the separately completed stages",
        }
        self.state("fetching pinned dependency cache")
        self.command(["lake", "exe", "cache", "get", "Mathlib"], "Mathlib-cache")
        version = self.capture(["lean", "--version"])
        if "Lean (version 4.35.0, x86_64-unknown-linux-gnu," not in version or LEAN_COMMIT not in version:
            raise ValueError(f"Unexpected Lean toolchain: {version}")
        mathlib = self.capture(["git", "-C", self.repo / ".lake/packages/mathlib", "rev-parse", "HEAD"])
        if mathlib != MATHLIB_COMMIT:
            raise ValueError("Unexpected Mathlib checkout.")
        self.prefix = Path(self.capture(["lake", "env", "lean", "--print-prefix"]))
        self.lean = self.prefix / "bin/lean"
        search = self.capture(["lake", "env", "printenv", "LEAN_PATH"])
        self.env.update(LEAN_SYSROOT=str(self.prefix), LEAN_PATH=f"{self.objects}{os.pathsep}{search}")
        self.context.update(lean=version, mathlib=mathlib,
                            manifestPins=json.loads((self.repo / "lake-manifest.json").read_text()))
        self.state("ready to build common interface")

    def owner(self, name):
        if name in self.owners:
            entry = self.owners[name]
            if not entry["source"].is_file():
                raise ValueError(f"Selected registered source is absent: {name}: {entry['source']}")
            return entry
        if name.split(".", 1)[0] in EXTERNAL:
            return None
        # Only these two original source roots may supply otherwise unregistered
        # count ancestry. They never replace a registered stable/scoped owner.
        for relative in ("validation/dottie-score/dedekind-mixed-theta", "lean-ideal73"):
            root = self.repo / relative
            source = (root / Path(*name.split("."))).with_suffix(".lean")
            if source.is_file():
                self.add(name, source, root, "unregistered-count-input")
                return self.owners[name]
        # DirectAbelianScope uses Main from the exact root-manifest GRH package.
        # Build its source closure, not a receipt or a cached project object.
        grh = self.repo / ".lake/packages/GRH"
        if grh.is_dir():
            revision = self.capture(["git", "-C", grh, "rev-parse", "HEAD"])
            if revision != GRH_COMMIT:
                raise ValueError("Unexpected compact Dirichlet source revision.")
            package = grh / "grh-compact"
            package_config = package / "lakefile.toml"
            config = tomllib.loads(package_config.read_text(encoding="utf-8"))
            root = (package / config.get("srcDir", ".")).resolve()
            if not root.is_relative_to(package.resolve()):
                raise ValueError("The pinned GRH source directory escapes its package.")
            source = (root / Path(*name.split("."))).with_suffix(".lean")
            if source.is_file():
                args = [*config.get("moreLeanArgs", []),
                        *lean_option_flags(config.get("leanOptions", {}))]
                self.add(name, source, root, "pinned-GRH-source", args)
                self.context["GRH"] = GRH_COMMIT
                self.context["GRHSourceConfiguration"] = {
                    "path": str(package_config), "sha256": digest(package_config),
                    "srcDir": config.get("srcDir", "."),
                    "leanOptions": config.get("leanOptions", {}),
                    "moreLeanArgs": config.get("moreLeanArgs", []),
                    "effectivePackageArguments": args,
                }
                return self.owners[name]
        raise ValueError(f"No explicitly supported source owner for {name}; no proof/source substitution was attempted.")

    def prepare_hu(self):
        """Materialize the required generated owner with the existing pinned recipe.

        The original exported proof is replayed afresh; its old receipt is an
        authenticated input, not a substitute for this run's kernel checks.
        """
        control = self.repo / "verification/hu-native"
        checkpoint = self.objects.parent / "hu-original-proof.zip"
        receipt_zip = self.objects.parent / "hu-stable-proof-receipts.zip"
        if not checkpoint.is_file() or not receipt_zip.is_file():
            raise ValueError("The pinned Hu proof-provider ZIP inputs are unavailable; the completed height100 stage remains separate.")
        if digest(checkpoint) != HU_CHECKPOINT_SHA256 or digest(receipt_zip) != HU_RECEIPT_SHA256:
            raise ValueError("The downloaded Hu provider ZIP bytes do not match the authenticated inputs.")
        work = self.objects.parent / "reinforcement-hu-provider"
        if work.exists():
            raise ValueError("Hu provider preparation requires a fresh, absent work directory.")
        target = self.evidence / "hu-provider"
        target.mkdir()
        self.context["HuProviderResourcePolicy"] = {
            "originalRecipeUnchanged": True, "proofCompilerMemoryMiB": 13000,
            "requiredAvailableMemoryGiBBeforeProof": 13,
            "boundedByOverallWorkflowTimeout": True,
        }
        self.state("preparing the original Hu proof provider")
        try:
            self.command(["bash", control / "run-native-provider.sh", self.repo,
                          checkpoint, receipt_zip, work, "native-proof"],
                         "Hu-native-provider", timed=True)
        finally:
            # Retain the failed phase and raw evidence even when the bounded
            # overall run is interrupted inside the producer.
            for relative in ("phase.txt", "lean-version.txt", "interface.log", "transport.log",
                             "native-proof-receipt.json", "input/authenticated.json"):
                source = work / relative
                if source.is_file():
                    output = target / relative
                    output.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(source, output)
            if (work / "logs").is_dir():
                shutil.copytree(work / "logs", target / "logs")
        receipt = json.loads((work / "native-proof-receipt.json").read_text())
        theorem = "HeckeSevenEighths.heckeL_zeroFree"
        providers = ("HeckeStableChallenge", "HuTransportedProof", "HeckeSevenEighthsSolution")
        if (receipt.get("accepted") is not True or receipt["sourceExportSha256"] != HU_EXPORT_SHA256
                or receipt["stableLeanCommit"] != LEAN_COMMIT
                or receipt["stableMathlibCommit"] != MATHLIB_COMMIT
                or receipt["originalStableReceiptArtifact"] != 15843690701
                or receipt["originalTheorem"] != theorem
                or set(receipt["axiomReports"]) != {theorem}
                or set(receipt["axiomReports"][theorem]) != ALLOWED_AXIOMS):
            raise ValueError("The freshly generated Hu provider lacks the required accepted proof receipt.")
        for filename, expected in receipt["sourceSha256"].items():
            if Path(filename).name != filename or digest(control / filename) != expected:
                raise ValueError("Hu producer source identity changed during preparation.")
            source_out = target / "source" / filename
            source_out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(control / filename, source_out)
        for module in providers:
            replay = work / "logs" / f"{module}.replay.log"
            if (digest(replay) != receipt["namedReplayLogs"][module]
                    or f"KERNEL_REPLAY {module}" not in replay.read_text().splitlines()):
                raise ValueError(f"Missing fresh independent provider replay: {module}")
            objects = receipt["objects"][module]
            if f"{module}.olean" not in objects:
                raise ValueError(f"Provider object missing: {module}")
            for filename, expected in objects.items():
                if filename not in {f"{module}.olean", f"{module}.olean.private", f"{module}.olean.server"}:
                    raise ValueError("Unexpected provider object filename.")
                source = work / "objects" / filename
                if digest(source) != expected:
                    raise ValueError(f"Fresh provider object hash mismatch: {filename}")
                shutil.copyfile(source, self.objects / filename)
                output = self.evidence / "objects" / filename
                output.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, output)
            self.records[module] = {
                "kind": "freshly-kernel-replayed-Hu-provider",
                "sourceExportSha256": HU_EXPORT_SHA256,
                "producer": "verification/hu-native/run-native-provider.sh",
                "producerSha256": digest(control / "run-native-provider.sh"),
                "objects": objects, "replayLogSha256": digest(replay),
            }
        self.context["HuProvider"] = {
            "accepted": True, "generatedOwner": "HuTransportedProof",
            "freshProviderReceiptSha256": digest(work / "native-proof-receipt.json"),
            "originalExportSha256": HU_EXPORT_SHA256,
            "note": "native denotes original-proof transport; no native_decide trust exception is granted",
        }
        self.type_audit("HuProvider", ["HeckeSevenEighthsSolution"], [theorem])
        self.completed.append("HuProvider")
        self.state("passed fresh Hu provider preparation")
        self.accept_stage("HuProvider", ["HeckeSevenEighthsSolution"], providers)

    def closure(self, roots):
        planned, visiting = {}, set()
        def visit(name):
            if name in planned or name in self.records:
                return
            if name in visiting:
                raise ValueError(f"Import cycle at {name}")
            entry = self.owner(name)
            if entry is None:
                return
            visiting.add(name)
            for dep in imports(entry["source"]):
                visit(dep)
            visiting.remove(name)
            planned[name] = entry
        for root in roots:
            visit(root)
        return planned

    def compile(self, name, entry):
        obj = (self.objects / Path(*name.split("."))).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        flags = [arg for arg in entry["args"] if not re.match(r"^-[jM]\d+$", arg)]
        stack = [] if any(arg == "--tstack" or arg.startswith("--tstack=")
                          for arg in flags) else ["--tstack=65536"]
        args = [self.lean, *flags, "-j1", f"-M{self.memory_mib}", *stack]
        if entry["kind"] == "new-adapter":
            args.append("-DwarningAsError=true")
        args += [f"--root={entry['root']}", "-o", obj, entry["source"]]
        start = time.monotonic()
        self.command(args, f"build-{name}", timed=True)
        parts = [obj, Path(str(obj) + ".private"), Path(str(obj) + ".server")]
        record = {"source": str(entry["source"]), "sourceSha256": digest(entry["source"]),
                  "kind": entry["kind"], "imports": imports(entry["source"]),
                  "compilerArguments": [str(x) for x in args[1:]],
                  "seconds": time.monotonic() - start,
                  "objects": {str(p.relative_to(self.objects)): digest(p) for p in parts if p.is_file()}}
        if not obj.is_file():
            raise ValueError(f"Lean did not produce {obj}")
        self.records[name] = record
        if entry["kind"] in {"new-adapter", "weighted-scoped", "count-only-scoped"} or name in {
            "DedekindDiscriminant23Height100StripBand", "DedekindDiscriminant23ThirtyOneCount", "DirectAbelianScope"}:
            for part in parts:
                if part.is_file():
                    dest = self.evidence / "objects" / part.relative_to(self.objects)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(part, dest)
        self.state(f"compiled {name}")

    def type_audit(self, stage, modules, targets):
        audited_modules = NEW_MODULES if stage == "Complete" else modules
        exported = []
        for module in audited_modules:
            if module not in NEW_MODULES:
                continue
            text = self.owners[module]["source"].read_text(encoding="utf-8")
            names = re.findall(r"(?m)^(?:noncomputable )?(?:theorem|def|structure)\s+([A-Za-z0-9_'.]+)", text)
            exported.extend("FieldTarget." + name for name in names)
        targets = tuple(dict.fromkeys([*targets, *exported]))
        self.context.setdefault("auditedDeclarations", {})[stage] = list(targets)
        source = self.evidence / f"{stage}TypesAndAxioms.lean"
        definitions = (
            "FieldTarget.IsDottieCompletedWeightedSampleCertificate",
            "FieldTarget.HasDottieCompletedWeightedSamples",
            "FieldTarget.HasDottieCompletedWeightedSamplesToSevenEighths",
            "FieldTarget.DottieRationalWeightedCertificate",
        ) if stage in {"Common", "Complete"} else ()
        source.write_text("\n".join(f"import {m}" for m in modules) + "\n\n" +
                          "\n".join(f"#check @{n}\n#print axioms {n}" for n in targets) + "\n" +
                          "\n".join(f"#print {n}" for n in definitions) + "\n",
                          encoding="utf-8")
        log = self.command([self.lean, "-j1", f"-M{self.memory_mib}", "--tstack=65536", source],
                           f"{stage}-types-and-axioms", timed=True)
        rows = REPORT.findall(log.read_text(encoding="utf-8"))
        parsed = {name: [x.strip() for x in value.split(",") if x.strip()] for name, value in rows}
        if len(rows) != len(targets) or set(parsed) != set(targets):
            raise ValueError(f"{stage}: not exactly one axiom report for each requested declaration")
        for name, actual in parsed.items():
            if set(actual) - ALLOWED_AXIOMS:
                raise ValueError(f"{name} depends on additional axioms: {actual}")
        self.axioms.update(parsed)

    def replay(self, module):
        obj = (self.objects / Path(*module.split("."))).with_suffix(".olean")
        driver = self.repo / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
        env = dict(self.env, ERH_BATCH_MODULE=module, ERH_BATCH_OLEAN=str(obj))
        log = self.command([self.lean, "-j1", f"-M{self.memory_mib}", "--tstack=65536", driver],
                           f"replay-{module}", timed=True, env=env)
        if f"KERNEL_REPLAY {module}" not in log.read_text().splitlines():
            raise ValueError(f"Independent exact-object replay marker missing for {module}")
        self.records[module]["replayLogSha256"] = digest(log)

    def accept_stage(self, name, roots, replay_roots):
        """Keep an immutable receipt for a stage even if a later stage fails."""
        targets = self.context["auditedDeclarations"][name]
        save(self.evidence / "stage-acceptance" / f"{name}.json", {
            "accepted": True, "stage": name, "roots": list(roots),
            "auditedCommit": SOURCE_COMMIT,
            "auditBranchCommit": self.context["auditBranchCommit"],
            "lean": self.context["lean"], "mathlib": self.context["mathlib"],
            "axioms": {target: self.axioms[target] for target in targets},
            "independentReplay": {
                module: {"objects": self.records[module]["objects"],
                         "replayLogSha256": self.records[module]["replayLogSha256"]}
                for module in replay_roots},
            "compiledInputsAtStage": self.records,
            "wholeRunAcceptance": "Separate: accepted.json is written only after every stage succeeds.",
        })

    def stage(self, name, roots, targets, replay_roots):
        self.state(f"planning {name}")
        planned = self.closure(roots)
        save(self.evidence / f"{name}-plan.json", {
            module: {"source": str(entry["source"]), "kind": entry["kind"],
                     "sourceSha256": digest(entry["source"]), "imports": imports(entry["source"])}
            for module, entry in planned.items()})
        print(f"{name}: {len(planned)} not-yet-built source modules", flush=True)
        for module, entry in planned.items():
            self.compile(module, entry)
        self.type_audit(name, roots, targets)
        for module in replay_roots:
            self.replay(module)
        self.completed.append(name)
        self.state(f"passed {name}")
        self.accept_stage(name, roots, replay_roots)

    def run(self):
        self.setup()
        self.stage("Common", ["WeightedDottieForwardAudit", "DottieReinforcementCore"], BASE_TARGETS,
                   ["DottieReinforcementCore", "WeightedDottieForwardAudit"])
        if not self.weighted_public_names <= self.records.keys():
            raise ValueError("The common build did not compile all 65 weighted public inputs.")
        self.stage("LowHeight", ["DottieLowHeightReinforcement"], LOW_HEIGHT_TARGETS,
                   ["DottieLowHeightReinforcement"])
        self.stage("Height100", ["DottieHeight100Reinforcement"], HEIGHT100_TARGETS,
                   ["DottieHeight100Reinforcement"])
        self.prepare_hu()
        self.stage("FiniteClass", ["Discriminant23FiniteClassExclusion"], FINITE_CLASS_TARGETS,
                   ["Discriminant23FiniteClassExclusion"])
        self.stage("Height31", ["DottieHeight31Reinforcement"], HEIGHT31_TARGETS,
                   ["DottieHeight31Reinforcement"])
        self.stage("Complete", ["DottieCertificateReinforcement", "WeightedDottieForwardAudit"],
                   BASE_TARGETS + LOW_HEIGHT_TARGETS + HEIGHT100_TARGETS + FINITE_CLASS_TARGETS + HEIGHT31_TARGETS,
                   ["DottieCertificateReinforcement"])
        self.command(["git", "diff", "--exit-code", "--", "lean-toolchain", "lake-manifest.json", "lakefile.toml"],
                     "fixed-config-unchanged")
        self.state("accepted")
        save(self.evidence / "accepted.json", {**self.context, "axioms": self.axioms,
                                               "modules": self.records})


if __name__ == "__main__":
    def interrupted(signum, frame):
        raise TimeoutError("The bounded GitHub verification time was exhausted.")
    signal.signal(signal.SIGTERM, interrupted)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("repo", "changes", "evidence", "objects"):
        parser.add_argument("--" + option, type=Path, required=True)
    audit = Audit(parser.parse_args())
    try:
        audit.run()
    except BaseException as error:
        audit.context["error"] = str(error)
        audit.state("incomplete")
        (audit.evidence / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
