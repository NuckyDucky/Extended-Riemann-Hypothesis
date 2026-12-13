"""Fresh original Dottie stages with same-campaign Hu and Axiom providers.

The protected Audit compile/stage/type/replay methods are used without edits.
Only setup, source ownership, import parsing and provider consumption are new.
All theorem sources remain pinned; the sole upstream port adds one explicit
import to recover an original transitive export without changing a proof byte.
"""
from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import importlib.util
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


HERE = Path(__file__).resolve().parent
SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
UPSTREAM_COMMIT = "09afbb4ce6570c1615d58509dc197fc9f0956b7d"
UPSTREAM_REPOSITORY = "https://github.com/AxiomMath/DedekindZetaZeroFree.git"
HU_FAMILIES = ("HeckeStableChallenge", "HuTransportedCandidate",
               "HuDifferentiabilityCompatibility", "HeckeSevenEighthsSolution")
AXIOM_FAMILIES = ("AxiomDedekindStableChallenge", "AxiomDedekindTransportedCandidate",
                  "AxiomDifferentiabilityCompatibility",
                  "DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing",
                  "DedekindZetaZeroFree.Main")
CONTINUATION = "DedekindZetaZeroFree.LFunctions.Dedekind.ContinuationUniqueness"
HOLOMORPHIC_FACTORS = "DedekindZetaZeroFree.Nonvanishing.Descent.HolomorphicFactors"
STAGES = ("Common", "LowHeight", "Height100", "FiniteHeightBridge", "HuProvider",
          "AxiomProvider", "OriginalContinuation", "FiniteClass", "Height31", "Complete",
          "Height31BridgeIntegration")
BRIDGE_TARGETS = tuple("FieldTarget." + name for name in (
    "DottieFiniteHeightInput", "DottieFiniteHeightInput.ofCount", "DottieFiniteHeightInput.restrict",
    "DottieFiniteHeightInput.field_nonzero", "DottieFiniteHeightInput.zero_iff_base_off_line",
    "DottieFiniteHeightInput.fieldCertificate", "DottieFiniteHeightInput.baseCertificate",
    "DottieFiniteHeightInput.fieldCertificate_valid", "DottieFiniteHeightInput.weighted_samples",
    "DottieFiniteHeightInput.nonzero_via_weighted_samples"))
INTEGRATION_TARGETS = tuple("FieldTarget." + name for name in (
    "discriminant23Height31InputViaCompleteCounts", "discriminant23_height31_nonzero_via_count_bridge",
    "discriminant23_height31_weighted_samples_via_count_bridge"))
CONTINUATION_TARGETS = tuple("DedekindZetaZeroFree." + name for name in (
    "holomorphic_eqOn_of_open_agreement", "puncturedPlane_isPreconnected", "continuation_unique_off_one"))
EXTERNAL = {"Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Init", "Std", "LeanChecker"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    h = sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read(path):
    def unique(items):
        value = {}
        for key, item in items:
            require(key not in value, "Duplicate JSON key: " + key)
            value[key] = item
        return value
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n")
    temporary.replace(path)


def checked(root, relative):
    root, relative = Path(root), Path(relative)
    require(root.is_dir() and not root.is_symlink(), "Unsafe source/evidence root.")
    require(relative.parts and not relative.is_absolute() and ".." not in relative.parts,
            "Unsafe relative source/evidence path.")
    path = root / relative
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root.resolve()),
            "Missing or unsafe source/evidence: " + str(relative))
    for parent in path.parents:
        if parent == root:
            break
        require(not parent.is_symlink(), "Symlinked source/evidence parent.")
    return path


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def capture(arguments, cwd=None):
    return subprocess.check_output(list(map(str, arguments)), cwd=cwd, text=True).strip()


def imports_text(text):
    """Read actual Lean imports, excluding nested comments and string contents."""
    cleaned, depth, quoted, i = [], 0, False, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                cleaned.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                cleaned.append("  ")
                i += 2
            else:
                cleaned.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            if text[i] == "\\" and i + 1 < len(text):
                cleaned.append("  ")
                i += 2
            else:
                quoted = text[i] != '"'
                cleaned.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            cleaned.append("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            quoted = True
            cleaned.append(" ")
            i += 1
        else:
            cleaned.append(text[i])
            i += 1
    require(depth == 0 and not quoted, "Unclosed Lean source comment or string.")
    result = []
    for line in IMPORT.findall("".join(cleaned)):
        names = line.split()
        if names and names[0] == "all":
            names = names[1:]
        require(names and all(MODULE.fullmatch(name) for name in names), "Unrecognized Lean import syntax.")
        result.extend(names)
    return result


def imports(path):
    return imports_text(Path(path).read_text(encoding="utf-8-sig"))


def option_flags(options, prefix=""):
    result = []
    for key, value in options.items():
        name = prefix + "." + key if prefix else key
        if isinstance(value, dict):
            result.extend(option_flags(value, name))
        else:
            require(isinstance(value, (bool, int, float, str)), "Unsupported Lean option value.")
            result.append("-D" + name + "=" + (str(value).lower() if isinstance(value, bool) else str(value)))
    return result


def verify_protected_sources(changes, fixed):
    for relative, expected in {**fixed["protectedControlGitBlobs"], **fixed["bridgeSourceGitBlobs"]}.items():
        require(blob(checked(changes, relative).read_bytes()) == expected, "Protected Dottie source changed: " + relative)
    driver = checked(changes, "verification/dottie-certificate-reinforcement/run_audit.py")
    require(digest(driver) == fixed["baseDriverSha256"], "Protected Dottie audit driver changed.")
    expected_lean = {name for name in fixed["protectedControlGitBlobs"] if name.endswith(".lean")}
    actual = {path.relative_to(changes).as_posix() for folder in ("source", "scoped-count31")
              for path in (changes / "verification/dottie-certificate-reinforcement" / folder).rglob("*.lean")}
    require(actual == expected_lean, "A Dottie theorem or scoped count source was added or removed.")
    return driver


def import_only_port(original, fixed):
    """Insert the actual original source owner, preserving every original byte."""
    policy = fixed["importOnlyPort"]
    require(blob(original) == policy["originalGitBlob"], "Original HolomorphicFactors source changed.")
    anchor = b"public import DedekindZetaZeroFree.Main\n"
    require(original.count(anchor) == 1, "Expected original Main import is missing or ambiguous.")
    insertion = ("public import " + policy["addedPublicImport"] + "\n").encode()
    offset = original.index(anchor) + len(anchor)
    ported = original[:offset] + insertion + original[offset:]
    require(ported[:offset] + ported[offset + len(insertion):] == original,
            "An import-only port changed original proof or statement bytes.")
    return ported, {"module": policy["module"], "originalGitBlob": blob(original),
                    "originalSha256": sha256(original).hexdigest(), "portedSha256": sha256(ported).hexdigest(),
                    "insertedAtByte": offset, "insertedBytes": insertion.decode(),
                    "unchangedPrefixSha256": sha256(original[:offset]).hexdigest(),
                    "unchangedSuffixSha256": sha256(original[offset:]).hexdigest(),
                    "proofAndStatementBytesChanged": False}


class SourceTree:
    def __init__(self, root, pin):
        root = Path(root)
        require(root.is_dir() and not root.is_symlink(), "Unsafe pinned source tree.")
        self.root, self.pin = root.resolve(), pin
        require(capture(["git", "rev-parse", "HEAD"], self.root) == pin, "Wrong pinned source checkout.")
        raw = subprocess.check_output(["git", "ls-tree", "-rz", "--full-tree", pin], cwd=self.root)
        self.files = {}
        for line in raw.split(b"\0"):
            if line:
                header, path = line.split(b"\t", 1)
                mode, kind, identity = header.split()
                if kind == b"blob":
                    self.files[path.decode()] = (mode.decode(), identity.decode())

    def verify(self, source):
        relative = Path(source).relative_to(self.root).as_posix()
        path = checked(self.root, relative)
        data = path.read_bytes()
        expected = self.files.get(relative)
        require(expected is not None and expected[0] in {"100644", "100755"} and blob(data) == expected[1],
                "Selected source differs from pinned Git tree: " + relative)
        return {"commit": self.pin, "path": relative, "gitBlob": expected[1], "sha256": sha256(data).hexdigest()}


def checked_object_family(directory, module):
    require(MODULE.fullmatch(module) is not None, "Invalid object module name.")
    relative = Path(*module.split(".")).with_suffix(".olean")
    base = checked(directory, relative)
    allowed = {str(relative) + suffix for suffix in ("", ".private", ".server")}
    actual = {path.relative_to(directory).as_posix() for path in base.parent.glob(base.name + "*")}
    require(actual <= allowed, "Unexpected provider sidecar.")
    return {name: digest(checked(directory, name)) for name in sorted(actual)}


def stage_provider_objects(source, destination, families, records, kind, receipt_digest):
    require(set(families) in (set(HU_FAMILIES), set(AXIOM_FAMILIES)), "Wrong provider family set.")
    actual_files = {path.relative_to(source).as_posix() for path in source.rglob("*") if path.is_file() or path.is_symlink()}
    expected_files = {name for family in families.values() for name in family}
    require(actual_files == expected_files, "Extra or missing provider objects or sidecars.")
    staged = {}
    for module, expected in families.items():
        actual = checked_object_family(source, module)
        expected = {name: value["sha256"] if isinstance(value, dict) else value for name, value in expected.items()}
        require(actual == expected and module not in records, "Provider object hash or staged module collision.")
        for name in actual:
            target = destination / name
            require(not target.exists() and not target.is_symlink(), "Refusing a staged provider object collision.")
        staged[module] = actual
    for module, actual in staged.items():
        for name in actual:
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(checked(source, name), target)
        records[module] = {"kind": kind, "objects": actual, "providerReceiptSha256": receipt_digest,
                           "sourceBuiltAndReplayedInCurrentCampaign": True}
    return staged


def inventory_objects(directory, records):
    expected = {name: value for record in records.values() for name, value in record["objects"].items()}
    actual = {path.relative_to(directory).as_posix(): digest(path) for path in directory.rglob("*") if path.is_file()}
    require(all(not path.is_symlink() for path in directory.rglob("*")), "Symlinked final proof object.")
    require(actual == expected, "Compiled object inventory is incomplete or changed.")
    return actual


def file_manifest(root, excluded=()):
    require(root.is_dir() and not root.is_symlink(), "Unsafe Dottie artifact root.")
    files = sorted(root.rglob("*"))
    require(all(not path.is_symlink() and (path.is_file() or path.is_dir()) for path in files),
            "Unsafe Dottie artifact member.")
    return {path.relative_to(root).as_posix(): {"sha256": digest(path), "bytes": path.stat().st_size}
            for path in files if path.is_file() and path.relative_to(root).as_posix() not in excluded}


def validate_final(receipt):
    require(receipt.get("schema") == "erh-dottie-full-rebuild-v1" and receipt.get("accepted") is True,
            "Dottie receipt is not a completed fresh acceptance.")
    require(receipt.get("completedStages") == list(STAGES), "An original or bridge stage was omitted or reordered.")
    require(set(receipt.get("stageReceiptSha256", {})) == set(STAGES), "Missing or extra Dottie stage acceptance.")
    require(receipt.get("previousCompiledProjectObjectsUsed") is False and receipt.get("dependencyCacheUsed") is False
            and receipt.get("sourceStatementsAndProofsPreserved") is True
            and receipt.get("originalAuditMethodsUnchanged") is True,
            "Dottie freshness/source gates changed.")
    require(receipt.get("huFamilies") == list(HU_FAMILIES)
            and receipt.get("axiomFamilies") == list(AXIOM_FAMILIES), "Wrong native provider family sets.")
    require(receipt.get("finiteBridgeTargetCount") == 10 and receipt.get("height31BridgeTargetCount") == 3,
            "The PR186 bridge targets were narrowed.")
    require(receipt.get("sourceCommit") == SOURCE_COMMIT and receipt.get("upstreamCommit") == UPSTREAM_COMMIT,
            "Dottie original source pins changed.")
    require(all(set(axioms) <= STANDARD for axioms in receipt["axioms"].values()), "Additional Dottie axiom.")


def stage_specifications(base):
    return {
        "Common": (["WeightedDottieForwardAudit", "DottieReinforcementCore"], base.BASE_TARGETS,
                   ["DottieReinforcementCore", "WeightedDottieForwardAudit"]),
        "LowHeight": (["DottieLowHeightReinforcement"], base.LOW_HEIGHT_TARGETS, ["DottieLowHeightReinforcement"]),
        "Height100": (["DottieHeight100Reinforcement"], base.HEIGHT100_TARGETS, ["DottieHeight100Reinforcement"]),
        "FiniteHeightBridge": (["DottieFiniteHeightBridge"], BRIDGE_TARGETS, ["DottieFiniteHeightBridge"]),
        "HuProvider": ([HU_FAMILIES[-1]], ["HeckeSevenEighths.heckeL_zeroFree"], list(HU_FAMILIES)),
        "AxiomProvider": (list(AXIOM_FAMILIES[-2:]), ["DedekindZetaZeroFree.dedekindZeta_ne_zero",
                         "DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero"], list(AXIOM_FAMILIES[-2:])),
        "OriginalContinuation": ([CONTINUATION], CONTINUATION_TARGETS, [CONTINUATION]),
        "FiniteClass": (["Discriminant23FiniteClassExclusion"], base.FINITE_CLASS_TARGETS, ["Discriminant23FiniteClassExclusion"]),
        "Height31": (["DottieHeight31Reinforcement"], base.HEIGHT31_TARGETS, ["DottieHeight31Reinforcement"]),
        "Complete": (["DottieCertificateReinforcement", "WeightedDottieForwardAudit"],
                     base.BASE_TARGETS + base.LOW_HEIGHT_TARGETS + base.HEIGHT100_TARGETS + base.FINITE_CLASS_TARGETS + base.HEIGHT31_TARGETS,
                     ["DottieCertificateReinforcement"]),
        "Height31BridgeIntegration": (["DottieHeight31BridgeIntegration"], INTEGRATION_TARGETS, ["DottieHeight31BridgeIntegration"]),
    }


def verify_fresh_bundle(directory, expected_sha256, current, provider_digests, *, _receipt_name="fresh-dottie-receipt.json"):
    """Verify the full Dottie artifact after verifying the current foundation."""
    directory = Path(directory)
    require(_receipt_name in {"fresh-dottie-receipt.json", "fresh-dottie-receipt.pending.json"}, "Unexpected Dottie receipt name.")
    receipt_path = checked(directory, _receipt_name)
    require(digest(receipt_path) == expected_sha256, "Dottie receipt differs from the producing job digest.")
    receipt = read(receipt_path)
    validate_final(receipt)
    require(all(receipt.get(key) == current.get(key) for key in ("runId", "runAttempt", "workflowSha", "sourceCommit"))
            and receipt.get("foundationReceiptSha256") == current.get("receiptSha256"),
            "Dottie acceptance belongs to another campaign or foundation.")
    require(provider_digests == {"hu": receipt["huProviderReceiptSha256"], "axiom": receipt["axiomProviderReceiptSha256"]},
            "Dottie used different native provider outputs.")
    manifest = checked(directory, "payload-manifest.json")
    require(digest(manifest) == receipt["payloadManifestSha256"], "Dottie payload manifest changed.")
    actual = file_manifest(directory, {_receipt_name, "payload-manifest.json"})
    require(actual == read(manifest), "Dottie artifact file set, bytes or sizes changed.")
    records = read(checked(directory, "evidence/build-records.json"))
    require(len(records) == receipt["objectModuleCount"], "Dottie object-module census changed.")
    object_manifest = checked(directory, "object-manifest.json")
    require(digest(object_manifest) == receipt["objectManifestSha256"]
            and inventory_objects(directory / "objects", records) == read(object_manifest), "Final Dottie objects changed.")
    sources = checked(directory, "evidence/fresh-source-manifest.json")
    require(digest(sources) == receipt["sourceManifestSha256"], "Dottie source manifest changed.")
    sources = read(sources)
    require(len(sources) == receipt["sourceModuleCount"], "Dottie source-module census changed.")
    for module, record in sources.items():
        source = checked(directory / "evidence/selected-source", Path(*module.split(".")).with_suffix(".lean"))
        require(digest(source) == record["sourceSha256"] and imports(source) == record["imports"],
                "Selected Dottie source or actual imports changed.")
    context = read(checked(directory, "evidence/manifest.json"))
    require(context["status"] == "accepted" and context["completedStages"] == list(STAGES), "Dottie context is incomplete.")
    require(read(checked(directory, "evidence/axioms.json")) == receipt["axioms"], "Dottie axiom record changed.")
    fixed = read(HERE / "source-pins.json")
    base_path = verify_protected_sources(HERE.parents[1], fixed)
    require(receipt["protectedBaseDriverSha256"] == digest(base_path), "Protected original audit source changed.")
    base = load("dottie_full_receipt_original_audit", base_path)
    specifications = stage_specifications(base)
    for name in STAGES:
        path = checked(directory, "evidence/stage-acceptance/" + name + ".json")
        require(digest(path) == receipt["stageReceiptSha256"][name], "Immutable Dottie stage receipt changed: " + name)
        stage = read(path)
        roots, target_list, replay_roots = specifications[name]
        audited_modules = base.NEW_MODULES if name == "Complete" else roots
        targets = set(target_list)
        for module in audited_modules:
            if module in base.NEW_MODULES:
                source = checked(directory / "evidence/selected-source", module + ".lean").read_text()
                targets.update("FieldTarget." + item for item in re.findall(
                    r"(?m)^(?:noncomputable )?(?:theorem|def|structure)\s+([A-Za-z0-9_'.]+)", source))
        require(stage.get("accepted") is True and stage.get("stage") == name
                and stage.get("auditedCommit") == SOURCE_COMMIT and stage.get("auditBranchCommit") == current["workflowSha"]
                and stage.get("roots") == roots and set(stage["independentReplay"]) == set(replay_roots)
                and set(stage["axioms"]) == set(context["auditedDeclarations"][name]) == targets
                and stage["axioms"] == {target: receipt["axioms"][target] for target in stage["axioms"]},
                "Dottie stage identity, targets or axioms changed: " + name)
        require(stage["independentReplay"], "A Dottie stage omitted every independent root replay.")
        for module, replay in stage["independentReplay"].items():
            require(replay["objects"] == records[module]["objects"], "Replayed Dottie objects changed: " + module)
            candidates = [directory / "evidence/logs" / ("replay-" + module + ".log"),
                          directory / "evidence/current-provider-replays" / (module + ".log")]
            matching = [path for path in candidates if path.is_file() and digest(path) == replay["replayLogSha256"]]
            require(matching and all(path.read_text().splitlines().count("KERNEL_REPLAY " + module) == 1 for path in matching),
                    "Exact Dottie root replay evidence is missing or changed: " + module)
    commands = read(checked(directory, "evidence/commands.json"))
    require(commands and all(row.get("exitCode") == 0 and row.get("timedOut") is False for row in commands.values()),
            "A failed or unfinished Dottie command was labeled accepted.")
    for label, row in commands.items():
        require(digest(checked(directory, "evidence/logs/" + label + ".log")) == row["logSha256"], "Dottie command log changed.")
    return receipt


def create_audit_class(base):
    class FreshAudit(base.Audit):
        def command(self, arguments, label, *, timed=False, env=None):
            arguments = list(map(str, arguments))
            log = self.logs / (label + ".log")
            actual = arguments
            if timed:
                actual = ["/usr/bin/time", "-v", "-o", str(log.with_suffix(".resources.txt")), *arguments]
            started, expired = time.monotonic(), False
            print(label, flush=True)
            with log.open("xb") as stream:
                process = subprocess.Popen(actual, cwd=self.repo, env=env or self.env, stdout=stream,
                                           stderr=subprocess.STDOUT, start_new_session=True)
                try:
                    while process.poll() is None:
                        remaining = self.deadline - time.monotonic()
                        if remaining <= 0:
                            expired = True
                            raise TimeoutError("Dottie full fresh build budget exhausted at " + label)
                        try:
                            process.wait(timeout=min(30, remaining))
                        except subprocess.TimeoutExpired:
                            print(f"{label}: running {int(time.monotonic()-started)}s; {log.stat().st_size} log bytes", flush=True)
                finally:
                    if process.poll() is None:
                        os.killpg(process.pid, signal.SIGTERM)
                        try:
                            process.wait(timeout=15)
                        except subprocess.TimeoutExpired:
                            os.killpg(process.pid, signal.SIGKILL)
                            process.wait()
                    self.executions[label] = {"arguments": arguments, "exitCode": process.returncode,
                                              "timedOut": expired, "seconds": time.monotonic()-started,
                                              "logSha256": digest(log)}
                    save(self.evidence / "commands.json", self.executions)
            if process.returncode:
                print(log.read_text(errors="replace")[-16000:], flush=True)
                raise RuntimeError(label + " failed with exit " + str(process.returncode))
            return log

        def source_record(self, name, entry):
            source = entry["source"]
            if name in self.port_records:
                provenance = self.port_records[name]
                require(digest(source) == provenance["portedSha256"], "The import-only port changed after materialization.")
            else:
                trees = [tree for tree in self.source_trees if source.is_relative_to(tree.root)]
                require(trees, "Selected source is outside authenticated source trees: " + str(source))
                tree = max(trees, key=lambda item: len(item.root.parts))
                provenance = tree.verify(source)
            record = {"module": name, "kind": entry["kind"], "imports": imports(source),
                      "semanticArguments": entry["args"], "sourceSha256": digest(source),
                      "sourceRoot": str(entry["root"]), "provenance": provenance}
            if name in self.sources:
                require(self.sources[name] == record, "Source owner or proof bytes changed during Dottie build.")
            else:
                self.sources[name] = record
                target = self.evidence / "selected-source" / Path(*name.split(".")).with_suffix(".lean")
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
                save(self.evidence / "fresh-source-manifest.json", self.sources)
            return entry

        def setup(self):
            require(capture(["git", "rev-parse", "HEAD"], self.repo) == SOURCE_COMMIT,
                    "Dottie source checkout is not the original audited commit.")
            config = tomllib.loads((self.repo / "lakefile.toml").read_text())
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
                shutil.copyfile(self.repo / name, self.evidence / name)
                self.context[name + "Sha256"] = digest(self.repo / name)
            for library in config["lean_lib"]:
                root = self.repo / library.get("srcDir", ".")
                names = library.get("roots", [library["name"]]) + [
                    name for name in library.get("globs", []) if not name.endswith((".+", ".*"))]
                for name in dict.fromkeys(names):
                    require(name not in self.owners, "Duplicate registered Dottie owner: " + name)
                    self.owners[name] = {"source": (root / Path(*name.split("."))).with_suffix(".lean"),
                                         "root": root, "kind": "registered", "args": library.get("moreLeanArgs", [])}
            scope = self.repo / "verification/stable-weighted-dottie-scope"
            plan = read(scope / "plan.json")
            require(digest(scope / "plan.json") == base.WEIGHTED_PLAN_SHA256 and len(plan["publicInputs"]) == 65,
                    "The original weighted scope changed.")
            self.weighted_public_names = set(plan["publicInputs"])
            shutil.copyfile(scope / "plan.json", self.evidence / "weighted-plan.json")
            for name, record in plan["publicInputs"].items():
                source = self.repo / record["source"]
                require(digest(source) == record["sha256"] and imports(source) == record["imports"]
                        and self.owners[name]["source"].resolve() == source.resolve(), "Weighted public source changed: " + name)
            for record in plan["modules"]:
                source = scope / record["isolatedSource"]
                require(digest(source) == record["stableSha256"] and imports(source) == record["imports"]
                        and digest(self.repo / record["source"]) == record["upstreamSha256"], "Weighted scoped proof changed.")
                self.add(record["module"], source, scope / "source", "weighted-scoped")
            extension = self.changes / "verification/dottie-certificate-reinforcement"
            for name in base.NEW_MODULES:
                self.add(name, extension / "source" / (name + ".lean"), extension / "source", "new-adapter")
            count_scope = extension / "scoped-count31"
            count_manifest = base.verify_count_provenance(self.repo, self.changes, count_scope)
            require(len(count_manifest["files"]) == 9, "The original nine scoped count sources changed.")
            for source in sorted(count_scope.rglob("*.lean")):
                name = ".".join(source.relative_to(count_scope).with_suffix("").parts)
                self.add(name, source, count_scope, "count-only-scoped")
            for name in ("DottieFiniteHeightBridge", "DottieHeight31BridgeIntegration"):
                root = self.changes / "verification/dottie-finite-height-bridge/source"
                self.add(name, root / (name + ".lean"), root, "new-adapter")
            shutil.copytree(count_scope, self.evidence / "scoped-count31")
            shutil.copytree(extension / "source", self.evidence / "new-source")
            shutil.copytree(scope / "source", self.evidence / "weighted-source")
            self.prefix, self.lean = Path(self.foundation["leanPrefix"]), Path(self.foundation["leanPrefix"]) / "bin/lean"
            self.env.update(LEAN_SYSROOT=str(self.prefix), LEAN_PATH=str(self.objects) + os.pathsep + self.foundation["leanPath"],
                            LEAN_NUM_THREADS="1")
            self.context.update(lean=self.foundation["leanVersion"], mathlib=self.foundation["mathlibCommit"],
                                manifestPins=read(self.repo / "lake-manifest.json"),
                                foundationReceiptSha256=self.foundation["receiptSha256"],
                                currentCampaign={key: self.foundation[key] for key in ("runId", "runAttempt", "workflowSha")},
                                sameCampaignProviderObjects=True, previousCompiledProjectObjectsUsed=False,
                                dependencyCacheUsed=False, originalAuditMethodsUnchanged=True,
                                countOnlyScope={"sourceCount": 9, "provenanceSha256": digest(count_scope / "provenance.json"),
                                                "byteRangeVerification": "passed", "necessaryAnalyticSupplier": count_manifest["necessary_analytic_supplier"]},
                                scope={"stages": list(STAGES), "weightedPublicInputs": 65, "weightedScopedModules": len(plan["modules"]),
                                       "originalCompleteHeight31CensusRequired": True, "originalLinkedQuadraticResultRequired": True,
                                       "explicitNumericalCoefficientTableComputed": False,
                                       "conditionalBridgeAndActualHeight31IntegrationRequired": True})
            self.state("ready for full fresh original stages")

        def owner(self, name):
            require(MODULE.fullmatch(name) is not None, "Invalid source module name: " + name)
            if name in self.owners:
                return self.source_record(name, self.owners[name])
            if name.split(".", 1)[0] in EXTERNAL:
                relative = Path(*name.split(".")).with_suffix(".olean")
                matches = [Path(root) / relative for root in self.foundation["leanPath"].split(os.pathsep)
                           if (Path(root) / relative).is_file()]
                require(len(matches) == 1, "Fresh native dependency owner missing or ambiguous: " + name)
                return None
            for relative in ("validation/dottie-score/dedekind-mixed-theta", "lean-ideal73"):
                root = self.repo / relative
                source = (root / Path(*name.split("."))).with_suffix(".lean")
                if source.is_file():
                    self.add(name, source, root, "unregistered-count-input")
                    return self.source_record(name, self.owners[name])
            grh = self.repo / ".lake/packages/GRH/grh-compact"
            config = tomllib.loads((grh / "lakefile.toml").read_text())
            root = (grh / config.get("srcDir", ".")).resolve()
            require(root.is_relative_to(grh), "GRH source directory escapes its pinned package.")
            source = (root / Path(*name.split("."))).with_suffix(".lean")
            if source.is_file():
                self.add(name, source, root, "pinned-GRH-source", [*config.get("moreLeanArgs", []), *option_flags(config.get("leanOptions", {}))])
                return self.source_record(name, self.owners[name])
            prefix = name.split(".", 1)[0]
            if prefix == "DedekindZetaZeroFree":
                root, config = self.upstream, self.upstream_config
            elif prefix in {"ClassFieldTheory", "ValuedFieldTheory", "GaloisCohomology", "ProCGroups"}:
                root, config = self.upstream / "vendor/class-field-theory/Lean4", self.cft_config
            else:
                raise ValueError("No pinned original source owner for " + name)
            source = (root / Path(*name.split("."))).with_suffix(".lean")
            args = [*config.get("moreLeanArgs", []), *option_flags(config.get("leanOptions", {}))]
            for library in config.get("lean_lib", []):
                if library["name"].split(".", 1)[0] == prefix:
                    args.extend(library.get("moreLeanArgs", []))
                    args.extend(option_flags(library.get("leanOptions", {})))
            self.upstream_tree.verify(source)
            if name == CONTINUATION:
                require(blob(source.read_bytes()) == self.fixed["importOnlyPort"]["supportOriginalGitBlob"],
                        "Original continuation-uniqueness owner changed.")
            if name == HOLOMORPHIC_FACTORS:
                original = source.read_bytes()
                data, provenance = import_only_port(original, self.fixed)
                root = self.evidence / "source-import-port"
                source = (root / Path(*name.split("."))).with_suffix(".lean")
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(data)
                self.port_records[name] = provenance
                save(self.evidence / "import-only-provenance.json", self.port_records)
                original_path = self.evidence / "original-import-port-input/HolomorphicFactors.lean"
                original_path.parent.mkdir(parents=True, exist_ok=True)
                original_path.write_bytes(original)
            self.add(name, source, root, "original-upstream-import-port" if name == HOLOMORPHIC_FACTORS else "original-upstream-source", args)
            return self.source_record(name, self.owners[name])

        def closure(self, roots):
            planned, visiting = {}, set()
            def visit(name):
                if name in planned or name in self.records:
                    return
                require(name not in visiting, "Import cycle at " + name)
                entry = self.owner(name)
                if entry is None:
                    return
                visiting.add(name)
                for dependency in imports(entry["source"]):
                    visit(dependency)
                visiting.remove(name)
                planned[name] = entry
            for root in roots:
                visit(root)
            return planned

        def prepare_hu(self):
            self.type_audit("HuProvider", [HU_FAMILIES[-1]], ["HeckeSevenEighths.heckeL_zeroFree"])
            self.replay(HU_FAMILIES[-1])
            self.completed.append("HuProvider")
            self.state("passed same-campaign Hu provider consumption")
            self.accept_stage("HuProvider", [HU_FAMILIES[-1]], HU_FAMILIES)

        def run(self):
            self.setup()
            self.stage("Common", ["WeightedDottieForwardAudit", "DottieReinforcementCore"], base.BASE_TARGETS,
                       ["DottieReinforcementCore", "WeightedDottieForwardAudit"])
            require(self.weighted_public_names <= self.records.keys(), "Common did not compile all 65 weighted inputs.")
            self.stage("LowHeight", ["DottieLowHeightReinforcement"], base.LOW_HEIGHT_TARGETS, ["DottieLowHeightReinforcement"])
            self.stage("Height100", ["DottieHeight100Reinforcement"], base.HEIGHT100_TARGETS, ["DottieHeight100Reinforcement"])
            self.stage("FiniteHeightBridge", ["DottieFiniteHeightBridge"], BRIDGE_TARGETS, ["DottieFiniteHeightBridge"])
            self.prepare_hu()
            self.type_audit("AxiomProvider", list(AXIOM_FAMILIES[-2:]),
                            ["DedekindZetaZeroFree.dedekindZeta_ne_zero", "DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero"])
            for module in AXIOM_FAMILIES[-2:]:
                self.replay(module)
            self.completed.append("AxiomProvider")
            self.state("passed same-campaign Axiom provider consumption")
            self.accept_stage("AxiomProvider", list(AXIOM_FAMILIES[-2:]), list(AXIOM_FAMILIES[-2:]))
            self.stage("OriginalContinuation", [CONTINUATION], CONTINUATION_TARGETS, [CONTINUATION])
            self.stage("FiniteClass", ["Discriminant23FiniteClassExclusion"], base.FINITE_CLASS_TARGETS, ["Discriminant23FiniteClassExclusion"])
            self.stage("Height31", ["DottieHeight31Reinforcement"], base.HEIGHT31_TARGETS, ["DottieHeight31Reinforcement"])
            self.stage("Complete", ["DottieCertificateReinforcement", "WeightedDottieForwardAudit"],
                       base.BASE_TARGETS + base.LOW_HEIGHT_TARGETS + base.HEIGHT100_TARGETS + base.FINITE_CLASS_TARGETS + base.HEIGHT31_TARGETS,
                       ["DottieCertificateReinforcement"])
            self.stage("Height31BridgeIntegration", ["DottieHeight31BridgeIntegration"], INTEGRATION_TARGETS,
                       ["DottieHeight31BridgeIntegration"])
            self.command(["git", "diff", "--exit-code", "--", "lean-toolchain", "lake-manifest.json", "lakefile.toml"], "fixed-config-unchanged")
    for name in ("compile", "stage", "type_audit", "replay", "accept_stage"):
        require(getattr(FreshAudit, name) is getattr(base.Audit, name), "Original proof-audit method was replaced: " + name)
    return FreshAudit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "changes", "out", "foundation-receipt", "dependency-objects", "hu-provider-bundle", "axiom-provider-bundle"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--hu-provider-receipt-sha256", required=True)
    parser.add_argument("--axiom-provider-receipt-sha256", required=True)
    parser.add_argument("--upstream", type=Path, help="Optional existing source-only checkout at the exact original Axiom pin.")
    parser.add_argument("--time-budget-seconds", type=int, default=330 * 60)
    args = parser.parse_args()
    require(not args.out.exists() and not args.out.is_symlink(), "Full Dottie output must start absent.")
    args.out.mkdir(parents=True)
    out, audit = args.out.absolute(), None
    started = time.monotonic()
    try:
        args.repo, args.changes = args.repo.resolve(), args.changes.resolve()
        require(capture(["git", "rev-parse", "HEAD"], args.changes) == os.environ.get("GITHUB_SHA"),
                "Dottie controls are not the current workflow checkout.")
        fixed = read(HERE / "source-pins.json")
        require(fixed.get("schema") == "dottie-full-source-pins-v1" and fixed["sourceCommit"] == SOURCE_COMMIT,
                "Unexpected Dottie source-pin policy.")
        base_path = verify_protected_sources(args.changes, fixed)
        base = load("dottie_full_original_audit", base_path)
        environment = load("dottie_full_environment", checked(args.changes, "verification/full-rebuild/environment.py"))
        current = environment.verify_fresh_environment(args.repo, args.foundation_receipt, args.dependency_objects)
        hu = load("dottie_fresh_hu", checked(args.changes, "verification/hu-fresh-provider/run_fresh.py"))
        hu_receipt = hu.verify_provider_bundle(args.repo, args.hu_provider_bundle, args.hu_provider_receipt_sha256, current)
        axiom = load("dottie_fresh_axiom", checked(args.changes, "verification/axiom-fresh-provider/fresh.py"))
        axiom_receipt = axiom.verify_fresh_provider_bundle(args.axiom_provider_bundle, args.axiom_provider_receipt_sha256, current, args.changes)
        require(not (args.repo / ".lake/build").exists() or not any((args.repo / ".lake/build").rglob("*.olean*")),
                "Audited checkout contains prior compiled project objects.")
        options = argparse.Namespace(repo=args.repo, changes=args.changes, evidence=out / "evidence", objects=out / "objects")
        audit = create_audit_class(base)(options)
        audit.deadline, audit.executions = started + args.time_budget_seconds, {}
        audit.foundation, audit.fixed = current, fixed
        audit.sources, audit.port_records = {}, {}
        audit.source_trees = [SourceTree(args.repo, SOURCE_COMMIT), SourceTree(args.changes, os.environ["GITHUB_SHA"]),
                              SourceTree(args.repo / ".lake/packages/GRH", base.GRH_COMMIT)]
        audit.upstream = (args.upstream or out.parent / (out.name + "-original-upstream")).absolute()
        if args.upstream is None:
            require(not audit.upstream.exists(), "Original upstream source checkout must start absent.")
            audit.command(["git", "init", audit.upstream], "upstream-init")
            audit.command(["git", "-C", audit.upstream, "remote", "add", "origin", UPSTREAM_REPOSITORY], "upstream-origin")
            audit.command(["git", "-C", audit.upstream, "fetch", "--depth=1", "origin", UPSTREAM_COMMIT], "upstream-fetch-original-source")
            audit.command(["git", "-C", audit.upstream, "checkout", "--detach", "FETCH_HEAD"], "upstream-checkout-original-source")
        audit.upstream_tree = SourceTree(audit.upstream, UPSTREAM_COMMIT)
        audit.source_trees.append(audit.upstream_tree)
        audit.upstream_config = tomllib.loads((audit.upstream / "lakefile.toml").read_text())
        audit.cft_config = tomllib.loads((audit.upstream / "vendor/class-field-theory/lakefile.toml").read_text())
        for filename in ("lakefile.toml", "vendor/class-field-theory/lakefile.toml"):
            audit.upstream_tree.verify(audit.upstream / filename)
        save(out / "foundation-verification.json", current)
        save(out / "hu-provider-receipt.json", hu_receipt)
        save(out / "axiom-provider-receipt.json", axiom_receipt)
        save(out / "source-pins.json", fixed)
        stage_provider_objects(args.hu_provider_bundle / "objects", audit.objects, hu_receipt["objects"],
                               audit.records, "fresh-campaign-Hu-provider", args.hu_provider_receipt_sha256)
        stage_provider_objects(args.axiom_provider_bundle / "objects", audit.objects, axiom_receipt["objectFamiliesSha256"],
                               audit.records, "fresh-campaign-Axiom-provider", args.axiom_provider_receipt_sha256)
        candidate = hu.read(args.hu_provider_bundle / "fresh-candidate-evidence/candidate-receipt.json")
        for index, (module, label) in enumerate(zip(HU_FAMILIES, ("replay-challenge", "replay-candidate", "replay-adapter", "replay-entry"))):
            origin = candidate if index < 2 else hu_receipt
            root = args.hu_provider_bundle / "fresh-candidate-evidence" if index < 2 else args.hu_provider_bundle
            execution = origin["executions"][label]
            source = hu.checked_file(root, execution["log"], execution["logSha256"])
            output = audit.evidence / "current-provider-replays" / (module + ".log")
            output.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, output)
            audit.records[module]["replayLogSha256"] = digest(output)
            audit.records[module]["replayWasInCurrentProducerJob"] = True
        audit.run()
        verify_protected_sources(args.changes, fixed)
        again = environment.verify_fresh_environment(args.repo, args.foundation_receipt, args.dependency_objects)
        require(again == current, "The fresh foundation changed during Dottie compilation.")
        hu.verify_provider_bundle(args.repo, args.hu_provider_bundle, args.hu_provider_receipt_sha256, current)
        axiom.verify_fresh_provider_bundle(args.axiom_provider_bundle, args.axiom_provider_receipt_sha256, current, args.changes)
        for name in audit.sources:
            audit.source_record(name, audit.owners[name])
        object_manifest = inventory_objects(audit.objects, audit.records)
        save(out / "object-manifest.json", object_manifest)
        receipt = {"schema": "erh-dottie-full-rebuild-v1", "accepted": True,
                   **{key: current[key] for key in ("runId", "runAttempt", "workflowSha", "sourceCommit")},
                   "upstreamCommit": UPSTREAM_COMMIT, "foundationReceiptSha256": current["receiptSha256"],
                   "huProviderReceiptSha256": args.hu_provider_receipt_sha256,
                   "axiomProviderReceiptSha256": args.axiom_provider_receipt_sha256,
                   "huFamilies": list(HU_FAMILIES), "axiomFamilies": list(AXIOM_FAMILIES),
                   "previousCompiledProjectObjectsUsed": False, "dependencyCacheUsed": False,
                   "sourceStatementsAndProofsPreserved": True, "originalAuditMethodsUnchanged": True,
                   "completedStages": audit.completed, "finiteBridgeTargetCount": 10, "height31BridgeTargetCount": 3,
                   "stageReceiptSha256": {name: digest(audit.evidence / "stage-acceptance" / (name + ".json")) for name in STAGES},
                   "sourceManifestSha256": digest(audit.evidence / "fresh-source-manifest.json"),
                   "objectManifestSha256": digest(out / "object-manifest.json"),
                   "protectedBaseDriverSha256": digest(base_path), "freshRunnerSha256": digest(Path(__file__)),
                   "importOnlyPorts": audit.port_records, "axioms": audit.axioms,
                   "sourceModuleCount": len(audit.sources), "objectModuleCount": len(audit.records),
                   "seconds": time.monotonic() - started}
        audit.state("accepted")
        save(audit.evidence / "accepted.json", {**audit.context, "axioms": audit.axioms, "modules": audit.records})
        save(out / "payload-manifest.json", file_manifest(out))
        receipt["payloadManifestSha256"] = digest(out / "payload-manifest.json")
        validate_final(receipt)
        pending = out / "fresh-dottie-receipt.pending.json"
        save(pending, receipt)
        verify_fresh_bundle(out, digest(pending), current,
                            {"hu": args.hu_provider_receipt_sha256, "axiom": args.axiom_provider_receipt_sha256},
                            _receipt_name=pending.name)
        pending.rename(out / "fresh-dottie-receipt.json")
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
                stream.write("receipt_sha256=" + digest(out / "fresh-dottie-receipt.json") + "\n")
    except BaseException as error:
        (out / "fresh-dottie-receipt.json").unlink(missing_ok=True)
        (out / "fresh-dottie-receipt.pending.json").unlink(missing_ok=True)
        (out / "evidence/accepted.json").unlink(missing_ok=True)
        if audit is not None:
            audit.state("failed")
        save(out / "failure.json", {"schema": "erh-dottie-full-failure-v1", "accepted": False,
                                   "error": str(error), "completedStages": [] if audit is None else audit.completed,
                                   "seconds": time.monotonic() - started})
        (out / "failure.txt").write_text(traceback.format_exc())
        raise


if __name__ == "__main__":
    main()
