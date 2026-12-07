"""Authenticated, exact-input Lean dependency checkpoints; never proof receipts.

Restoration starts from an empty object directory. Only completed library
records with matching source, imports, compiler arguments and transitive input
records may be installed. New adapter modules are deliberately rebuilt.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import zipfile


HEX256 = re.compile(r"[0-9a-f]{64}\Z")
PIN_FIELDS = ("auditedCommit", "lean", "mathlib", "GRH", "lean-toolchainSha256",
              "lake-manifest.jsonSha256", "lakefile.tomlSha256",
              "sourceBuilderSha256", "orchestrationSha256")
OBJECT_SUFFIXES = ("", ".private", ".server")


class CheckpointError(ValueError):
    pass


def digest(path: Path) -> str:
    h = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise CheckpointError(f"Duplicate checkpoint JSON key: {key}")
        result[key] = value
    return result


def json_bytes(value) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def module_path(name: str, extension: str) -> PurePosixPath:
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", name):
        raise CheckpointError(f"Invalid module name: {name!r}")
    if any(not part for part in name.split(".")):
        raise CheckpointError(f"Empty module component: {name}")
    return PurePosixPath(*name.split(".")).with_suffix(extension)


def compiler_arguments(name, entry, objects: Path, memory_mib: int):
    """The arguments used for both new compilation and cache comparison."""
    flags = [str(arg) for arg in entry["args"] if not re.fullmatch(r"-[jM]\d+", str(arg))]
    stack = [] if any(arg == "--tstack" or arg.startswith("--tstack=") for arg in flags) \
        else ["--tstack=65536"]
    args = [*flags, "-j1", f"-M{memory_mib}", *stack]
    if entry["kind"] == "new-adapter":
        args.append("-DwarningAsError=true")
    return [*args, f"--root={entry['root']}", "-o",
            str(objects / module_path(name, ".olean")), str(entry["source"])]


def canonical_arguments(name, source, arguments):
    """Normalize locations only; every compiler flag/value must still agree."""
    if not isinstance(arguments, list) or not all(isinstance(x, str) for x in arguments):
        raise CheckpointError(f"Invalid compiler arguments for {name}")
    args = list(arguments)
    roots = [i for i, arg in enumerate(args) if arg.startswith("--root=")]
    outputs = [i for i, arg in enumerate(args) if arg == "-o"]
    if len(roots) != 1 or len(outputs) != 1 or outputs[0] + 2 != len(args) - 1:
        raise CheckpointError(f"Unexpected compiler argument layout for {name}")
    root = PurePosixPath(args[roots[0]].split("=", 1)[1])
    source = PurePosixPath(source)
    try:
        relative = source.relative_to(root)
    except ValueError as error:
        raise CheckpointError(f"Source is outside recorded module root: {name}") from error
    if relative != module_path(name, ".lean") or args[-1] != str(source):
        raise CheckpointError(f"Recorded source/module naming disagrees for {name}")
    output = PurePosixPath(args[outputs[0] + 1])
    expected_output = module_path(name, ".olean")
    if tuple(output.parts[-len(expected_output.parts):]) != expected_output.parts:
        raise CheckpointError(f"Recorded object/module naming disagrees for {name}")
    args[roots[0]] = "--root=<SOURCE_ROOT>"
    args[outputs[0] + 1] = "<OBJECT>"
    args[-1] = "<SOURCE>"
    return args


def object_names(name, record):
    objects = record.get("objects")
    base = str(module_path(name, ".olean"))
    allowed = {base + suffix for suffix in OBJECT_SUFFIXES} | {
        str(module_path(name, ".ir")), str(module_path(name, ".ir.sig"))}
    if not isinstance(objects, dict) or base not in objects or not set(objects) <= allowed:
        raise CheckpointError(f"Missing main object or unexpected object names for {name}")
    if not all(isinstance(h, str) and HEX256.fullmatch(h) for h in objects.values()):
        raise CheckpointError(f"Invalid object digest for {name}")
    return objects


def _load(archive, name):
    return json.loads(archive.read(name), object_pairs_hook=unique_object)


def restore(archive_path: Path, expected_sha256: str, provenance: dict,
            plan: dict, expected_context: dict, objects: Path, memory_mib: int,
            read_imports):
    """Return verified cached records after copying only eligible objects.

    Invalid pins, source bytes, options, or object bytes fail closed. Records
    with an incomplete dependency closure are excluded, as are all new-adapter
    records. Old target acceptance/type/replay reports are never consumed.
    """
    if not HEX256.fullmatch(expected_sha256 or "") or digest(archive_path) != expected_sha256:
        raise CheckpointError("Checkpoint ZIP digest does not match its authenticated identity.")
    if objects.exists() and any(objects.iterdir()):
        raise CheckpointError("Checkpoint restoration requires an empty object directory.")
    objects.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive_path) as archive:
        names = archive.namelist()
        if len(names) != len(set(names)):
            raise CheckpointError("Duplicate paths in checkpoint ZIP.")
        for name in names:
            path = PurePosixPath(name)
            if path.is_absolute() or ".." in path.parts or "\\" in name:
                raise CheckpointError("Unsafe path in checkpoint ZIP.")
        if "spectral-evidence/manifest.json" in names:
            manifest_path, records_path, prefix = (
                "spectral-evidence/manifest.json", "spectral-evidence/build-records.json", "spectral-objects/")
        else:
            manifest_path, records_path, prefix = "manifest.json", "build-records.json", "objects/"
            receipt = _load(archive, "checkpoint.json")
            if receipt.get("schema_version") != 1 or receipt.get("kind") != "compiled-dependencies-only":
                raise CheckpointError("Unknown checkpoint schema or claim scope.")
            for key, path in (("manifestSha256", manifest_path), ("recordsSha256", records_path)):
                if receipt.get(key) != sha256(archive.read(path)).hexdigest():
                    raise CheckpointError(f"Checkpoint metadata digest mismatch: {key}")
        manifest, records = _load(archive, manifest_path), _load(archive, records_path)
        if not isinstance(manifest, dict) or not isinstance(records, dict) or not records:
            raise CheckpointError("Checkpoint has no completed module records.")
        for key in PIN_FIELDS:
            if not expected_context.get(key) or manifest.get(key) != expected_context[key]:
                raise CheckpointError(f"Checkpoint compiler/source configuration mismatch: {key}")
        old_grh = manifest.get("GRHSourceConfiguration", {})
        current_grh = expected_context.get("GRHSourceConfiguration", {})
        if {k: v for k, v in old_grh.items() if k != "path"} != \
                {k: v for k, v in current_grh.items() if k != "path"}:
            raise CheckpointError("Pinned GRH package configuration or effective options changed.")
        if provenance.get("head_sha") and manifest.get("auditBranchCommit") != provenance["head_sha"]:
            raise CheckpointError("Checkpoint manifest does not match its authenticated run commit.")

        eligible, excluded, checked_objects = {}, {}, {}
        # The source plan is topological; imports must already be eligible.
        for name, entry in plan.items():
            if name not in records:
                continue
            if entry["kind"] == "new-adapter":
                excluded[name] = "new adapter is always compiled and audited afresh"
                continue
            record = records[name]
            if record.get("kind") != entry["kind"]:
                raise CheckpointError(f"Source-owner kind mismatch: {name}")
            if digest(entry["source"]) != record.get("sourceSha256"):
                raise CheckpointError(f"Source hash mismatch: {name}")
            current_imports = read_imports(entry["source"])
            if record.get("imports") != current_imports:
                raise CheckpointError(f"Import list mismatch: {name}")
            wanted_args = compiler_arguments(name, entry, objects, memory_mib)
            if canonical_arguments(name, record.get("source", ""), record.get("compilerArguments")) != \
                    canonical_arguments(name, str(entry["source"]), wanted_args):
                raise CheckpointError(f"Compiler option mismatch: {name}")
            dependencies = [dep for dep in current_imports if dep in plan]
            missing = [dep for dep in dependencies if dep not in eligible]
            if missing:
                excluded[name] = "incomplete restored dependency closure: " + ", ".join(missing)
                continue
            payload = dict(object_names(name, record))
            # Private/server bodies must be present exactly when the completed
            # compiler record says so; an unrecorded sibling fails closed.
            base = str(module_path(name, ".olean"))
            for suffix in OBJECT_SUFFIXES:
                sibling = base + suffix
                if prefix + sibling in names and sibling not in payload:
                    raise CheckpointError(f"Unrecorded proof-object sibling: {sibling}")
            # The historical artifact predates per-record IR hashes. Its
            # authenticated whole-ZIP digest binds those completed-module
            # sidecars; carry their explicit hashes into all new records.
            legacy_ir_hashes = {}
            if prefix == "spectral-objects/":
                for extension in (".ir", ".ir.sig"):
                    relative = str(module_path(name, extension))
                    if relative not in payload and prefix + relative in names:
                        payload[relative] = sha256(archive.read(prefix + relative)).hexdigest()
                        legacy_ir_hashes[relative] = payload[relative]
            for relative, expected in payload.items():
                archive_name = prefix + relative
                try:
                    data = archive.read(archive_name)
                except KeyError as error:
                    raise CheckpointError(f"Completed object missing from checkpoint: {relative}") from error
                if sha256(data).hexdigest() != expected:
                    raise CheckpointError(f"Object hash mismatch: {relative}")
                checked_objects[relative] = archive_name
            clean = {key: value for key, value in record.items()
                     if key not in {"replayLogSha256", "restoredFrom", "restoreVerified"}}
            clean.update(source=str(entry["source"]), compilerArguments=wanted_args,
                         objects=payload,
                         restoredFrom={**provenance, "archiveSha256": expected_sha256},
                         restoreVerified=True, compiledInCurrentRun=False)
            if legacy_ir_hashes:
                clean["legacyIRHashesBoundByArchive"] = legacy_ir_hashes
            eligible[name] = clean

        # Copy only after every candidate has passed validation; unrecorded
        # interrupted outputs and old theorem receipts are never installed.
        for relative, archive_name in checked_objects.items():
            destination = objects / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(archive_name) as source, destination.open("wb") as target:
                shutil.copyfileobj(source, target)
    return eligible, {"restoredModuleCount": len(eligible), "excludedRecords": excluded,
                      "ignoredOutsidePlan": len(set(records) - set(plan)),
                      "archiveSha256": expected_sha256, "provenance": provenance,
                      "oldAcceptanceReceiptsUsed": False,
                      "newAdapterObjectsRestored": False}


def pack(evidence: Path, objects: Path, destination: Path):
    """Package completed records only; safe after a compiler timeout."""
    manifest_path, records_path = evidence / "manifest.json", evidence / "build-records.json"
    if not manifest_path.is_file() or not records_path.is_file():
        return None
    manifest = json.loads(manifest_path.read_text(), object_pairs_hook=unique_object)
    records = json.loads(records_path.read_text(), object_pairs_hook=unique_object)
    if not records:
        return None
    payloads = {}
    for name, record in records.items():
        for relative, expected in object_names(name, record).items():
            source = objects / relative
            if not source.is_file() or digest(source) != expected:
                raise CheckpointError(f"Cannot checkpoint incomplete/changed object: {relative}")
            payloads[relative] = source
    manifest_bytes, records_bytes = json_bytes(manifest), json_bytes(records)
    receipt = {"schema_version": 1, "kind": "compiled-dependencies-only",
               "acceptedTheoremClaim": False, "completedModules": len(records),
               "manifestSha256": sha256(manifest_bytes).hexdigest(),
               "recordsSha256": sha256(records_bytes).hexdigest(),
               "pins": {key: manifest.get(key) for key in PIN_FIELDS}}
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_suffix(".tmp")
    with zipfile.ZipFile(temporary, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=3) as archive:
        archive.writestr("manifest.json", manifest_bytes)
        archive.writestr("build-records.json", records_bytes)
        archive.writestr("checkpoint.json", json_bytes(receipt))
        for relative, source in payloads.items():
            archive.write(source, "objects/" + relative)
    temporary.replace(destination)
    result = {**receipt, "archiveSha256": digest(destination), "bytes": destination.stat().st_size}
    destination.with_suffix(".json").write_bytes(json_bytes(result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--objects", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(pack(args.evidence, args.objects, args.out), indent=2))
