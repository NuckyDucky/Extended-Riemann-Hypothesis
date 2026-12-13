"""Audit the full pinned source ancestry behind the five AxiomMath frontier modules.

This source-only diagnostic must finish before expensive Hu replay or a
release-Lean compilation attempt. It never treats RC3 source or .olean files
as compatible with the pinned release/Mathlib environment. No proof is issued.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
import json
from pathlib import Path
import subprocess

import source_closure_probe as legacy

MAX_SOURCE_MODULES = 20000
ROOT_MODULES = (
    "DedekindZetaZeroFree.HeckeCorollary",
    "DedekindZetaZeroFree.LFunctions.Dedekind.FiniteEulerRestoration",
    "DedekindZetaZeroFree.LFunctions.Hecke.ExteriorIdealEulerProducts",
    "DedekindZetaZeroFree.LFunctions.Hecke.PrincipalUnitCharacter",
    "DedekindZetaZeroFree.Main",
)
AXIOM_LIBRARY = "DedekindZetaZeroFree"
CLASS_FIELD_LIBRARIES = {"ClassFieldTheory", "ValuedFieldTheory", "GaloisCohomology", "ProCGroups"}
TAUCETI_COMMIT = "c197d7bdbae257e85d23443c89aa7cd34c13410b"
PROOF_OBJECT_MODULES = legacy.PROOF_MODULES | {
    "AxiomDedekindStableChallenge", "AxiomDedekindTransportedCandidate",
    "AxiomDifferentiabilityCompatibility",
    "DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing",
}


def require(value, message):
    legacy.require(value, message)


def owner(name, original, changes, axiom, owners, tauceti=None):
    """Return an exact original Git source owner, never a guessed proof object."""
    if name in PROOF_OBJECT_MODULES:
        return None, "upstream-provider-object-requires-separate-authentication"
    if name.split(".", 1)[0] in legacy.EXTERNAL:
        return None, "pinned-environment-package"
    rel = Path(*name.split(".")).with_suffix(".lean")
    registered = owners.get(name)
    if registered is not None:
        if not registered.is_file():
            return None, "declared-original-source-not-materialized"
        return registered, "registered-or-scoped-original-source"
    for root in ("validation/dottie-score/dedekind-mixed-theta", "lean-ideal73"):
        source = original / root / rel
        if source.is_file():
            return source, "original-unregistered-source"
    if name.startswith(AXIOM_LIBRARY + "."):
        retained = original / "vendor/dedekind-zeta-zero-free" / rel
        if retained.is_file():
            return retained, "original-erh-vendored-axiom-port"
        upstream = axiom / rel
        if upstream.is_file():
            return upstream, "axiom-rc3-source-needs-release-port"
        return None, "missing-axiom-source"
    if name.split(".", 1)[0] in CLASS_FIELD_LIBRARIES:
        retained = original / "vendor/class-field-theory/Lean4" / rel
        if retained.is_file():
            return retained, "original-erh-vendored-class-field-source"
        upstream = axiom / "vendor/class-field-theory/Lean4" / rel
        if upstream.is_file():
            return upstream, "axiom-vendor-source-needs-version-review"
        return None, "missing-class-field-source"
    if name.split(".", 1)[0] == "TauCeti":
        source = tauceti / rel if tauceti is not None else None
        if source is not None and source.is_file() and not source.is_symlink():
            return source, "axiom-tauceti-source-needs-release-port"
        return None, "missing-tauceti-source"
    return None, "missing-or-unsupported-source"


def resolve_graph(original, changes, axiom, roots=ROOT_MODULES, limit=MAX_SOURCE_MODULES, tauceti=None):
    original, changes, axiom = (Path(x).resolve() for x in (original, changes, axiom))
    tauceti = Path(tauceti).resolve() if tauceti is not None else None
    roots = tuple(roots)
    require(len(roots) == len(set(roots)) and roots, "Repeated or absent source roots")
    owners, ambiguous = legacy.source_registry(original, changes)
    require(not ambiguous, "Ambiguous original source owner mapping")
    seen = set()
    discovered = {}
    by_category = Counter()
    frontier = deque((root, "<frontier>") for root in roots)
    missing = {}
    non_source = {}
    while frontier and len(seen) < limit:
        name, from_module = frontier.popleft()
        if name in seen:
            continue
        seen.add(name)
        path, kind = owner(name, original, changes, axiom, owners, tauceti)
        by_category[kind] += 1
        if path is None:
            record = {"category": kind, "importedBy": from_module}
            if kind.startswith("missing") or kind.startswith("declared-"):
                missing[name] = record
            else:
                non_source[name] = record
            continue
        fingerprint = legacy.fingerprint(path)
        if path.is_relative_to(original):
            root_kind, relative = "original-ERH", path.relative_to(original)
        elif path.is_relative_to(axiom):
            root_kind, relative = "pinned-AxiomMath", path.relative_to(axiom)
        elif tauceti is not None and path.is_relative_to(tauceti):
            root_kind, relative = "pinned-TauCeti", path.relative_to(tauceti)
        elif path.is_relative_to(changes):
            root_kind, relative = "source-preserving-PR", path.relative_to(changes)
        else:
            raise ValueError("Resolved source lies outside explicit authenticated roots")
        imports = legacy.imports(path)
        discovered[name] = {
            "kind": kind, "root": root_kind, "path": relative.as_posix(),
            "sha256": fingerprint["sha256"], "gitBlob": fingerprint["gitBlob"],
            "bytes": fingerprint["bytes"], "imports": imports,
            "hasModuleHeader": path.read_text(encoding="utf-8-sig").lstrip().startswith("module\n"),
        }
        frontier.extend((dep, name) for dep in imports)
    truncated = bool(frontier)
    return {
        "schema": "dottie-hu-axiom-transitive-source-inventory-v1",
        "accepted": False,
        "kernelVerified": False,
        "compilationPerformed": False,
        "dottieSupplierAccepted": False,
        "sourceGraphComplete": not truncated,
        "sourceCompatibleWithRelease": False,
        "rootModules": list(roots),
        "examinedModules": len(seen),
        "sourceModules": len(discovered),
        "categoryCounts": dict(sorted(by_category.items())),
        "missingModules": missing,
        "unprovenObjectDependencies": non_source,
        "truncated": truncated,
        "unexaminedQueueSize": len(frontier),
        "modulesRequiringReleasePort": sorted(
            name for name, item in discovered.items()
            if item["kind"] in (
                "axiom-rc3-source-needs-release-port",
                "axiom-vendor-source-needs-version-review",
                "axiom-tauceti-source-needs-release-port")),
        "sourceRecords": dict(sorted(discovered.items())),
        "note": (
            "Source-only inventory. Historical AxiomMath compiles with Lean RC3 and "
            "a different Mathlib; no original Axiom object is accepted in release "
            "Lean without source-compatible compilation and independent kernel replay."
        ),
    }


def run(original, changes, axiom, frontier, out, limit=MAX_SOURCE_MODULES, tauceti=None):
    original, changes, axiom = (Path(p).resolve() for p in (original, changes, axiom))
    require(legacy.git_head(original) == legacy.SOURCE_COMMIT,
            "Incorrect original mathematical checkout")
    require(legacy.git_head(axiom) == legacy.AXIOM_COMMIT,
            "Incorrect pinned AxiomMath checkout")
    require((original / "lean-toolchain").read_text().strip() == legacy.STABLE_LEAN,
            "Original Lean toolchain changed")
    require((axiom / "lean-toolchain").read_text().strip() == legacy.AXIOM_LEAN,
            "Axiom Lean toolchain changed")
    import tomllib
    original_conf = tomllib.loads((original / "lakefile.toml").read_text())
    axiom_conf = tomllib.loads((axiom / "lakefile.toml").read_text())
    for conf, expected in ((original_conf, legacy.STABLE_MATHLIB),
                           (axiom_conf, legacy.AXIOM_MATHLIB)):
        revisions = [x["rev"] for x in conf["require"] if x["name"] == "mathlib"]
        require(revisions == [expected], "Mathlib checkout source pin changed")
    vendor_config = tomllib.loads((axiom / "vendor/class-field-theory/lakefile.toml").read_text())
    vendor_libraries = {row["name"].split(".", 1)[0] for row in vendor_config["lean_lib"]
                        if row.get("srcDir") == "Lean4"}
    require(CLASS_FIELD_LIBRARIES <= vendor_libraries,
            "Pinned class-field source library registration changed")
    if tauceti is not None:
        tauceti = Path(tauceti).resolve()
        declared = [x for x in axiom_conf["require"] if x["name"] == "TauCeti"]
        require(len(declared) == 1 and declared[0]["rev"] == TAUCETI_COMMIT and
                declared[0]["git"] == "https://github.com/TauCetiProject/TauCeti.git",
                "Axiom TauCeti source dependency pin changed")
        require(legacy.git_head(tauceti) == TAUCETI_COMMIT and
                (tauceti / "lean-toolchain").read_text().strip() == legacy.AXIOM_LEAN,
                "TauCeti checkout is not the exact historical source")
        tau_manifest = json.loads((tauceti / "lake-manifest.json").read_text())
        require([x["rev"] for x in tau_manifest["packages"] if x["name"] == "mathlib"]
                == [legacy.AXIOM_MATHLIB], "TauCeti Mathlib source pin changed")
    source_plan = json.loads(Path(frontier).read_text(encoding="utf-8"))
    require(source_plan.get("schema") == "dottie-hu-axiom-source-frontier-v1" and
            source_plan.get("axiomCommit") == legacy.AXIOM_COMMIT and
            source_plan.get("originalERHProofCommit") == legacy.SOURCE_COMMIT and
            source_plan.get("sourceOwners") == "AxiomMath/DedekindZetaZeroFree",
            "Selected five-source frontier provenance changed")
    require(set(source_plan["sourceFiles"]) == set(ROOT_MODULES),
            "Five exact frontier names no longer match")
    for name, evidence in source_plan["sourceFiles"].items():
        require(evidence["path"] == Path(*name.split(".")).with_suffix(".lean").as_posix(),
                "AxiomMath source path changed: " + name)
        source = axiom / evidence["path"]
        require(source.is_file() and not source.is_symlink(),
                "Missing or unsafe pinned AxiomMath source: " + name)
        actual = legacy.fingerprint(source)
        require(actual == {key: evidence[key] for key in ("sha256", "gitBlob", "bytes")},
                "Source hash/size changed: " + name)
    result = resolve_graph(original, changes, axiom, limit=limit, tauceti=tauceti)
    result["tauCetiCommit"] = TAUCETI_COMMIT if tauceti is not None else None
    result["declaredClassFieldLibraries"] = sorted(vendor_libraries)
    require(set(ROOT_MODULES) <= set(result["sourceRecords"]),
            "One of five pinned AxiomMath frontier files is not reachable")
    # Report source closure, never grant Lean compatibility based on an inventory.
    result["sourceCommit"] = legacy.SOURCE_COMMIT
    result["axiomCommit"] = legacy.AXIOM_COMMIT
    result["originalToolchain"] = legacy.STABLE_LEAN
    result["axiomToolchain"] = legacy.AXIOM_LEAN
    result["originalMathlibCommit"] = legacy.STABLE_MATHLIB
    result["axiomMathlibCommit"] = legacy.AXIOM_MATHLIB
    result["frontierManifestSha256"] = legacy.fingerprint(Path(frontier))["sha256"]
    target = Path(out)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("DOTTIE_AXIOM_TRANSITIVE_SOURCE_INVENTORY",
          "sources=" + str(result["sourceModules"]),
          "release-ports=" + str(len(result["modulesRequiringReleasePort"])),
          "unresolved=" + str(len(result["missingModules"])),
          "truncated=" + str(result["truncated"]),
          "proof-accepted=false", flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("original", "changes", "axiom", "frontier", "out"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--tauceti", type=Path)
    parser.add_argument("--limit", type=int, default=MAX_SOURCE_MODULES)
    options = parser.parse_args()
    require(0 < options.limit <= MAX_SOURCE_MODULES, "Unsafe source inventory limit")
    run(options.original, options.changes, options.axiom,
        options.frontier, options.out, options.limit, tauceti=options.tauceti)


if __name__ == "__main__":
    main()
