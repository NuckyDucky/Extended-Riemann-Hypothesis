"""Source-only, fail-closed inventory for the Hu-to-Dottie right-edge graph.

This does not compile or import a Lean object. It discovers *which exact source
owners* are needed before another 30-minute candidate replay. An upstream
Axiom source file is recorded as a prospective source input, never silently
treated as a compatible compiled dependency or a kernel-verified theorem.
"""
from __future__ import annotations

import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
AXIOM_COMMIT = "09afbb4ce6570c1615d58509dc197fc9f0956b7d"
AXIOM_MATHLIB = "0493595ecd5da8ef14742febab99728f98e948e8"
STABLE_MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
STABLE_LEAN = "leanprover/lean4:v4.35.0"
AXIOM_LEAN = "leanprover/lean4:v4.35.0-rc3"
PROOF_MODULES = {
    "HeckeStableChallenge", "HuTransportedCandidate",
    "HuDifferentiabilityCompatibility", "HeckeSevenEighthsSolution",
}
EXTERNAL = {"Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Init", "Std",
            "LeanChecker", "ProofWidgets"}
RE_IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta)\s+)*import\s+([^\n]+)")


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def git_head(path: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(path), "rev-parse", "HEAD"], text=True
    ).strip()


def fingerprint(path: Path) -> dict:
    data = path.read_bytes()
    header = ("blob " + str(len(data))).encode("ascii") + b"\0"
    return {"sha256": hashlib.sha256(data).hexdigest(),
            "gitBlob": hashlib.sha1(header + data).hexdigest(),
            "bytes": len(data)}


def imports(path: Path) -> list[str]:
    lines = path.read_text(encoding="utf-8-sig")
    return [token for match in RE_IMPORT.findall(lines)
            for token in match.split("--", 1)[0].split()]


def source_registry(original: Path, changes: Path) -> tuple[dict, dict]:
    config = tomllib.loads((original / "lakefile.toml").read_text(encoding="utf-8"))
    owners = {}
    ambiguous = {}
    for lib in config["lean_lib"]:
        root = lib.get("srcDir", ".")
        names = [*lib.get("roots", [lib["name"]]), *lib.get("globs", [])]
        for name in names:
            if name.endswith((".+", ".*")):
                continue  # Recursive globs are not individual authenticated owners.
            source = original / root / Path(*name.split(".")).with_suffix(".lean")
            if name in owners and owners[name] != source:
                ambiguous.setdefault(name, []).extend([str(owners[name]), str(source)])
            owners[name] = source
    # Preserve Dottie's source-preserving finite-count override without
    # changing the historical mathematical checkout.
    scope = changes / "verification/dottie-certificate-reinforcement/scoped-count31"
    provenance = json.loads((scope / "provenance.json").read_text(encoding="utf-8"))
    require(provenance["source_ref"] == SOURCE_COMMIT and
            provenance["schema_version"] == 1, "Scoped source provenance changed")
    for row in provenance["files"]:
        path = changes / row["scoped_path"]
        require(path.is_file() and
                fingerprint(path)["sha256"] == row["scoped_sha256"],
                "Scoped finite-count source changed: " + row["module"])
        owners[row["module"]] = path
    return owners, ambiguous


def run(original: Path, changes: Path, axiom: Path, max_modules: int = 6000) -> dict:
    original, changes, axiom = (p.resolve() for p in (original, changes, axiom))
    require(git_head(original) == SOURCE_COMMIT, "Unpinned mathematical source")
    require(git_head(axiom) == AXIOM_COMMIT, "Unpinned Axiom source")
    require((original / "lean-toolchain").read_text().strip() == STABLE_LEAN and
            (axiom / "lean-toolchain").read_text().strip() == AXIOM_LEAN,
            "Lean release/RC source boundary changed")
    conf = tomllib.loads((original / "lakefile.toml").read_text())
    old_conf = tomllib.loads((axiom / "lakefile.toml").read_text())
    original_mathlib = [x for x in conf["require"] if x["name"] == "mathlib"]
    axiom_mathlib = [x for x in old_conf["require"] if x["name"] == "mathlib"]
    require(len(original_mathlib) == len(axiom_mathlib) == 1 and
            original_mathlib[0]["rev"] == STABLE_MATHLIB and
            axiom_mathlib[0]["rev"] == AXIOM_MATHLIB,
            "Original/Axiom Mathlib source revisions changed")
    owners, ambiguous = source_registry(original, changes)
    require(not ambiguous, "Multiple conflicting source owners: " + repr(ambiguous))
    start = ["HeckeSevenEighthsTransfer", "DedekindDiscriminant23SevenEighths"]
    pending = deque((n, "<right-edge-target>") for n in start)
    encountered = set()
    resolved = {}
    unresolved = {}
    precompiled = {}
    while pending and len(encountered) < max_modules:
        module, parent = pending.popleft()
        if module in encountered:
            continue
        encountered.add(module)
        prefix = module.split(".", 1)[0]
        if prefix in EXTERNAL:
            precompiled[module] = "external-standard-package"
            continue
        if module in PROOF_MODULES:
            precompiled[module] = "independently-replayed-four-module-Hu"
            continue
        src = owners.get(module)
        kind = "registered-or-scoped-source" if src is not None else "unknown"
        if src is None:
            for root in ("validation/dottie-score/dedekind-mixed-theta", "lean-ideal73"):
                candidate = original / root / Path(*module.split(".")).with_suffix(".lean")
                if candidate.is_file():
                    src, kind = candidate, "original-unregistered-Dottie-source"
                    break
        if src is None and prefix == "DedekindZetaZeroFree":
            src = axiom / Path(*module.split(".")).with_suffix(".lean")
            kind = "pinned-AxiomMath-upstream-source-needs-compatibility-build"
        if src is None and prefix == "ClassFieldTheory":
            src = axiom / "vendor/class-field-theory/Lean4" / Path(*module.split(".")).with_suffix(".lean")
            kind = "AxiomMath-vendor-class-field-source-needs-identity-check"
        if src is None or not src.is_file():
            unresolved[module] = {"importedBy": parent, "expectedSource": str(src) if src else None,
                                  "declaredOwner": module in owners}
            continue
        record = fingerprint(src)
        rel = src.relative_to(original) if src.is_relative_to(original) else (
            src.relative_to(axiom) if src.is_relative_to(axiom) else src.relative_to(changes))
        deps = imports(src)
        resolved[module] = {"owner": kind, "source": str(rel).replace("\\", "/"),
                            "sha256": record["sha256"], "gitBlob": record["gitBlob"],
                            "bytes": record["bytes"], "imports": deps}
        # The published Axiom checkout uses an older Lean/Mathlib ABI.
        # Stop at this explicit compatibility boundary rather than scanning
        # thousands of upstream dependencies and misclassifying the source as
        # an accepted compiled module.
        if kind not in ("pinned-AxiomMath-upstream-source-needs-compatibility-build",
                        "AxiomMath-vendor-class-field-source-needs-identity-check"):
            pending.extend((dep, module) for dep in deps)
    needs_port = sorted(n for n,v in resolved.items()
                        if v["owner"].startswith("pinned-AxiomMath-"))
    missing = sorted(unresolved)
    return {
        "schema": "dottie-hu-exact-source-closure-diagnostic-v1",
        "accepted": False, "replayPerformed": False, "proofAcceptanceIssued": False,
        "originalProofCommit": SOURCE_COMMIT, "axiomSourceCommit": AXIOM_COMMIT,
        "originalLean": STABLE_LEAN, "axiomLean": AXIOM_LEAN,
        "originalMathlib": STABLE_MATHLIB, "axiomMathlib": AXIOM_MATHLIB,
        "leanAndMathlibIdentitiesDiffer": True,
        "roots": start,
        "resolvedModuleCount": len(resolved), "axiomSourceModuleCount": len(needs_port),
        "unresolvedModuleCount": len(missing), "precompiledModules": precompiled,
        "boundedScanTruncated": bool(pending),
        "unexaminedFrontierCount": len(pending),
        "axiomSourcesNeedingCompatibilityBuild": needs_port,
        "unresolved": unresolved, "resolved": resolved,
        "sourceGraphReadyForKernelCompilation": not (needs_port or missing or pending),
        "scope": "Source ancestry only; source files at an RC3/Axiom Mathlib revision are not accepted as release/Mathlib compiled objects.",
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--original", type=Path, required=True)
    cli.add_argument("--changes", type=Path, required=True)
    cli.add_argument("--axiom", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    opts = cli.parse_args()
    report = run(opts.original, opts.changes, opts.axiom)
    opts.out.parent.mkdir(parents=True, exist_ok=True)
    opts.out.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("DOTTIE_SOURCE_CLOSURE_DIAGNOSTIC",
          "resolved=" + str(report["resolvedModuleCount"]),
          "axiom-needs-port=" + str(report["axiomSourceModuleCount"]),
          "unresolved=" + str(report["unresolvedModuleCount"]),
          "accepted=false", flush=True)


if __name__ == "__main__":
    main()
