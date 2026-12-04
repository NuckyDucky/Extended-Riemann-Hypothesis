"""Build the exact published Gaussian dyadic-pair closure and replay its terminal module."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "stable-release"))
from clean_replay import LEAN, MATHLIB, MEMORY_MIB, IMPORT, audit_axioms, digest, linux_memory_limits, run_logged


TARGET = "GaussianDyadicPairCriterion"
MANIFEST = Path("verification/stable-gaussian-pair-criterion/manifest.json")
DRIVER = Path("verification/stable-prime-horn-all-ranks/ReplayOne.lean")
STATEMENTS = Path(".lake/packages/GRH/grh-compact/src/Statements.lean")
COMPACT = "72fead102f663d5c7a407964a13dc0cf9d977207"
STATEMENTS_SHA = "79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf"
TARGET_SOURCE_SHA = "67a52654a6e01d9eea355badd679a149368fc4dfa4f9cd1934f951010f476541"
NAMESPACE = "AlpogeSuperZeta.GaussianQuarticClosure."
DECLARATIONS = tuple(NAMESPACE + name for name in (
    "archivedGaussianHermitePositiveArea_le_secondMoment",
    "archivedGaussianHermiteAreaBound_of_dyadicInteriorMoment",
    "archivedQuarticZeta_strip_of_dyadicInteriorMoment",
    "quartic_rh_of_dyadicInteriorMoment",
))
PACKAGE_IMPORTS = {"Mathlib", "Aesop", "Batteries", "Qq"}
CORE_IMPORTS = {"Init", "Lean", "Std"}


def plan(repo):
    config = tomllib.loads((repo / "lakefile.toml").read_text(encoding="utf-8"))
    package = next(row for row in config["require"] if row["name"] == "GRH")
    lock = json.loads((repo / "lake-manifest.json").read_text(encoding="utf-8"))
    locked = next(row for row in lock["packages"] if row["name"] == "GRH")
    if (package["rev"], package["subDir"], locked["rev"], locked["subDir"]) != (
            COMPACT, "grh-compact", COMPACT, "grh-compact"):
        raise ValueError("The exact Compact owner of Statements is required.")
    owners = {}
    for library in config["lean_lib"]:
        exact = [name for name in library.get("globs", []) if not name.endswith((".+", ".*"))]
        for name in dict.fromkeys([*library.get("roots", [library["name"]]), *exact]):
            if name in owners:
                raise ValueError(f"More than one stable Lake library owns {name}.")
            source = Path(library.get("srcDir", ".")) / Path(*name.split(".")).with_suffix(".lean")
            owners[name] = source
    if "Statements" in owners:
        raise ValueError("Pinned GRH must remain the only owner of Statements.")
    manifest = json.loads((repo / MANIFEST).read_text(encoding="utf-8"))
    proofs = {row["module"]: row for row in manifest["proofs"]}
    if (manifest["lean"], manifest["mathlib"], len(manifest["proofs"]), len(proofs)) != ("4.35.0", MATHLIB, 105, 105):
        raise ValueError("The exact published Gaussian scope is required.")
    if digest(repo / DRIVER) != manifest["checkerSha256"]:
        raise ValueError("The independent kernel driver differs from the checked scope.")
    for name, row in proofs.items():
        if owners.get(name) != Path(row["source"]) or digest(repo / owners[name]) != row["publishedSourceSha256"]:
            raise ValueError(f"The published owner or checked source blob differs for {name}.")
    if digest(repo / owners[TARGET]) != TARGET_SOURCE_SHA:
        raise ValueError("The final original criterion source differs.")

    ordered, cache_roots, pending = {}, set(), set()
    found_statements = False

    def visit(module):
        nonlocal found_statements
        if module == "Statements":
            found_statements = True
            cache_roots.add("Mathlib")
            return
        if module in ordered:
            return
        if module in pending:
            raise ValueError(f"Import cycle at {module}.")
        package_name = module.split(".", 1)[0]
        if module not in owners:
            if package_name in PACKAGE_IMPORTS:
                cache_roots.add(module)
            elif package_name not in CORE_IMPORTS:
                raise ValueError(f"No exact stable source owner for {module}.")
            return
        source = (repo / owners[module]).resolve(strict=True)
        if not source.is_relative_to(repo):
            raise ValueError(f"A project source lies outside the stable checkout: {source}.")
        pending.add(module)
        for names in IMPORT.findall(source.read_text(encoding="utf-8-sig")):
            for imported in names.split("--", 1)[0].split():
                visit(imported)
        pending.remove(module)
        ordered[module] = source

    visit(TARGET)
    if not found_statements or not set(proofs) <= ordered.keys() or not cache_roots:
        raise ValueError("The source proof closure or its exact pinned package input does not match.")
    return ordered, sorted(cache_roots)


def replay(repo, evidence):
    sources, cache_roots = plan(repo)
    evidence.mkdir(parents=True, exist_ok=False)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, encoding="utf-8").strip()
    if os.environ.get("GITHUB_SHA", revision) != revision:
        raise ValueError("The hosted checkout does not match the reported source commit.")
    version = subprocess.check_output(["lean", "--version"], cwd=repo, encoding="utf-8").strip()
    if "Lean (version 4.35.0, x86_64-unknown-linux-gnu," not in version or LEAN not in version:
        raise ValueError("The replay requires the pinned stable Linux Lean executable.")
    # FieldTarget appears in this exact closure, so use the existing clean field replay budget.
    budget = MEMORY_MIB["field"]
    with linux_memory_limits(repo / "lakefile.toml", budget) as config:
        run_logged(["lake", "exe", "cache", "get", *cache_roots], repo, evidence / "Mathlib.log")
        mathlib = subprocess.check_output(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"],
                                          encoding="utf-8").strip()
        if mathlib != MATHLIB or digest(repo / STATEMENTS) != STATEMENTS_SHA:
            raise ValueError("The checked Mathlib or native GRH Statements source does not match its pin.")
        run_logged(["lake", "build", "@GRH/+Statements:olean"], repo, evidence / "GRH-Statements.build.log", timed=True)
        records = {}
        library = repo / ".lake/build/lib/lean"
        for i, (module, source) in enumerate(sources.items(), 1):
            print(f"[{i}/{len(sources)}] {module}", flush=True)
            run_logged(["lake", "build", "--no-build", f"+{module}:deps"], repo, evidence / f"{module}.deps.log")
            run_logged(["lake", "build", f"+{module}:olean"], repo, evidence / f"{module}.build.log", timed=True)
            obj = (library / Path(*module.split("."))).with_suffix(".olean")
            trace = obj.with_suffix(".trace")
            details = json.loads(trace.read_text(encoding="utf-8"))
            if details["synthetic"] or not obj.is_file():
                raise ValueError(f"Expected native Lake build evidence for {module}.")
            records[module] = {"source": source.relative_to(repo).as_posix(), "sourceSha256": digest(source),
                               "lakeDependencyHash": details["depHash"], "traceSha256": digest(trace),
                               "objectSha256": digest(obj)}

        prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=repo,
                                              encoding="utf-8").strip())
        lean = prefix / "bin/lean"
        path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, encoding="utf-8").strip()
        env = dict(os.environ, LEAN_PATH=path, LEAN_SYSROOT=str(prefix))
        obj = library / f"{TARGET}.olean"
        command = [lean, "-j1", f"-M{budget}", "--tstack=65536"]
        kernel = evidence / f"{TARGET}.replay.log"
        run_logged([*command, repo / DRIVER], repo, kernel,
                   env=dict(env, ERH_BATCH_MODULE=TARGET, ERH_BATCH_OLEAN=str(obj)), timed=True)
        if kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {TARGET}"]:
            raise ValueError("The exact Gaussian criterion did not independently replay.")
        audit = evidence / "GaussianCriterionAxioms.lean"
        audit.write_text(f"import {TARGET}\n" + "".join(f"#print axioms {decl}\n" for decl in DECLARATIONS),
                         encoding="utf-8")
        axiom_log = evidence / "GaussianCriterionAxioms.log"
        run_logged([*command, audit], repo, axiom_log, env=env, timed=True)
        axioms = audit_axioms(axiom_log, len(DECLARATIONS))
        if axioms.keys() != set(DECLARATIONS):
            raise ValueError("The Ubuntu axiom audit reported different named declarations.")
        result = {"sourceCommit": revision, "lean": version, "mathlib": MATHLIB,
                  "compactStatementsPin": COMPACT, "scope": TARGET, "lakeConfiguration": config,
                  "lakeManifestSha256": digest(repo / "lake-manifest.json"), "modules": records,
                  "independentReplay": {"objectSha256": digest(obj), "replaySha256": digest(kernel)}, "axioms": axioms}
        (evidence / "accepted.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "replay"))
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    if args.action == "plan":
        sources, cache_roots = plan(repo)
        print(f"{len(sources)} exact project sources, one native GRH Statements source, and {len(cache_roots)} cache roots.")
    elif args.evidence is None:
        parser.error("replay requires --evidence")
    else:
        replay(repo, args.evidence.resolve())
