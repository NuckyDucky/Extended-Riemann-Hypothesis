"""Rebuild every registered ERH root across exhaustive, bounded hosted shards.

The source configuration is immutable. Lake determines the real import graph
and compiler options, with cache downloads disabled. A shard accepts only after
every requested root compiles, every declaration owned by every freshly built
project/GRH module passes the axiom traversal, and LeanChecker independently
replays each of those modules. Partial outputs and compiler diagnostics survive
failures but never produce an acceptance.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
import tomllib
import traceback

from environment import (SOURCE_COMMIT, campaign, check_config, digest, require,
                         save, verify_fresh_environment)

HERE = Path(__file__).resolve().parent
SHARD_SIZE = 96
LIBRARY_COUNT = 104
ROOT_COUNT = 1927
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATION_SCOPE = "all-fresh-project-and-GRH-modules"


def inventory(repo):
    configuration = tomllib.loads((Path(repo) / "lakefile.toml").read_text())
    libraries, roots, owners = [], [], {}
    for library in configuration["lean_lib"]:
        names = library.get("roots", [library["name"]]) + library.get("globs", [])
        names = list(dict.fromkeys(names))
        require(not any(name.endswith((".*", ".+")) for name in names),
                "A new recursive glob needs explicit exhaustive inventory support")
        libraries.append({"name": library["name"], "roots": names,
                          "sourceDirectory": library.get("srcDir", "."),
                          "declaredCompilerArguments": library.get("moreLeanArgs", [])})
        for name in names:
            require(name not in owners, "Multiple registered source owners: " + name)
            owners[name] = {"library": library["name"],
                           "source": str(Path(library.get("srcDir", ".")) /
                                         Path(*name.split(".")).with_suffix(".lean"))}
            roots.append(name)
    require(len(libraries) == LIBRARY_COUNT and len(roots) == ROOT_COUNT,
            "The pinned library/root inventory changed")
    shards = [{"id": f"{start // SHARD_SIZE:02d}", "roots": roots[start:start + SHARD_SIZE]}
              for start in range(0, len(roots), SHARD_SIZE)]
    require([name for shard in shards for name in shard["roots"]] == roots,
            "Shard coverage is not exhaustive")
    return {"schema": "erh-registered-source-inventory-v1", "sourceCommit": SOURCE_COMMIT,
            "libraryCount": len(libraries), "rootCount": len(roots),
            "libraries": libraries, "owners": owners, "shards": shards}


def command(arguments, cwd, env, log, deadline):
    arguments = [str(arg) for arg in arguments]
    log.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    with log.open("wb") as stream:
        process = subprocess.Popen(arguments, cwd=cwd, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            while process.poll() is None:
                if time.monotonic() >= deadline:
                    raise TimeoutError("Hosted stage budget exhausted: " + log.name)
                try:
                    process.wait(timeout=min(30, deadline-time.monotonic()))
                except subprocess.TimeoutExpired:
                    print(f"{log.name}: running {int(time.monotonic()-started)}s; "
                          f"{log.stat().st_size} log bytes", flush=True)
            if process.returncode:
                print(log.read_text(errors="replace")[-16000:], flush=True)
                raise RuntimeError(f"{log.name}: exit {process.returncode}")
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
    return {"arguments": arguments, "exitCode": 0, "seconds": time.monotonic()-started,
            "logSha256": digest(log)}


def materialize_sources(repo, env, out, deadline):
    script = repo / "verification/stable-discriminant23-frontier/fetch_landau.py"
    for index, relative in enumerate((None,
            "verification/stable-gaussian-pair-upstream/source-inputs.json",
            "verification/stable-gaussian-pair-landau/source-inputs.json")):
        arguments = [sys.executable, script]
        if relative is not None:
            arguments += ["--manifest", repo / relative]
        command(arguments, repo, env, out / f"materialize-pinned-source-{index}.log", deadline)


def fresh_module_objects(object_roots, requested_roots):
    """Enumerate actual freshly emitted project/GRH objects, not their dependencies' caches."""
    emitted = {}
    for object_root in object_roots:
        for obj in sorted(object_root.rglob("*.olean")):
            name = ".".join(obj.relative_to(object_root).with_suffix("").parts)
            require(name not in emitted, "Two fresh objects claim the same module: " + name)
            emitted[name] = obj
    require(set(requested_roots) <= set(emitted), "Some requested roots have no replay owner")
    return emitted


def object_family(obj):
    """Hash the complete Lean object family without following symlinks."""
    obj = Path(obj)
    require(obj.is_absolute() and obj.suffix == ".olean", "Invalid fresh object path")
    members = []
    for path in (obj, Path(str(obj) + ".private"), Path(str(obj) + ".server")):
        require(not path.is_symlink() and all(not parent.is_symlink() for parent in path.parents),
                "Symlink in fresh object family: " + str(path))
        if path.exists():
            require(path.is_file(), "Non-file member in fresh object family: " + str(path))
            members.append(path)
    require(obj in members, "Missing fresh base object: " + str(obj))
    return {str(path): digest(path) for path in members}


def object_record(obj):
    family = object_family(obj)
    return {"object": str(obj), "sha256": family[str(obj)], "objectFiles": family}


def validate_declaration_audit(audit, audited_modules):
    require(audit.get("accepted") is True and audit.get("rootModules") == audited_modules and
            audit.get("allTransitivePrivateBodiesLoaded") is True and
            set(audit.get("actualAxioms", [])) <= ALLOWED_AXIOMS and
            audit.get("additionalAxioms") == [],
            "Declaration audit did not accept every freshly built project/GRH module")


def run(args):
    repo, out = args.repo.resolve(), args.out.resolve()
    require(not out.exists(), "Evidence directory must start absent")
    out.mkdir(parents=True)
    state = {"schema": "erh-full-registered-shard-v1", "accepted": False,
             "sourceCommit": SOURCE_COMMIT, **campaign(), "shard": args.shard,
             "previousObjectsUsed": False, "cacheDownloads": False}
    started = time.monotonic()
    deadline = started + args.time_budget_seconds
    root_build = repo / ".lake/build"
    grh_build = repo / ".lake/packages/GRH/grh-compact/.lake/build"
    save(out / "status.json", state)
    try:
        check_config(repo)
        selected = inventory(repo)
        matches = [shard for shard in selected["shards"] if shard["id"] == args.shard]
        require(len(matches) == 1, "Unknown or repeated shard")
        roots = matches[0]["roots"]
        state["requestedRoots"] = roots
        save(out / "registered-source-inventory.json", selected)
        foundation = verify_fresh_environment(repo, args.foundation_receipt, args.dependency_objects)
        state["foundation"] = foundation
        require(not root_build.exists(), "Project build directory predates this source rebuild")
        packages = check_config(repo)
        for package in packages:
            destination = repo / ".lake/packages" / package["name"] / (package.get("subDir") or "") / ".lake/build"
            require(not destination.exists(), "Package build directory predates this shard")
            if package["name"] != "GRH":
                shutil.copytree(args.dependency_objects / "package-builds" / package["name"], destination)
        widget_assets = args.dependency_objects / "package-assets/proofwidgets/widget"
        require((widget_assets / "js/lake.trace").is_file(), "Fresh widget assets are missing")
        shutil.copytree(widget_assets, repo / ".lake/packages/proofwidgets/widget", dirs_exist_ok=True)
        state["emptyProjectBuildVerified"] = True
        env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1", LEAN_NUM_THREADS="2")
        # Avoid carrying an unrelated interactive session search path into Lake.
        env.pop("LEAN_PATH", None)
        materialize_sources(repo, env, out, deadline)
        for name in roots:
            source = repo / selected["owners"][name]["source"]
            require(source.is_file() and not source.is_symlink(), "Registered source absent: " + name)
        state["sources"] = {name: {**selected["owners"][name],
                                   "sha256": digest(repo / selected["owners"][name]["source"])}
                            for name in roots}
        save(out / "status.json", state)
        # A target is explicitly selected for every registered root. Lake keeps
        # scheduling independent work after failures unless --fail-fast is set;
        # this runner intentionally does not set that flag.
        state["sourceBuild"] = command(
            ["lake", "--no-cache", "--rehash", "build", *["+" + name for name in roots]],
            repo, env, out / "registered-source-build.log", deadline - 5400)
        search = subprocess.check_output(["lake", "--no-cache", "env", "printenv", "LEAN_PATH"],
                                         cwd=repo, env=env, text=True).strip()
        # Lake paths may be relative to the proof checkout; make every path
        # absolute before running standalone audit/replay commands.
        paths = [str((repo / path).resolve()) if not Path(path).is_absolute() else path
                 for path in search.split(os.pathsep) if path]
        env.update(LEAN_SYSROOT=foundation["leanPrefix"], LEAN_PATH=os.pathsep.join(paths))
        lean = Path(foundation["leanPrefix"]) / "bin/lean"
        proof_objects = root_build / "lib/lean"
        state["rootObjects"] = {}
        for name in roots:
            obj = proof_objects / Path(*name.split(".")).with_suffix(".olean")
            require(obj.is_file(), "No fresh object for requested root: " + name)
            state["rootObjects"][name] = {str(path.relative_to(proof_objects)): digest(path)
                for path in (obj, Path(str(obj)+".private"), Path(str(obj)+".server")) if path.is_file()}
        # Include every freshly compiled dependency owner, even if none of its
        # declarations is referenced by a requested root's proof. A private
        # unused axiom in such a module must not disappear from this audit.
        object_roots = (proof_objects, grh_build / "lib/lean")
        emitted = fresh_module_objects(object_roots, roots)
        audited_modules = sorted(emitted)
        state["freshReplayObjects"] = {name: object_record(obj) for name, obj in emitted.items()}
        state.update(declarationAuditScope=DECLARATION_SCOPE,
                     auditedFreshModules=audited_modules,
                     auditedFreshModuleCount=len(audited_modules))
        audit_inventory = out / "fresh-module-audit-inventory.json"
        save(audit_inventory, {
            "schema": "erh-fresh-module-audit-inventory-v1",
            "scope": DECLARATION_SCOPE,
            "requestedRoots": roots,
            "auditedFreshModules": audited_modules,
            "freshReplayObjects": state["freshReplayObjects"],
        })
        state["freshModuleAuditInventorySha256"] = digest(audit_inventory)
        state["independentReplays"] = {}
        save(out / "status.json", state)
        module = "FullRebuildShard" + args.shard
        aggregate = out / (module + ".lean")
        aggregate.write_text("\n".join("import " + name for name in audited_modules) + "\n")
        aggregate_object = out / (module + ".olean")
        env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
        flags = [lean, "-j1", "-M12000", "--tstack=65536"]
        state["aggregateCompilation"] = command(
            [*flags, "--root=" + str(out), "-o", aggregate_object, aggregate],
            repo, env, out / "aggregate-build.log", deadline)
        command([*flags, "--root=" + str(HERE), "-o", out / "FullRebuildAudit.olean",
                 HERE / "FullRebuildAudit.lean"], repo, env, out / "auditor-build.log", deadline)
        root_list = out / "fresh-modules.txt"
        root_list.write_text("\n".join(audited_modules) + "\n")
        env["ERH_ROOT_MODULES_FILE"] = str(root_list)
        report = out / "declaration-audit.json"
        driver = out / "AuditRegisteredSources.lean"
        driver.write_text(f"import {module}\nimport FullRebuildAudit\n\n" +
                          "#full_rebuild_audit " + json.dumps(str(report)) + "\n")
        state["declarationAudit"] = command([*flags, driver], repo, env,
                                            out / "declaration-audit.log", deadline)
        audit = json.loads(report.read_text())
        validate_declaration_audit(audit, audited_modules)
        state["declarationAuditCounts"] = {
            "ownedDeclarations": len(audit["rootDeclarations"]),
            "reachableDeclarations": audit["reachableDeclarations"],
            "reachableTheorems": audit["reachableTheorems"],
            "traversedEdges": audit["traversedEdges"],
        }
        # replayFromImports checks the declarations OWNED by its target module;
        # applying it only to an import-only aggregate would check no proofs.
        # Replay each actual freshly emitted project/dependency module instead.
        save(out / "status.json", state)
        for name, obj in emitted.items():
            replay_env = dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj))
            replay_log = out / "replays" / (name + ".log")
            execution = command(
                [*flags, repo / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"],
                repo, replay_env, replay_log, deadline)
            require(replay_log.read_text().splitlines().count(f"KERNEL_REPLAY {name}") == 1,
                    "Independent exact-object replay did not complete: " + name)
            replayed_family = object_family(obj)
            require(replayed_family[str(obj)] == state["freshReplayObjects"][name]["sha256"],
                    "Replay changed its input object: " + name)
            require(replayed_family == state["freshReplayObjects"][name]["objectFiles"],
                    "Replay changed its input object family: " + name)
            state["independentReplays"][name] = execution
            save(out / "status.json", state)
        check_config(repo)
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "*.lean", "*.toml",
                        "lean-toolchain", "lake-manifest.json"], cwd=repo, check=True)
        for name, record in state["sources"].items():
            require(digest(repo / record["source"]) == record["sha256"],
                    "Source changed after its compilation: " + name)
        for name, parts in state["rootObjects"].items():
            require(all(digest(proof_objects / path) == expected for path, expected in parts.items()),
                    "A checked root object or private sidecar changed: " + name)
        require(set(state["independentReplays"]) == set(emitted), "Incomplete fresh-module kernel replay")
        require(fresh_module_objects(object_roots, roots) == emitted,
                "Fresh module inventory changed after its declaration audit")
        for name, obj in emitted.items():
            require(object_family(obj) == state["freshReplayObjects"][name]["objectFiles"],
                    "Fresh object family changed after replay: " + name)
        require(digest(audit_inventory) == state["freshModuleAuditInventorySha256"],
                "Fresh module audit inventory changed")
        state.update(accepted=True, aggregateObjectSha256=digest(aggregate_object),
                     declarationAuditSha256=digest(report))
        save(out / "accepted.json", state)
    except BaseException:
        (out / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        state["elapsedSeconds"] = time.monotonic()-started
        save(out / "status.json", state)
        # These are this run's partial objects, retained for diagnosis only.
        # They are never consumed as inputs by another source-build shard.
        if root_build.is_dir():
            shutil.move(str(root_build), str(out / "fresh-project-build"))
        if grh_build.is_dir():
            shutil.move(str(grh_build), str(out / "fresh-GRH-build"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("inventory", "build"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--shard")
    parser.add_argument("--foundation-receipt", type=Path)
    parser.add_argument("--dependency-objects", type=Path)
    parser.add_argument("--time-budget-seconds", type=int, default=19800)
    args = parser.parse_args()
    if args.command == "inventory":
        value = inventory(args.repo)
        save(args.out, value)
        matrix = {"include": [{"shard": item["id"]} for item in value["shards"]]}
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
                stream.write("matrix=" + json.dumps(matrix, separators=(",", ":")) + "\n")
        print(json.dumps({"libraries": value["libraryCount"], "roots": value["rootCount"],
                          "shards": len(value["shards"])}))
        return
    require(args.shard and args.foundation_receipt and args.dependency_objects,
            "The source build needs its shard and exact same-run foundation")
    def interrupted(signum, _frame):
        raise RuntimeError(f"Source rebuild interrupted by signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    run(args)


if __name__ == "__main__":
    main()
