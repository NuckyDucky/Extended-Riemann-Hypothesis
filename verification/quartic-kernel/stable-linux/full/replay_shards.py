"""Build and combine the exact Linux quartic archive with checked object receipts."""

import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import replay as checked


PLAN = HERE / "plan.json"
OVERLAYS = HERE / "source-overlays.zip"
FINAL_AUDIT = HERE / "FinalExpected.lean"
ROOTS = ("QuarticVerifiedKernel", "QuarticStageCertificate", "QuarticCrossAnalysis", "StageAudit", "QuarticDirectSign", "Smoke")
ARCHIVE_SHA256 = "368b22e8d4b058a9af28675765e31ee8c9767db94dab00f4fc05779999bc70cc"
GENERATED_COUNTS = {"KernelNumerics": 6705, "KernelPrefixes": 181, "KernelCells": 66}
MEMORY_ABORT = "lean::memory_exception: excessive memory consumption detected at 'interpreter'"


def json_at(path):
    return json.loads(path.read_text(encoding="utf-8"))


def canonical_sha(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def relative(module):
    if not checked.MODULE.fullmatch(module):
        raise ValueError(f"Invalid module name: {module}")
    return Path(*module.split("."))


def object_at(root, module):
    return (root / relative(module)).with_suffix(".olean")


def checked_graph(repo):
    plan = json_at(PLAN)
    archive = checked.source_path(repo, plan["archive"]["path"])
    checked.check_file(archive, ARCHIVE_SHA256)
    if plan["archive"]["sha256"] != ARCHIVE_SHA256 or tuple(plan["final"]["roots"]) != ROOTS:
        raise ValueError("The full plan changed the archived certificate or six final roots.")
    checked.check_file(OVERLAYS, plan["overlaySha256"])
    checked.check_file(checked.DRIVER, plan["replayDriverSha256"])
    checked.check_file(FINAL_AUDIT, plan["final"]["auditSourceSha256"])

    foundation = plan["foundation"]["modules"]
    matrix = {shard["id"]: shard["members"] for shard in plan["shards"]}
    final = plan["final"]["modules"]
    if (len(foundation), len(matrix), len(final)) != (52, 44, 102):
        raise ValueError("Unexpected foundation, matrix or final scope.")
    if len(plan["shards"]) != len(matrix) or any(not re.fullmatch(r"(?:prefix|cells)-\d{2}", name) for name in matrix):
        raise ValueError("The generated matrix has invalid or repeated job IDs.")

    foundation_names = {row["module"] for row in foundation}
    generated = [row for shard in matrix.values() for row in shard]
    generated_names = {row["module"] for row in generated}
    if len(generated_names) != len(generated) or Counter(name.split(".", 1)[0] for name in generated_names) != GENERATED_COUNTS:
        raise ValueError("Generated membership is incomplete or repeated.")
    if {row["module"] for row in final} & (foundation_names | generated_names):
        raise ValueError("The final handwritten list overlaps a producer.")

    rows = {}
    sources = {}
    external = {}
    found_overlays = set()
    with ZipFile(archive) as frozen, ZipFile(OVERLAYS) as adapted:
        expected_archive = {row["member"] for row in generated}
        expected_overlays = {row["bundleMember"] for row in plan["overlays"].values()}
        if len(frozen.namelist()) != len(expected_archive) or set(frozen.namelist()) != expected_archive:
            raise ValueError("The generated owners differ from the exact frozen archive.")
        if len(adapted.namelist()) != len(expected_overlays) or set(adapted.namelist()) != expected_overlays:
            raise ValueError("The source overlay bundle has missing or duplicate members.")

        def verify_phase(members, parents):
            available = set(parents)
            for row in members:
                module = row["module"]
                source_rel = relative(module).with_suffix(".lean").as_posix()
                if module in rows or not set(row["imports"]) <= available:
                    raise ValueError(f"Repeated module or unresolved direct project imports: {module}")
                member = row.get("member")
                overlay = plan["overlays"].get(module)
                if member:
                    if member != source_rel or overlay:
                        raise ValueError(f"Invalid generated source location or overlay: {module}")
                    original = frozen.read(member)
                else:
                    original = checked.source_path(repo, row["path"]).read_bytes()
                if sha256(original).hexdigest() != row["sourceSha256"]:
                    raise ValueError(f"The archived source hash changed: {module}")
                effective = original
                if overlay:
                    if (overlay["originalPath"] != row["path"] or overlay["originalSha256"] != row["sourceSha256"]
                            or overlay["bundleMember"] != "overlay/" + row["path"]):
                        raise ValueError(f"The compatibility source provenance changed: {module}")
                    effective = adapted.read(overlay["bundleMember"])
                    found_overlays.add(module)
                effective_hash = row.get("effectiveSourceSha256", row["sourceSha256"])
                if (sha256(effective).hexdigest() != effective_hash
                        or (overlay and overlay["stableSha256"] != effective_hash)):
                    raise ValueError(f"The effective source hash changed: {module}")
                imported = checked.imports(effective)
                package = {name for name in imported if name.split(".", 1)[0] in checked.TOOLCHAIN_MODULES}
                if imported - package != set(row["imports"]):
                    raise ValueError(f"The exact source import list changed: {module}")
                rows[module] = dict(row, effectiveSourceSha256=effective_hash)
                sources[module] = effective
                external[module] = sorted(package)
                available.add(module)

        verify_phase(foundation, set())
        for members in matrix.values():
            verify_phase(members, foundation_names)
        verify_phase(final, foundation_names | generated_names)
    if len(rows) != 7106 or found_overlays != plan["overlays"].keys():
        raise ValueError("The final graph or source overlay coverage is incomplete.")
    reachable = set()
    todo = list(ROOTS)
    while todo:
        name = todo.pop()
        if name not in reachable:
            reachable.add(name)
            todo.extend(rows[name]["imports"])
    if reachable != rows.keys():
        raise ValueError("The input graph includes modules outside the six archived roots.")
    return plan, rows, sources, external, foundation, matrix, final


def linux_runtime(repo, plan):
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("The archive producer and consumer require Linux x86-64.")
    launcher = shutil.which("lean")
    if not launcher:
        raise RuntimeError("The pinned elan toolchain is required.")
    prefix = Path(subprocess.check_output([launcher, "--print-prefix"], text=True, cwd=repo).strip())
    compiler = prefix / "bin/lean"
    version = subprocess.check_output([compiler, "--version"], text=True, cwd=repo).strip()
    if "Lean (version 4.35.0," not in version or plan["leanCommit"] not in version:
        raise RuntimeError(f"Unexpected Lean: {version}")
    packages = repo / ".lake/packages"
    mathlib = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
    if mathlib != plan["mathlibCommit"]:
        raise RuntimeError(f"Unexpected Mathlib: {mathlib}")
    commit = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    if "GITHUB_SHA" in os.environ and commit != os.environ["GITHUB_SHA"]:
        raise RuntimeError("The checked checkout differs from the GitHub workflow commit.")
    caches = [package / ".lake/build/lib/lean" for package in sorted(packages.iterdir())]
    libraries = tuple(p for p in (*caches, prefix / "lib/lean") if p.is_dir())
    identity = {"checkout": commit, "lean": version, "compilerSha256": checked.digest(compiler),
                "checkerSha256": checked.digest(prefix / "lib/lean/LeanChecker.olean"),
                "platform": "x86_64-linux-gnu", "mathlib": mathlib,
                "lakeManifestSha256": checked.digest(repo / "lake-manifest.json"),
                "planSha256": checked.digest(PLAN), "archiveSha256": ARCHIVE_SHA256,
                "overlaySha256": checked.digest(OVERLAYS), "driverSha256": checked.digest(checked.DRIVER),
                "canaryRunnerSha256": checked.digest(HERE.parent / "replay.py"),
                "shardRunnerSha256": checked.digest(Path(__file__).resolve())}
    return compiler, prefix, libraries, identity


@lru_cache(maxsize=None)
def package_hashes(libraries, module):
    for folder in libraries:
        obj = object_at(folder, module)
        if obj.is_file():
            return checked.object_hashes(obj)
    raise ValueError(f"The pinned package cache lacks a direct project import: {module}")


def stage_object_family(obj, target, parts):
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        raise ValueError(f"Multiple Linux producers supplied {target.name}.")
    for filename in parts:
        source = obj.with_name(filename)
        output = target.with_name(filename)
        if source.is_symlink() or output.exists():
            raise ValueError(f"An object family member is not a distinct regular file: {filename}")
        try:
            os.link(source, output)
        except OSError:
            shutil.copyfile(source, output)
    if checked.object_hashes(target) != parts:
        raise ValueError(f"Object family changed while staging: {target.name}")


def verify_bundle(path, role, expected, identity, inherited, rows, external, libraries, destination, foundation_hash):
    envelope = json_at(path / "bundle.json")
    manifest_hash = envelope["manifestSha256"]
    body = {key: value for key, value in envelope.items() if key != "manifestSha256"}
    if (canonical_sha(body) != manifest_hash or body["role"] != role or body["identity"] != identity
            or body["foundationManifestSha256"] != foundation_hash):
        raise ValueError(f"Incompatible Linux proof bundle: {role}")
    names = [row["module"] for row in expected]
    if body["topologicalModules"] != names or set(body["receipts"]) != set(names):
        raise ValueError(f"The bundle does not own exactly its assigned modules: {role}")
    accepted = {}
    accepted_receipts = {}
    stored_parts = set()
    for module in names:
        row = rows[module]
        receipt_path = path / "receipts" / f"{module}.json"
        receipt = json_at(receipt_path)
        receipt_digest = checked.digest(receipt_path)
        current = {**inherited, **accepted}
        expected_edges = {dep: current[dep] for dep in row["imports"]}
        expected_packages = {dep: package_hashes(libraries, dep) for dep in external[module]}
        if (receipt_digest != body["receipts"][module] or receipt["module"] != module
                or receipt["identity"] != identity or receipt["dependencies"] != expected_edges
                or receipt["packageImports"] != expected_packages
                or receipt["archivedSourceSha256"] != row["sourceSha256"]
                or receipt["sourceSha256"] != row["effectiveSourceSha256"]):
            raise ValueError(f"Mismatched source or dependency receipt: {module}")
        obj = object_at(path / "objects", module)
        parts = checked.object_hashes(obj)
        if not parts or parts != receipt["objectFiles"] or parts.get(obj.name) != receipt["objectSha256"]:
            raise ValueError(f"Mismatched Linux object family: {module}")
        if any(obj.with_name(filename).is_symlink() for filename in parts):
            raise ValueError(f"The bundle contains a linked object family: {module}")
        stored_parts.update(obj.with_name(filename).relative_to(path / "objects") for filename in parts)
        with obj.open("rb") as stream:
            if identity["lean"].split("commit ", 1)[1].split(",", 1)[0].encode() not in stream.read(96):
                raise ValueError(f"Object file Lean release header differs: {module}")
        attempts = receipt["replayAttempts"]
        if (not attempts or tuple(step["memoryMiB"] for step in attempts) != checked.REPLAY_MEMORY_CAPS[:len(attempts)]
                or any(step["tstackKiB"] != 65536 for step in attempts)
                or any(step["exitCode"] != 1 or not step.get("kernelMemoryFailure") for step in attempts[:-1])):
            raise ValueError(f"Invalid kernel replay attempt sequence: {module}")
        success = attempts[-1]
        for attempt in attempts:
            name = f"{module}.replay-M{attempt['memoryMiB']}.log"
            if attempt["log"] != name:
                raise ValueError(f"Unexpected replay log name: {module}")
            checked.check_file(path / "logs" / name, attempt["logSha256"])
        success_log = path / "logs" / success["log"]
        if (success["exitCode"] != 0 or not success.get("namedKernelReplay")
                or f"KERNEL_REPLAY {module}" not in success_log.read_text(encoding="utf-8").splitlines()):
            raise ValueError(f"Independent replay marker missing: {module}")
        for attempt in receipt["buildAttempts"]:
            name = f"{module}.build-M{attempt['memoryMiB']}.log"
            if attempt["log"] != name:
                raise ValueError(f"Unexpected build log name: {module}")
            checked.check_file(path / "logs" / name, attempt["logSha256"])
        if receipt["buildAttempts"][-1]["exitCode"] != 0:
            raise ValueError(f"Successful build receipt missing: {module}")
        if destination is not None:
            stage_object_family(obj, object_at(destination, module), parts)
        accepted[module] = receipt["objectSha256"]
        accepted_receipts[module] = receipt_digest
    actual_parts = {item.relative_to(path / "objects") for item in (path / "objects").rglob("*.olean*") if item.is_file()}
    if actual_parts != stored_parts:
        raise ValueError(f"Unexpected or missing object files in bundle: {role}")
    return accepted, accepted_receipts, manifest_hash


def build_module(compiler, source_root, work, env, logs, module, source, obj):
    caps = (7500, 10000) if module.startswith("KernelPrefixes.") else (5000, 7500)
    attempts = []
    for cap in caps:
        log = logs / f"{module}.build-M{cap}.log"
        try:
            output = checked.capture([compiler, "-j1", f"-M{cap}", "--tstack=65536", f"--root={source_root}",
                                      "-o", obj, source], work, env, log)
        except checked.LeanExitError as failure:
            diagnostic = log.read_text(encoding="utf-8", errors="replace")
            memory = (failure.exit_code in (-6, 134) and MEMORY_ABORT in diagnostic
                      and not re.search(r"(?m)^.*\berror:", diagnostic))
            attempts.append({"memoryMiB": cap, "log": log.name, "logSha256": checked.digest(log),
                             "exitCode": failure.exit_code, "typedInterpreterMemoryFailure": memory})
            checked.write_json(logs / f"{module}.build-attempts.json", attempts)
            if not memory or cap == caps[-1]:
                raise
            for part in (obj, Path(str(obj) + ".private"), Path(str(obj) + ".server")):
                part.unlink(missing_ok=True)
        else:
            checked.audit_axioms(output)
            attempts.append({"memoryMiB": cap, "log": log.name, "logSha256": checked.digest(log), "exitCode": 0})
            checked.write_json(logs / f"{module}.build-attempts.json", attempts)
            return attempts


def compile_phase(work, team, rows, sources, external, compiler, prefix, libraries, identity, accepted, imported_objects):
    sources_dir = work / "sources"
    objects = work / "objects"
    logs = work / "logs"
    receipts = work / "receipts"
    for path in (sources_dir, objects, logs, receipts):
        path.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(prefix),
               LEAN_PATH=os.pathsep.join(str(p) for p in (objects, *imported_objects, *libraries)))
    proofs = {}
    for index, row in enumerate(team, start=1):
        name = row["module"]
        source = (sources_dir / relative(name)).with_suffix(".lean")
        obj = object_at(objects, name)
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(sources[name])
        expected_source = rows[name]["effectiveSourceSha256"]
        checked.check_file(source, expected_source)
        print(f"[{index}/{len(team)}] build and independently replay {name}", flush=True)
        build = build_module(compiler, sources_dir, work, env, logs, name, source, obj)
        parts = checked.object_hashes(obj)
        if obj.name not in parts:
            raise ValueError(f"No compiled Linux object for {name}.")
        _, attempts, _ = checked.replay_object(compiler, work, env, logs, name, obj, parts)
        checked.check_file(source, expected_source)
        record = {"identity": identity, "module": name, "archivedSourceSha256": row["sourceSha256"],
                  "sourceSha256": expected_source, "objectSha256": parts[obj.name],
                  "objectFiles": parts, "buildAttempts": build, "replayAttempts": attempts,
                  "dependencies": {dep: accepted[dep] for dep in row["imports"]},
                  "packageImports": {dep: package_hashes(libraries, dep) for dep in external[name]}}
        accepted[name] = parts[obj.name]
        receipt = receipts / f"{name}.json"
        checked.write_json(receipt, record)
        proofs[name] = checked.digest(receipt)
    return proofs, env


def run(action, repo, work, graph, shard, foundation_dir, shard_dir):
    plan, rows, sources, external, foundation, matrix, final = graph
    compiler, prefix, libraries, identity = linux_runtime(repo, plan)
    if work.exists():
        raise ValueError(f"Use a clean isolated build directory: {work}")
    work.mkdir(parents=True)
    accepted = {}
    all_receipts = {}
    incoming_bundles = {}
    foundation_hash = None
    import_roots = (foundation_dir / "objects",) if action == "shard" else ()
    if action != "foundation":
        destination = work / "objects" if action == "final" else None
        accepted, all_receipts, foundation_hash = verify_bundle(foundation_dir, "foundation", foundation, identity,
                                                               {}, rows, external, libraries, destination, None)
        incoming_bundles["foundation"] = foundation_hash
    if action == "final":
        expected_names = {f"quartic-435-linux-shard-{identity['checkout']}-{key}" for key in matrix}
        if {entry.name for entry in shard_dir.iterdir()} != expected_names:
            raise ValueError("Missing or unexpected generated shard artifacts.")
        inherited = dict(accepted)
        for key, members in matrix.items():
            folder = shard_dir / f"quartic-435-linux-shard-{identity['checkout']}-{key}"
            output, proofs, bundle = verify_bundle(folder, key, members, identity, inherited, rows, external,
                                                   libraries, work / "objects", foundation_hash)
            if output.keys() & accepted.keys():
                raise ValueError(f"A generated module has two verified producers: {key}")
            accepted.update(output)
            all_receipts.update(proofs)
            incoming_bundles[key] = bundle
        if len(accepted) != 7004:
            raise ValueError("The final import tree requires the 52 foundation and all 6952 generated modules.")

    role = shard if action == "shard" else action
    team = matrix[shard] if action == "shard" else foundation if action == "foundation" else final
    proofs, env = compile_phase(work, team, rows, sources, external, compiler, prefix, libraries, identity, accepted,
                               import_roots)
    body = {"role": role, "identity": identity, "foundationManifestSha256": foundation_hash,
            "topologicalModules": list(proofs), "receipts": proofs}
    checked.write_json(work / "bundle.json", {**body, "manifestSha256": canonical_sha(body)})
    if action == "final":
        log = work / "logs/FinalExpected.log"
        output = checked.capture([compiler, "-j1", "-M10000", "--tstack=65536", FINAL_AUDIT], work, env, log)
        reports = checked.audit_axioms(output)
        required = plan["final"]
        stage_pass = "Passed transitive axiom checks for 41 analytic and 13 numerical theorems."
        stage_logs = [path.read_text(encoding="utf-8") for path in (work / "logs").glob("StageAudit.build-M*.log")]
        if (set(reports) != set(required["explicitTypeAuditNames"])
                or f"FINAL_QUARTIC_AXIOM_AUDIT {required['auditTheoremCount']}" not in output
                or not any(stage_pass in stage for stage in stage_logs)):
            raise ValueError("The final exact archived audit signatures or axiom gates are missing.")
        all_receipts.update(proofs)
        if len(accepted) != 7106 or accepted.keys() != rows.keys() or accepted.keys() != all_receipts.keys():
            raise ValueError("The final consumed object and receipt graph is incomplete.")
        for module in proofs:
            obj = object_at(work / "objects", module)
            stage_object_family(obj, object_at(work / "final-objects", module), checked.object_hashes(obj))
        merged = {"inputBundles": incoming_bundles, "objects": accepted, "receipts": all_receipts}
        checked.write_json(work / "accepted.json", {"identity": identity, "roots": ROOTS, "modules": len(accepted),
                           "mergedGraphSha256": canonical_sha(merged), "mergedGraph": merged,
                           "newHandwrittenObjectDirectory": "final-objects",
                           "axiomAuditTheoremCount": required["auditTheoremCount"], "explicitAxioms": reports,
                           "auditLogSha256": checked.digest(log)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "matrix", "mathlib-imports", "foundation", "shard", "final"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--phase", choices=("foundation", "shard", "final"))
    parser.add_argument("--shard")
    parser.add_argument("--foundation", type=Path)
    parser.add_argument("--shards", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    graph = checked_graph(repo)
    plan, rows, _, external, foundation, matrix, _ = graph
    if args.action == "matrix":
        print(json.dumps({"include": [{"id": key} for key in matrix]}, separators=(",", ":")))
    elif args.action == "plan":
        print(json.dumps({"platform": "x86_64-linux-gnu", "foundation": len(foundation), "matrixJobs": len(matrix),
                          "generated": sum(len(part) for part in matrix.values()), "final": len(plan["final"]["modules"]),
                          "roots": ROOTS, "axiomAuditTheorems": plan["final"]["auditTheoremCount"],
                          "planSha256": checked.digest(PLAN), "leanStarted": False}, indent=2))
    elif args.action == "mathlib-imports":
        names = [row["module"] for row in foundation]
        if args.phase == "shard":
            names.extend(row["module"] for row in matrix[args.shard])
        if args.phase == "final":
            names = list(rows)
        print("\n".join(sorted({dep for name in names for dep in external[name] if dep.split(".", 1)[0] == "Mathlib"})))
    else:
        if args.work is None or (args.action != "foundation" and args.foundation is None):
            parser.error("a clean --work path and the stage's --foundation artifact are required")
        if args.action == "shard" and args.shard not in matrix:
            parser.error("--shard must name an exact matrix assignment")
        if args.action == "final" and args.shards is None:
            parser.error("final requires --shards")
        run(args.action, repo, args.work.resolve(), graph, args.shard, args.foundation, args.shards)


if __name__ == "__main__":
    main()
