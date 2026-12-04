"""Validate or replay the frozen quartic Linux canary in an isolated directory."""

import argparse
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
PLAN = HERE / "plan-canary.json"
DRIVER = HERE / "ReplayOne.lean"
AUDIT = HERE / "CanaryExpected.lean"
OVERLAYS = HERE / "source-overlays.zip"
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\r\n]+)")
STATEMENT = re.compile(r"(?m)^theorem (\w+) : (.*?) := by(?:\s|$)")
AXIOM_REPORT = re.compile(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
TOOLCHAIN_MODULES = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Qq", "Aesop",
                     "LeanSearchClient", "ProofWidgets", "Plausible", "ImportGraph", "Cli"}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPLAY_MEMORY_CAPS = (5000, 7500, 10000)
KERNEL_MEMORY = re.compile(r"(?m)^.+:\d+:\d+: error: while replaying declaration '[^'\r\n]+':\n"
                           r"\(kernel\) excessive memory consumption detected[ \t]*$")


class LeanExitError(RuntimeError):
    def __init__(self, exit_code, log):
        super().__init__(f"Lean exited {exit_code}: {log}")
        self.exit_code = exit_code


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def imports(contents):
    return {name for clause in IMPORT.findall(contents.decode("utf-8-sig"))
            for name in clause.split("--", 1)[0].split()}


def check_file(path, expected):
    if not path.is_file() or digest(path) != expected:
        raise ValueError(f"Unexpected file bytes: {path}")


def source_path(repo, relative):
    path = (repo / relative).resolve(strict=True)
    if not path.is_relative_to(repo):
        raise ValueError(f"Source escapes the checkout: {relative}")
    return path


def validate(repo):
    plan = json.loads(PLAN.read_text(encoding="utf-8"))
    archive = source_path(repo, plan["archive"]["path"])
    check_file(archive, plan["archive"]["sha256"])
    check_file(OVERLAYS, plan["overlaySha256"])
    check_file(DRIVER, plan["driverSha256"])
    check_file(AUDIT, plan["auditSourceSha256"])
    seen = set()
    sources = {}
    external = set()
    statements = []
    archived_modules = []
    with ZipFile(archive) as fixed, ZipFile(OVERLAYS) as adapted:
        if len(fixed.namelist()) != plan["archive"]["generatedCount"]:
            raise ValueError("Unexpected frozen archive scope.")
        expected_overlays = {row["bundleMember"] for row in plan["overlays"].values()}
        if set(adapted.namelist()) != expected_overlays or len(adapted.namelist()) != len(expected_overlays):
            raise ValueError("The portable overlay has missing or duplicate members.")
        for row in plan["modules"]:
            name = row["module"]
            if not MODULE.fullmatch(name) or name in seen:
                raise ValueError(f"Invalid or duplicate module: {name}")
            if member := row.get("archivePath"):
                if member != name.replace(".", "/") + ".lean":
                    raise ValueError(f"Unexpected archive member for {name}")
                original = fixed.read(member)
                archived_modules.append(name)
            else:
                original = source_path(repo, row["path"]).read_bytes()
            if sha256(original).hexdigest() != row["sourceSha256"]:
                raise ValueError(f"Original source digest changed: {name}")
            overlay = plan["overlays"].get(name)
            effective = adapted.read(overlay["bundleMember"]) if overlay else original
            if sha256(effective).hexdigest() != row["effectiveSourceSha256"]:
                raise ValueError(f"Effective source digest changed: {name}")
            imported = imports(effective)
            packages = {module for module in imported if module.split(".", 1)[0] in TOOLCHAIN_MODULES}
            dependencies = imported - packages
            if dependencies != set(row["imports"]) or not dependencies <= seen:
                raise ValueError(f"Exact source dependency order changed: {name}")
            external.update(packages)
            sources[name] = effective
            seen.add(name)
            if member:
                for statement in STATEMENT.finditer(effective.decode("utf-8")):
                    local, typ = statement.groups()
                    statements.append({"module": name, "name": f"QuarticKernel.KernelPrefixes.{local}",
                                       "type": typ, "sourceDeclarationSha256": sha256(
                                           statement.group(0).strip().encode()).hexdigest()})
    if len(sources) != 58 or len(archived_modules) != 6 or len(statements) != 20:
        raise ValueError("Canary scope changed.")
    if statements != plan["expectedTheorems"] or len({row["name"] for row in statements}) != len(statements):
        raise ValueError("The archived theorem declaration or expected theorem identity changed.")
    expected_lines = [*(f"import {name}" for name in archived_modules), "", "open QuarticKernel",
                      "open QuarticKernel.KernelPrefixes", ""]
    for statement in statements:
        name, typ = statement["name"], statement["type"]
        expected_lines.extend([f"#check ({name} : {typ})", f"#print axioms {name}"])
    if AUDIT.read_text(encoding="utf-8") != "\n".join(expected_lines) + "\n":
        raise ValueError("The Lean audit must check the original expected types and axiom names exactly.")
    return plan, sources, external


def capture(command, cwd, env, log):
    timer = Path("/usr/bin/time")
    if timer.is_file():
        command = [timer, "-v", "-o", log.with_suffix(".resources.txt"), *command]
    with log.open("wb") as output:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        print("\n".join(log.read_text(encoding="utf-8", errors="replace").splitlines()[-35:]), flush=True)
        raise LeanExitError(result.returncode, log)
    return log.read_text(encoding="utf-8")


def audit_axioms(output):
    reports = {}
    for name, raw in AXIOM_REPORT.findall(output):
        found = {part.strip() for part in raw.split(",") if part.strip()}
        if name in reports or found - STANDARD_AXIOMS:
            raise ValueError(f"Unexpected axiom report for {name}: {sorted(found)}")
        reports[name] = sorted(found)
    if "declaration uses `sorry`" in output:
        raise ValueError("Lean reported a sorry-dependent declaration.")
    return reports


def object_hashes(obj):
    return {path.name: digest(path) for path in (obj, *(Path(str(obj) + suffix)
            for suffix in (".private", ".server"))) if path.is_file()}


def replay_object(compiler, work, env, logs, module, obj, parts):
    attempts = []
    checkpoint = logs / f"{module}.replay-attempts.json"
    replay_env = dict(env, ERH_BATCH_MODULE=module, ERH_BATCH_OLEAN=str(obj))
    for cap in REPLAY_MEMORY_CAPS:
        if object_hashes(obj) != parts:
            raise ValueError(f"The compiled object changed before replay: {module}")
        log = logs / f"{module}.replay-M{cap}.log"
        try:
            output = capture([compiler, "-j1", f"-M{cap}", "--tstack=65536", DRIVER],
                             work, replay_env, log)
        except LeanExitError as failure:
            diagnostic = log.read_text(encoding="utf-8", errors="replace")
            only_kernel_memory = (failure.exit_code == 1 and KERNEL_MEMORY.search(diagnostic) is not None
                                  and len(re.findall(r"(?m)^.*\berror:", diagnostic)) == 1
                                  and f"KERNEL_REPLAY {module}" not in diagnostic.splitlines())
            attempts.append({"memoryMiB": cap, "tstackKiB": 65536, "exitCode": failure.exit_code,
                             "log": log.name, "logSha256": digest(log), "kernelMemoryFailure": only_kernel_memory})
            write_json(checkpoint, {"module": module, "objectFiles": parts, "attempts": attempts})
            if not only_kernel_memory or cap == REPLAY_MEMORY_CAPS[-1]:
                raise
            print(f"Retrying {module} after its kernel memory diagnostic at {cap} MiB.", flush=True)
            continue
        reported = f"KERNEL_REPLAY {module}" in output.splitlines()
        attempts.append({"memoryMiB": cap, "tstackKiB": 65536, "exitCode": 0,
                         "log": log.name, "logSha256": digest(log), "namedKernelReplay": reported})
        write_json(checkpoint, {"module": module, "objectFiles": parts, "attempts": attempts})
        if not reported or object_hashes(obj) != parts:
            raise RuntimeError(f"No matching independent kernel replay for {module}.")
        return log, attempts, checkpoint


def replay(repo, work, plan, sources):
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("The hosted replay requires Linux x86-64.")
    if work.exists():
        raise ValueError(f"Choose a new isolated replay directory: {work}")
    launcher = shutil.which("lean")
    if not launcher:
        raise RuntimeError("The pinned elan toolchain must be installed first.")
    prefix = Path(subprocess.check_output([launcher, "--print-prefix"], text=True, cwd=repo).strip())
    compiler = prefix / "bin/lean"
    version = subprocess.check_output([compiler, "--version"], text=True, cwd=repo).strip()
    if "Lean (version 4.35.0," not in version or plan["leanCommit"] not in version:
        raise RuntimeError(f"Unexpected Lean release: {version}")
    packages = repo / ".lake/packages"
    mathlib = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
    if mathlib != plan["mathlibCommit"]:
        raise RuntimeError(f"Unexpected Mathlib pin: {mathlib}")

    inputs = work / "sources"
    objects = work / "objects"
    receipts = work / "receipts"
    logs = work / "logs"
    for path in (inputs, objects, receipts, logs):
        path.mkdir(parents=True, exist_ok=True)
    package_libs = [package / ".lake/build/lib/lean" for package in sorted(packages.iterdir())]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(prefix),
               LEAN_PATH=os.pathsep.join(str(p) for p in (objects, *package_libs) if p.is_dir()))
    identity = {"lean": version, "leanSha256": digest(compiler), "mathlib": mathlib,
                "platform": "x86_64-linux-gnu", "lakeManifestSha256": digest(repo / "lake-manifest.json"),
                "planSha256": digest(PLAN), "archiveSha256": plan["archive"]["sha256"],
                "overlaySha256": plan["overlaySha256"], "driverSha256": digest(DRIVER)}
    accepted = {}
    for row in plan["modules"]:
        module = row["module"]
        rel = Path(*module.split("."))
        source = inputs / rel.with_suffix(".lean")
        obj = objects / rel.with_suffix(".olean")
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(sources[module])
        build_log = logs / f"{module}.build.log"
        print(f"[{len(accepted) + 1}/{len(sources)}] build and independently replay {module}", flush=True)
        build = capture([compiler, "-j1", "-M5000", "--tstack=65536", f"--root={inputs}", "-o", obj, source],
                        work, env, build_log)
        audit_axioms(build)
        parts = object_hashes(obj)
        if obj.name not in parts:
            raise RuntimeError(f"Lean did not emit the compiled object: {module}")
        replay_log, attempts, attempt_log = replay_object(compiler, work, env, logs, module, obj, parts)
        if digest(source) != row["effectiveSourceSha256"]:
            raise ValueError(f"Source or object changed during proof replay: {module}")
        accepted[module] = parts[obj.name]
        write_json(receipts / f"{module}.json", {**identity, "module": module,
                   "archivedSourceSha256": row["sourceSha256"], "sourceSha256": digest(source),
                   "objectSha256": parts[obj.name], "objectFiles": parts,
                   "dependencies": {dep: accepted[dep] for dep in row["imports"]},
                   "buildLogSha256": digest(build_log), "log": replay_log.name, "logSha256": digest(replay_log),
                   "replayMemoryMiB": attempts[-1]["memoryMiB"], "replayAttempts": attempts,
                   "replayAttemptsSha256": digest(attempt_log)})

    log = logs / "CanaryExpected.log"
    reports = audit_axioms(capture([compiler, "-j1", "-M5000", "--tstack=65536", AUDIT], work, env, log))
    if set(reports) != {row["name"] for row in plan["expectedTheorems"]}:
        raise ValueError("The independent compiled imports are missing expected canary axiom checks.")
    write_json(work / "accepted.json", {**identity, "auditSourceSha256": digest(AUDIT),
              "auditLogSha256": digest(log), "checkedTheoremCount": len(reports), "axioms": reports,
              "moduleObjectSha256": accepted})
    print(f"Accepted {len(accepted)} exact Linux modules and {len(reports)} expected theorem types with standard axioms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("plan", "mathlib-imports", "run"))
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    plan, sources, external = validate(repo)
    if args.action == "mathlib-imports":
        print("\n".join(sorted(name for name in external if name.split(".", 1)[0] == "Mathlib")))
    elif args.action == "run":
        if args.work is None:
            parser.error("run requires --work")
        replay(repo, args.work.resolve(), plan, sources)
    else:
        print(json.dumps({"foundationModules": 52, "generatedModules": list(sources)[52:],
                          "expectedTheorems": len(plan["expectedTheorems"]), "archiveSha256": plan["archive"]["sha256"],
                          "overlaySha256": plan["overlaySha256"], "auditSourceSha256": plan["auditSourceSha256"],
                          "leanStarted": False}, indent=2))


if __name__ == "__main__":
    main()
