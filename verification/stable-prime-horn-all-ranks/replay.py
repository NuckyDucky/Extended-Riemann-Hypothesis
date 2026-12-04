"""Reconstruct and independently replay the isolated stable Prime Horn area scopes."""

import argparse
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile


HERE = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CORE_IMPORTS = {"Init", "Lean", "Std"}
AXIOM_REPORT = re.compile(r"'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def command_output(command, cwd, *, env=None):
    return subprocess.check_output(command, cwd=cwd, env=env).decode("utf-8").strip()


def git_bytes(repo, ref, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{ref}:{path}"])


def verify_payload(repo):
    plan = read(HERE / "plan.json")
    input_file = HERE / "pinned-inputs.json"
    if digest(input_file) != plan["pinnedInputsSha256"]:
        raise ValueError("The pinned proof input list changed.")
    inputs = read(input_file)
    base = plan["publicProofBase"]
    for path, key in (("lakefile.toml", "lakeConfigurationSha256"), ("lake-manifest.json", "lakeManifestSha256")):
        if sha256(git_bytes(repo, base, path)).hexdigest() != plan[key]:
            raise ValueError(f"Pinned public proof base cannot reproduce {path}.")
    if git_bytes(repo, base, "lean-toolchain").decode().strip() != plan["toolchain"]:
        raise ValueError("The release toolchain changed.")
    for script, field in (("ReplayOne.lean", "replayDriverSha256"), ("AuditImports.lean", "importAuditSha256")):
        if digest(HERE / script) != plan[field]:
            raise ValueError(f"The reviewed Lean helper {script} changed.")

    saw = set(inputs["mathlibImports"])

    def check_order(name, imports):
        missing = [dep for dep in imports if dep not in saw and dep.split(".")[0] not in CORE_IMPORTS]
        if missing:
            raise ValueError(f"The next source {name} has unresolved earlier inputs: {missing}")
        saw.add(name)

    for name, row in inputs["publicSources"].items():
        check_order(name, row["imports"])
    windows = HERE / "windows-receipts"
    retained_modules = {row["module"] for row in plan["modules"]}
    if len(retained_modules) != len(plan["modules"]) or set(inputs["publicSources"]) & retained_modules:
        raise ValueError("The plan must have exactly one source owner per module.")
    for row in plan["modules"]:
        name = row["module"]
        check_order(name, row["imports"])
        path = HERE / row["isolatedSource"]
        original = git_bytes(repo, plan["archiveCommit"], row["source"])
        if (sha256(original).hexdigest() != row["upstreamSha256"]
                or digest(path) != row["stableSha256"]):
            raise ValueError(f"Unexpected original or scoped source bytes for {name}.")
        old = original.splitlines(keepends=True)
        new = path.read_bytes().splitlines(keepends=True)
        for block in row["retainedSourceBlocks"]:
            i, j, n = block["archiveStart"] - 1, block["effectiveStart"] - 1, block["lineCount"]
            checked = b"".join(old[i:i + n])
            if checked != b"".join(new[j:j + n]) or sha256(checked).hexdigest() != block["sha256"]:
                raise ValueError(f"Original retained source block changed in {name}.")
        kernel = windows / f"{name}.replay.log"
        if (digest(kernel) != row["windowsKernelLogSha256"]
                or f"KERNEL_REPLAY {name}" not in kernel.read_text(encoding="utf-8").splitlines()
                or digest(windows / f"{name}.axioms.log") != row["windowsAxiomLogSha256"]):
            raise ValueError(f"The recorded Windows certificate for {name} changed.")
    return plan, inputs


def extract_public_base(repo, base, destination):
    destination.mkdir()
    command = ["git", "-C", repo, "archive", "--format=tar", base]
    with subprocess.Popen(command, stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            archive.extractall(destination, filter="data")
        if process.wait():
            raise RuntimeError("The exact public source archive could not be extracted.")


def logged(command, cwd, env, log):
    with log.open("wb") as stream:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        print("\n".join(log.read_text(encoding="utf-8", errors="replace").splitlines()[-18:]), file=sys.stderr)
        result.check_returncode()


def object_hashes(obj):
    return {part.name: digest(part)
            for part in (obj, Path(f"{obj}.private"), Path(f"{obj}.server")) if part.is_file()}


def validate_axioms(path, expected):
    text = path.read_text(encoding="utf-8")
    items = AXIOM_REPORT.findall(text)
    reports = {name: sorted(word.strip() for word in words.split(",") if word.strip()) for name, words in items}
    if (len(reports) != len(items) or reports != expected
            or any(set(found) - STANDARD_AXIOMS for found in reports.values())
            or "declaration uses `sorry`" in text):
        raise ValueError(f"The named standard-axiom reports did not match in {path.name}.")
    return reports


def replay(repo, work, plan, inputs, memory):
    work.mkdir(parents=True, exist_ok=False)
    base, objects, logs = (work / name for name in ("public-base", "scoped-objects", "logs"))
    objects.mkdir()
    logs.mkdir()
    extract_public_base(repo, plan["publicProofBase"], base)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH"):
        env.pop(key, None)
    prefix = Path(command_output(["elan", "run", plan["toolchain"], "lean", "--print-prefix"], base, env=env))
    lean, lake = prefix / "bin/lean", prefix / "bin/lake"
    env.update(LEAN_SYSROOT=str(prefix), PATH=os.pathsep.join((str(prefix / "bin"), env["PATH"])))
    version = command_output([lean, "--version"], base, env=env)
    if "Lean (version 4.35.0, x86_64-unknown-linux-gnu," not in version or plan["leanCommit"] not in version:
        raise ValueError(f"The replay requires the pinned Lean release on Linux x86-64: {version}")
    config = base / "lakefile.toml"
    original = config.read_bytes()
    if sha256(original).hexdigest() != plan["lakeConfigurationSha256"]:
        raise ValueError("The isolated Lake configuration is not the pinned public base.")
    # Widen the existing per-process budgets only in this disposable checkout.
    effective = re.sub(rb"(?m)^moreLeanArgs[ \t]*=[ \t]*\[[^\r\n]+\]",
                       lambda match: re.sub(rb'"-M[0-9]+"', f'"-M{memory}"'.encode(), match[0]), original)
    config.write_bytes(effective)
    manifest = base / inputs["landauInputManifest"]
    if digest(manifest) != inputs["landauInputManifestSha256"]:
        raise ValueError("The pinned Landau source manifest changed.")
    source_manifest = read(manifest)
    landau = source_manifest["upstream"]
    if (landau["repository"], landau["commit"]) != (inputs["landauRepository"], inputs["landauCommit"]):
        raise ValueError("Unexpected Landau source pin.")
    needed = set(inputs["landauSources"])
    source_manifest["upstreamProofs"] = [row for row in source_manifest["upstreamProofs"] if row["module"] in needed]
    if {row["module"] for row in source_manifest["upstreamProofs"]} != needed:
        raise ValueError("The pinned manifest is missing a required Landau proof source.")
    selected_manifest = work / "landau-source-scope.json"
    save(selected_manifest, source_manifest)
    fetch = manifest.with_name("fetch_landau.py")
    logged([sys.executable, fetch, "--manifest", selected_manifest], base, env, logs / "pinned-fetched-sources.log")
    for name, row in inputs["publicSources"].items():
        if digest(base / row["source"]) != row["sha256"]:
            raise ValueError(f"The public proof source for {name} changed.")
    header_sources = [(name, base / row["source"], row["imports"]) for name, row in inputs["publicSources"].items()]
    header_sources.extend((row["module"], HERE / row["isolatedSource"], row["imports"]) for row in plan["modules"])
    headers = work / "import-headers.tsv"
    headers.write_text("".join(f"{name}\t{src}\t{' '.join(deps)}\n" for name, src, deps in header_sources),
                       encoding="utf-8", newline="\n")
    header_log = logs / "import-headers.log"
    logged([lean, "-j1", f"-M{memory}", "--run", HERE / "AuditImports.lean", headers], base, env, header_log)
    if header_log.read_text(encoding="utf-8").splitlines() != [f"CHECKED_IMPORT_HEADERS {len(header_sources)}"]:
        raise ValueError("Lean did not confirm the complete pinned import order.")

    logged([lake, "exe", "cache", "get", *inputs["mathlibImports"]], base, env, logs / "Mathlib.log")
    mathlib = command_output(["git", "rev-parse", "HEAD"], base / ".lake/packages/mathlib", env=env)
    if mathlib != plan["mathlibCommit"] or digest(base / "lake-manifest.json") != plan["lakeManifestSha256"]:
        raise ValueError("The dependencies differ from the pinned public manifest.")
    public_objects = base / ".lake/build/lib/lean"
    suppliers = {}
    for index, name in enumerate(inputs["publicSources"], 1):
        print(f"[public {index}/{len(inputs['publicSources'])}] {name}", flush=True)
        logged([lake, "build", "--no-build", f"+{name}:deps"], base, env, logs / f"{name}.deps.log")
        logged([lake, "build", f"+{name}:olean"], base, env, logs / f"{name}.build.log")
        obj = (public_objects / Path(*name.split("."))).with_suffix(".olean")
        trace = read(obj.with_suffix(".trace"))
        if trace["synthetic"] or not obj.is_file():
            raise ValueError(f"{name} did not produce a native public proof object.")
        suppliers[name] = object_hashes(obj)

    search = command_output([lake, "env", "printenv", "LEAN_PATH"], base, env=env)
    env["LEAN_PATH"] = os.pathsep.join((str(objects), search))
    receipts = {}
    driver = HERE / "ReplayOne.lean"
    identity = {"lean": version, "compilerSha256": digest(lean), "mathlib": mathlib,
                "lakeConfigurationSha256": sha256(effective).hexdigest(),
                "importHeaderLogSha256": digest(header_log),
                "publicLakeConfigurationSha256": plan["lakeConfigurationSha256"],
                "publicProofBase": plan["publicProofBase"], "planSha256": digest(HERE / "plan.json")}
    for index, row in enumerate(plan["modules"], 1):
        module = row["module"]
        source = HERE / row["isolatedSource"]
        obj = objects / f"{module}.olean"
        if (public_objects / obj.name).exists():
            raise ValueError(f"A public build unexpectedly supplied the isolated name {module}.")
        build_log, kernel_log = (logs / f"{module}.{label}.log" for label in ("build", "replay"))
        print(f"[isolated {index}/{len(plan['modules'])}] {module}", flush=True)
        args = [lean, "-j1", f"-M{memory}", "--tstack=65536"]
        logged([*args, f"--root={source.parent}", "-o", obj, source], base, env, build_log)
        axioms = validate_axioms(build_log, row["namedAxioms"])
        parts = object_hashes(obj)
        if obj.name not in parts:
            raise ValueError(f"Lean did not emit {module}.")
        replay_env = dict(env, ERH_BATCH_MODULE=module, ERH_BATCH_OLEAN=str(obj))
        logged([*args, driver], base, replay_env, kernel_log)
        if (kernel_log.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {module}"]
                or object_hashes(obj) != parts or digest(source) != row["stableSha256"]):
            raise ValueError(f"The kernel replay did not match the selected source and object for {module}.")
        receipts[module] = {"sourceSha256": digest(source), "objects": parts, "axioms": axioms,
                            "publicDependencies": {dep: suppliers[dep] for dep in row["imports"] if dep in suppliers},
                            "isolatedDependencies": {dep: receipts[dep]["objects"] for dep in row["imports"] if dep in receipts},
                            "buildLogSha256": digest(build_log), "kernelLogSha256": digest(kernel_log)}
        save(work / "scoped-receipts.json", {**identity, "modules": receipts, "complete": False})
    save(work / "scoped-receipts.json", {**identity, "modules": receipts, "complete": True})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "replay"))
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--work", type=Path, help="A new working directory for the disposable replay base and objects")
    parser.add_argument("--memory-mib", type=int, default=11000, help="Single-process Lean memory budget")
    args = parser.parse_args()
    repo = args.repo.resolve()
    plan, inputs = verify_payload(repo)
    if args.action == "check":
        print(f"Checked {len(plan['modules'])} isolated sources and their archived proof receipts.")
    elif args.work is None or args.memory_mib < 3500:
        parser.error("replay requires --work and a Lean memory budget of at least 3500 MiB")
    else:
        replay(repo, args.work.resolve(), plan, inputs, args.memory_mib)


if __name__ == "__main__":
    main()
