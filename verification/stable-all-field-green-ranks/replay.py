"""Verify and extend a completed pinned Prime Horn replay with the original all-field scope."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
from types import SimpleNamespace


HERE = Path(__file__).resolve().parent
CORE = {"Init", "Lean", "Std"}


def module_object(library, name):
    return (library / Path(*name.split("."))).with_suffix(".olean")


def checked_closure(plan, inputs):
    shared = inputs["publicSources"]
    extra = plan["extraPublicSources"]
    if set(shared) & set(extra):
        raise ValueError("An additional module already has a pinned public source owner.")
    seen = {}
    visiting = set()

    def visit(name):
        if name in seen or name.split(".")[0] in CORE:
            return
        if name in inputs["mathlibImports"] or (name.startswith("Mathlib.") and "Mathlib" in inputs["mathlibImports"]):
            return
        if name in visiting or name not in shared and name not in extra:
            raise ValueError(f"The exact public input graph has an unresolved module {name}.")
        row = shared[name] if name in shared else extra[name]
        visiting.add(name)
        for dep in row["imports"]:
            visit(dep)
        visiting.remove(name)
        seen[name] = row

    for name in plan["directPublicProofs"]:
        visit(name)
    reused = set(seen) & shared.keys()
    digest = sha256("\n".join(sorted(reused)).encode()).hexdigest()
    if (set(seen) & extra.keys() != extra.keys() or len(reused) != plan["sharedPublicProofs"]
            or digest != plan["sharedNamesSha256"]):
        raise ValueError("The shared direct and transitive proof requirements have changed.")
    return seen


def verify(repo):
    package = repo / "verification/stable-prime-horn-all-ranks"
    plan = json.loads((HERE / "plan.json").read_text(encoding="utf-8"))
    for filename, expected in plan["primeHornPackage"].items():
        if sha256((package / filename).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Use the pinned Prime Horn package version for {filename}.")
    base = SimpleNamespace(**runpy.run_path(str(package / "replay.py")))
    baseline, inputs = base.verify_payload(repo)
    if (baseline["publicProofBase"], baseline["leanCommit"], baseline["mathlibCommit"]) != (
            plan["proofBase"], plan["leanCommit"], plan["mathlibCommit"]):
        raise ValueError("The Prime Horn public source or toolchain pin differs.")
    closure = checked_closure(plan, inputs)
    for name, row in plan["extraPublicSources"].items():
        for ref in (plan["publicOwnersCommit"], plan["proofBase"]):
            if sha256(base.git_bytes(repo, ref, row["source"])).hexdigest() != row["sha256"]:
                raise ValueError(f"The additional public proof source for {name} changed.")
    seen = set(closure)
    published_names = set(inputs["publicSources"]) | {row["module"] for row in baseline["modules"]}
    windows = HERE / "windows-receipts"
    for row in plan["modules"]:
        name = row["module"]
        if name in seen or name in published_names or any(dep not in seen for dep in row["imports"]):
            raise ValueError(f"The isolated name {name} collides with an owner or has unresolved inputs.")
        original = base.git_bytes(repo, plan["archiveCommit"], row["source"])
        current = (HERE / row["isolatedSource"]).read_bytes()
        if sha256(original).hexdigest() != row["upstreamSha256"] or sha256(current).hexdigest() != row["stableSha256"]:
            raise ValueError(f"The archive or stable scope byte digest changed for {name}.")
        old, new = original.splitlines(keepends=True), current.splitlines(keepends=True)
        for block in row["retainedSourceBlocks"]:
            i, j, n = block["archiveStart"] - 1, block["effectiveStart"] - 1, block["lineCount"]
            retained = b"".join(old[i:i + n])
            if retained != b"".join(new[j:j + n]) or sha256(retained).hexdigest() != block["sha256"]:
                raise ValueError(f"An original proof source block changed in {name}.")
        replay_log = windows / f"{name}.replay.log"
        if (base.digest(replay_log) != row["windowsKernelLogSha256"]
                or replay_log.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]
                or base.digest(windows / f"{name}.axioms.log") != row["windowsAxiomLogSha256"]):
            raise ValueError(f"The named Windows proof evidence changed for {name}.")
        seen.add(name)
    return plan, base, package, baseline, closure


def replay(prime, work, memory, plan, base, package, baseline, closure):
    public = prime / "public-base"
    completed = base.read(prime / "scoped-receipts.json")
    version = completed["lean"]
    if (completed.get("complete") is not True or completed["publicProofBase"] != plan["proofBase"]
            or completed["planSha256"] != base.digest(package / "plan.json")
            or completed["mathlib"] != plan["mathlibCommit"]
            or completed["publicLakeConfigurationSha256"] != baseline["lakeConfigurationSha256"]
            or completed["lakeConfigurationSha256"] != base.digest(public / "lakefile.toml")
            or completed["importHeaderLogSha256"] != base.digest(prime / "logs/import-headers.log")
            or set(completed["modules"]) != {row["module"] for row in baseline["modules"]}):
        raise ValueError("Expected a completed warm replay of the exact Prime Horn package.")
    manifest = public / "lake-manifest.json"
    if base.digest(manifest) != baseline["lakeManifestSha256"]:
        raise ValueError("The warm Lake package manifest changed.")
    for name, row in closure.items():
        if base.digest(public / row["source"]) != row["sha256"]:
            raise ValueError(f"The warm public source changed for {name}.")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH"):
        env.pop(key, None)
    prefix = Path(base.command_output(["elan", "run", baseline["toolchain"], "lean", "--print-prefix"], public, env=env))
    lean, lake = prefix / "bin/lean", prefix / "bin/lake"
    env.update(LEAN_SYSROOT=str(prefix), PATH=os.pathsep.join((str(prefix / "bin"), env["PATH"])))
    if ("x86_64-unknown-linux-gnu" not in version or plan["leanCommit"] not in version
            or version != base.command_output([lean, "--version"], public, env=env)
            or completed["compilerSha256"] != base.digest(lean)):
        raise ValueError("The warm proof objects require the same released Linux compiler.")
    for dependency in base.read(manifest)["packages"]:
        path = public / ".lake/packages" / dependency["name"]
        if base.command_output(["git", "rev-parse", "HEAD"], path, env=env) != dependency["rev"]:
            raise ValueError(f"The warm checked package {dependency['name']} changed revision.")
    public_objects = public / ".lake/build/lib/lean"
    extras = plan["extraPublicSources"]
    for name in set(closure) - extras.keys():
        obj = module_object(public_objects, name)
        if not obj.is_file() or base.read(obj.with_suffix(".trace"))["synthetic"]:
            raise ValueError(f"The warm base is missing a native proof object for {name}.")

    work.mkdir(parents=True, exist_ok=False)
    logs, isolated = work / "logs", work / "scoped-objects"
    logs.mkdir()
    isolated.mkdir()
    locations = [(name, public / row["source"], row["imports"]) for name, row in extras.items()]
    locations.extend((row["module"], HERE / row["isolatedSource"], row["imports"]) for row in plan["modules"])
    headers = work / "extension-headers.tsv"
    headers.write_text("".join(f"{name}\t{path}\t{' '.join(imports)}\n" for name, path, imports in locations),
                       encoding="utf-8", newline="\n")
    header_log = logs / "extension-headers.log"
    base.logged([lean, "-j1", f"-M{memory}", "--run", package / "AuditImports.lean", headers], public, env, header_log)
    if header_log.read_text(encoding="utf-8").splitlines() != [f"CHECKED_IMPORT_HEADERS {len(locations)}"]:
        raise ValueError("Lean did not confirm the exact additional source imports.")
    for name in plan["directPublicProofs"]:
        if name not in extras:
            base.logged([lake, "build", "--no-build", f"+{name}:olean"], public, env, logs / f"{name}.warm.log")
    additional = {}
    for name in (name for name in closure if name in extras):
        base.logged([lake, "build", "--no-build", f"+{name}:deps"], public, env, logs / f"{name}.deps.log")
        base.logged([lake, "build", f"+{name}:olean"], public, env, logs / f"{name}.build.log")
        obj = module_object(public_objects, name)
        trace = obj.with_suffix(".trace")
        if not obj.is_file() or base.read(trace)["synthetic"]:
            raise ValueError(f"No native public proof was built for {name}.")
        additional[name] = {"objects": base.object_hashes(obj), "sourceSha256": extras[name]["sha256"],
                            "traceSha256": base.digest(trace)}
    search = base.command_output([lake, "env", "printenv", "LEAN_PATH"], public, env=env)
    env["LEAN_PATH"] = os.pathsep.join((str(isolated), search))
    receipts = {}
    identity = {"lean": version, "mathlib": plan["mathlibCommit"], "planSha256": base.digest(HERE / "plan.json"),
                "warmReceiptSha256": base.digest(prime / "scoped-receipts.json"),
                "headerLogSha256": base.digest(header_log), "extraPublicProofs": additional,
                "sharedPublicProofs": plan["sharedPublicProofs"]}
    for row in plan["modules"]:
        name = row["module"]
        if module_object(public_objects, name).exists():
            raise ValueError(f"The isolated historical module would duplicate a public owner: {name}.")
        source = HERE / row["isolatedSource"]
        obj = isolated / f"{name}.olean"
        args = [lean, "-j1", f"-M{memory}", "--tstack=65536"]
        build, kernel = (logs / f"{name}.{phase}.log" for phase in ("build", "replay"))
        base.logged([*args, f"--root={source.parent}", "-o", obj, source], public, env, build)
        axioms = base.validate_axioms(build, row["namedAxioms"])
        parts = base.object_hashes(obj)
        if obj.name not in parts:
            raise ValueError(f"No stable proof object was emitted for {name}.")
        check_env = dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj))
        base.logged([*args, package / "ReplayOne.lean"], public, check_env, kernel)
        if (kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]
                or base.object_hashes(obj) != parts or base.digest(source) != row["stableSha256"]):
            raise ValueError(f"The named stable kernel replay did not confirm {name}.")
        receipts[name] = {"objects": parts, "axioms": axioms, "sourceSha256": row["stableSha256"],
                          "kernelLogSha256": base.digest(kernel), "buildLogSha256": base.digest(build)}
        base.save(work / "scoped-receipts.json", {**identity, "modules": receipts, "complete": False})
    base.save(work / "scoped-receipts.json", {**identity, "modules": receipts, "complete": True})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "replay"))
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--prime-work", type=Path, help="The completed Prime Horn Linux replay directory")
    parser.add_argument("--work", type=Path, help="A new extension output directory")
    parser.add_argument("--memory-mib", type=int, default=11000)
    args = parser.parse_args()
    checked = verify(args.repo.resolve())
    if args.action == "check":
        print("Checked four exact all-field scopes, 1,230 shared proof inputs and two additional public sources.")
    elif args.work is None or args.prime_work is None or args.memory_mib < 3500:
        parser.error("replay requires --work, --prime-work, and a Lean memory budget of at least 3500 MiB")
    else:
        replay(args.prime_work.resolve(), args.work.resolve(), args.memory_mib, *checked)


if __name__ == "__main__":
    main()
