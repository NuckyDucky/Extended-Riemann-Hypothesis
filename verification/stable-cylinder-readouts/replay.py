"""Check the original cylinder proof slices and replay them with the sealed Windows objects."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
from types import SimpleNamespace


HERE = Path(__file__).resolve().parent


def tools(repo, plan):
    base = repo / "verification/stable-prime-horn-all-ranks"
    sextic = repo / "verification/stable-sextic-root-window"
    for relative, expected in plan["sharedFiles"].items():
        if sha256((repo / relative).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Published replay support differs for {relative}.")
    area = SimpleNamespace(**runpy.run_path(str(base / "replay.py")))
    release = SimpleNamespace(**runpy.run_path(str(sextic / "replay.py")))
    return base, area, release, area.read(sextic / "plan.json")


def validate(repo, plan, base, area, release, environment):
    for line in (HERE / "payload.sha256").read_text(encoding="utf-8").splitlines():
        expected, filename = line.split("  ", 1)
        if area.digest(HERE / filename) != expected:
            raise ValueError(f"The recorded cylinder payload differs for {filename}.")
    base_plan = area.read(base / "plan.json")
    base_modules = {row["module"]: row for row in base_plan["modules"]}
    inputs = {name: row["checkpoint"] for name, row in plan["inputs"].items()}
    for name, expected in plan["inputs"].items():
        if expected["role"] == "area":
            original = base_modules[name]
            if (original["windowsCheckpoint"] != expected["checkpoint"]
                    or original["windowsObjectHashes"] != expected["objects"]
                    or original["stableSha256"] != expected["sourceSha256"]):
                raise ValueError(f"The published area receipt differs for {name}.")
        else:
            source = area.git_bytes(repo, plan["publicProofCommit"], expected["publicSource"])
            if sha256(source).hexdigest() != expected["sourceSha256"]:
                raise ValueError(f"The public canonical source differs for {name}.")
    proof_env = environment["proofEnvironment"]
    for row in plan["modules"]:
        module = row["module"]
        raw = (HERE / "source" / f"{module}.lean").read_bytes()
        if (sha256(raw).hexdigest() != row["sourceSha256"]
                or [line.split()[1] for line in raw.decode().splitlines() if line.startswith("import ")] != row["imports"]
                or module in inputs or module in base_modules):
            raise ValueError(f"The isolated source or direct imports differ for {module}.")
        for block in row["retainedBlocks"]:
            source = area.git_bytes(repo, plan["archiveCommit"], block["path"])
            i, j, n = (block[key] for key in ("firstByte", "effectiveByte", "length"))
            if (sha256(source).hexdigest() != block["archiveSha256"]
                    or sha256(source[i:i + n]).hexdigest() != block["bodySha256"]
                    or source[i:i + n] != raw[j:j + n]):
                raise ValueError(f"Archived declaration bytes differ for {module}.")
        proof = row["windowsProof"]
        identity = {**proof_env, "module": module, "sourceSha256": row["sourceSha256"],
                    "dependencies": {name: inputs[name] for name in row["imports"] if name in inputs}}
        if (identity != proof["verifiedInputs"] or release.fingerprint(identity) != proof["key"]
                or release.fingerprint([proof["key"], proof["objects"], proof["logSha256"]]) != proof["checkpoint"]):
            raise ValueError(f"The recorded proof checkpoint differs for {module}.")
        kernel, build = (HERE / "windows-receipts" / f"{module}.{label}.log" for label in ("replay", "build"))
        if (area.digest(kernel) != proof["logSha256"] or area.digest(build) != row["buildLogSha256"]
                or kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {module}"]):
            raise ValueError(f"The recorded named proof logs differ for {module}.")
        area.validate_axioms(build, row["namedAxioms"])
        inputs[module] = proof["checkpoint"]
        if recovery := row.get("memoryRecovery"):
            failure = HERE / "windows-receipts" / f"{module}.M3500.failure.log"
            if (area.digest(failure) != recovery["priorLogSha256"] or recovery["sourceSha256"] != row["sourceSha256"]
                    or recovery["retryCapMiB"] != row["memoryMiB"]
                    or "lean::memory_exception" not in failure.read_text(encoding="utf-8")):
                raise ValueError(f"The recorded memory diagnostic differs for {module}.")
    return base_plan


def verify_objects(plan, base_plan, area, release, roots):
    seen = {}
    for role, root in roots.items():
        seal, _ = release.seal_objects(root, area.digest, seen)
        if seal != plan["objectOwners"][role]:
            raise ValueError(f"The exact Windows {role} object tree differs.")
    for row in base_plan["modules"]:
        if area.object_hashes(roots["area"] / release.module_path(row["module"])) != row["windowsObjectHashes"]:
            raise ValueError(f"A published area proof object differs for {row['module']}.")
    for name, row in plan["inputs"].items():
        if area.object_hashes(roots[row["role"]] / release.module_path(name)) != row["objects"]:
            raise ValueError(f"A checked proof object differs for {name}.")


def replay(plan, base, area, release, environment, roots, args):
    lean = args.lean.resolve()
    cache = release.verify_release(environment, area, args.project.resolve(), lean)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    objects = work / "objects"
    objects.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(lean.parent.parent))
    env.pop("LEAN_SRC_PATH", None)
    env["PATH"] = os.pathsep.join((str(lean.parent), env["PATH"]))
    env["LEAN_PATH"] = os.pathsep.join(str(path) for path in (objects, *roots.values(), *cache))
    identity = environment["proofEnvironment"]
    if area.command_output([lean, "--version"], work, env=env) != identity["compiler"]:
        raise ValueError("The Windows Lean version differs from the checked release.")
    fresh = {}
    for row in plan["modules"]:
        name = row["module"]
        source = HERE / "source" / f"{name}.lean"
        obj = objects / release.module_path(name)
        build, kernel = (work / f"{name}.{label}.log" for label in ("build", "replay"))
        command = [lean, "-j1", f"-M{row['memoryMiB']}", *identity["upstreamLeanArgs"]]
        print(f"Checking {name}", flush=True)
        release.wait_for_memory()
        area.logged([*command, f"--root={source.parent}", "-o", obj, source], work, env, build)
        axioms = area.validate_axioms(build, row["namedAxioms"])
        parts = area.object_hashes(obj)
        if parts != row["windowsProof"]["objects"]:
            raise ValueError(f"The fresh object differs for {name}.")
        release.wait_for_memory()
        area.logged([*command, base / "ReplayOne.lean"], work,
                    dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj)), kernel)
        if (kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]
                or area.object_hashes(obj) != parts or area.digest(source) != row["sourceSha256"]):
            raise ValueError(f"The named object replay differs for {name}.")
        fresh[name] = {"objects": parts, "axioms": axioms, "sourceSha256": row["sourceSha256"],
                       "buildLogSha256": area.digest(build), "kernelLogSha256": area.digest(kernel)}
    area.save(work / "scoped-receipts.json", {"proofEnvironment": identity,
              "planSha256": area.digest(HERE / "plan.json"), "modules": fresh})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "check-objects", "replay"))
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--area", type=Path)
    parser.add_argument("--support", type=Path)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    plan = json.loads((HERE / "plan.json").read_bytes())
    base, area, release, environment = tools(repo, plan)
    base_plan = validate(repo, plan, base, area, release, environment)
    print("Checked six archived scopes and all 60 named axiom reports.")
    if args.action == "check":
        return
    if not (args.area and args.support):
        parser.error("Object checks require --area and --support.")
    roots = {"area": args.area.resolve(), "support": args.support.resolve()}
    verify_objects(plan, base_plan, area, release, roots)
    print("The sealed Windows proofs and all 22 published area objects match.")
    if args.action == "replay":
        if not (args.project and args.lean and args.work):
            parser.error("Replay also requires --project, --lean and a new --work directory.")
        replay(plan, base, area, release, environment, roots, args)


if __name__ == "__main__":
    main()
