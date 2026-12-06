"""Verify or replay the exact archived FieldResults entry point on stable Lean."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
from types import SimpleNamespace


HERE = Path(__file__).resolve().parent


def shared_tools(repo):
    base = repo / "verification/stable-prime-horn-all-ranks"
    sextic = repo / "verification/stable-sextic-root-window"
    area = SimpleNamespace(**runpy.run_path(str(base / "replay.py")))
    release = SimpleNamespace(**runpy.run_path(str(sextic / "replay.py")))
    return base, area, release, area.read(sextic / "plan.json")


def check_payload(repo, area, release, environment, plan):
    for line in (HERE / "payload.sha256").read_text(encoding="utf-8").splitlines():
        expected, path = line.split("  ", 1)
        if area.digest(HERE / path) != expected:
            raise ValueError(f"The FieldResults payload changed: {path}.")
    proofs = {name: row["checkpoint"] for name, row in plan["verifiedInputs"].items()}
    env = environment["proofEnvironment"]
    for row in plan["modules"]:
        name = row["module"]
        source = (HERE / "source" / f"{name}.lean").read_bytes()
        if (sha256(source).hexdigest() != row["sourceSha256"]
                or [line.split()[1] for line in source.decode().splitlines() if line.startswith("import ")] != row["imports"]):
            raise ValueError(f"The exact proof source or import sequence changed for {name}.")
        for block in row["retainedBlocks"]:
            original = area.git_bytes(repo, plan["archiveCommit"], block["path"])
            i, j, n = (block[key] for key in ("originalOffset", "effectiveOffset", "length"))
            if (sha256(original).hexdigest() != block["archiveSha256"]
                    or sha256(original[i:i + n]).hexdigest() != block["bodySha256"]
                    or original[i:i + n] != source[j:j + n]):
                raise ValueError(f"The archived declaration changed for {name}.")
        proof = row["windowsProof"]
        identity = {**env, "module": name, "sourceSha256": row["sourceSha256"],
                    "dependencies": {dep: proofs[dep] for dep in row["imports"]}}
        if (identity != proof["verifiedInputs"] or release.fingerprint(identity) != proof["key"]
                or release.fingerprint([proof["key"], proof["objects"], proof["logSha256"]]) != proof["checkpoint"]):
            raise ValueError(f"The receipt and exact imported theorem objects differ for {name}.")
        build, kernel = (HERE / "windows-receipts" / f"{name}.{suffix}.log" for suffix in ("build", "replay"))
        if (area.digest(build) != row["buildLogSha256"] or area.digest(kernel) != proof["logSha256"]
                or kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]):
            raise ValueError(f"The named Windows logs differ for {name}.")
        area.validate_axioms(build, row["namedAxioms"])
        proofs[name] = proof["checkpoint"]


def check_objects(plan, roots, area, release):
    seen = {}
    for role, folder in roots.items():
        inventory, _ = release.seal_objects(folder, area.digest, seen)
        if inventory != plan["objectOwners"][role]:
            raise ValueError(f"The sealed {role} inputs changed.")
    for name, row in plan["verifiedInputs"].items():
        if area.object_hashes(roots[row["owner"]] / release.module_path(name)) != row["objects"]:
            raise ValueError(f"The exact object family changed for {name}.")


def replay(plan, roots, args, base, area, release, environment):
    lean, work = args.lean.resolve(), args.work.resolve()
    cache = release.verify_release(environment, area, args.project.resolve(), lean)
    identity = environment["proofEnvironment"]
    work.mkdir(parents=True, exist_ok=False)
    objects = work / "objects"
    objects.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(lean.parent.parent))
    env.pop("LEAN_SRC_PATH", None)
    env["PATH"] = os.pathsep.join((str(lean.parent), env["PATH"]))
    env["LEAN_PATH"] = os.pathsep.join(str(dir) for dir in (objects, *roots.values(), *cache))
    if area.command_output([lean, "--version"], work, env=env) != identity["compiler"]:
        raise ValueError("The Windows Lean version changed.")
    verified = {}
    for row in plan["modules"]:
        name = row["module"]
        src = HERE / "source" / f"{name}.lean"
        obj = objects / release.module_path(name)
        build, kernel = (work / f"{name}.{phase}.log" for phase in ("build", "replay"))
        command = [lean, "-j1", f"-M{row['memoryMiB']}", *identity["upstreamLeanArgs"]]
        print(f"Checking {name}", flush=True)
        release.wait_for_memory()
        area.logged([*command, f"--root={src.parent}", "-o", obj, src], work, env, build)
        axioms = area.validate_axioms(build, row["namedAxioms"])
        parts = area.object_hashes(obj)
        release.wait_for_memory()
        area.logged([*command, base / "ReplayOne.lean"], work,
                    dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj)), kernel)
        if (kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]
                or parts != area.object_hashes(obj) or parts != row["windowsProof"]["objects"]
                or area.digest(src) != row["sourceSha256"]):
            raise ValueError(f"The fresh kernel replay does not match {name}.")
        verified[name] = {"objects": parts, "sourceSha256": row["sourceSha256"], "axioms": axioms,
                          "buildLogSha256": area.digest(build), "kernelLogSha256": area.digest(kernel)}
    area.save(work / "scoped-receipts.json", {"proofEnvironment": identity,
              "planSha256": area.digest(HERE / "plan.json"), "modules": verified})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "check-objects", "replay"))
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--field", type=Path)
    parser.add_argument("--compact", type=Path)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    plan = json.loads((HERE / "plan.json").read_bytes())
    for path, expected in plan["publishedInputs"].items():
        if sha256((repo / path).read_bytes()).hexdigest() != expected:
            raise ValueError(f"The published input changed: {path}.")
    base, area, release, environment = shared_tools(repo)
    check_payload(repo, area, release, environment, plan)
    print("Checked the exact archived FieldResults entry, upstream source blocks, and named Windows receipts.")
    if args.action == "check":
        return
    if not (args.field and args.compact):
        parser.error("Object checks require --field and --compact.")
    roots = {"field": args.field.resolve(), "compact": args.compact.resolve()}
    check_objects(plan, roots, area, release)
    print("The checked field and compact Windows object seals match.")
    if args.action == "replay":
        if not (args.project and args.lean and args.work):
            parser.error("Replay also requires --project, --lean, and a new --work directory.")
        replay(plan, roots, args, base, area, release, environment)


if __name__ == "__main__":
    main()
