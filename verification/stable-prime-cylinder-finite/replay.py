"""Validate or replay the original seven-green and 829-window proofs."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
from types import SimpleNamespace


HERE = Path(__file__).resolve().parent


def check(repo, plan):
    for path, expected in plan["publishedInputs"].items():
        if sha256((repo / path).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Published proof input changed for {path}.")
    base = repo / "verification/stable-prime-horn-all-ranks"
    sextic = repo / "verification/stable-sextic-root-window"
    area = SimpleNamespace(**runpy.run_path(str(base / "replay.py")))
    release = SimpleNamespace(**runpy.run_path(str(sextic / "replay.py")))
    environment = area.read(sextic / "plan.json")
    for line in (HERE / "payload.sha256").read_text(encoding="utf-8").splitlines():
        expected, path = line.split("  ", 1)
        if area.digest(HERE / path) != expected:
            raise ValueError(f"The finite proof payload changed for {path}.")
    for row in plan["modules"]:
        name = row["module"]
        source = (HERE / "source" / f"{name}.lean").read_bytes()
        block = row["retainedBody"]
        original = area.git_bytes(repo, plan["archiveCommit"], block["path"])
        i, j, n = (block[key] for key in ("originalOffset", "effectiveOffset", "length"))
        if (sha256(source).hexdigest() != row["sourceSha256"] or sha256(original).hexdigest() != block["archiveSha256"]
                or original[i:i+n] != source[j:j+n] or sha256(original[i:i+n]).hexdigest() != block["bodySha256"]
                or [line.split()[1] for line in source.decode().splitlines() if line.startswith("import ")] != row["imports"]):
            raise ValueError(f"The effective source or original proof body changed for {name}.")
        proof = row["windowsProof"]
        identity = {**environment["proofEnvironment"], "module": name, "sourceSha256": row["sourceSha256"],
                    "dependencies": {dep: plan["inputs"][dep]["checkpoint"] for dep in row["imports"]}}
        if (identity != proof["verifiedInputs"] or release.fingerprint(identity) != proof["key"]
                or release.fingerprint([proof["key"], proof["objects"], proof["logSha256"]]) != proof["checkpoint"]):
            raise ValueError(f"The named kernel checkpoint changed for {name}.")
        build, kernel = (HERE / "windows-receipts" / f"{name}.{step}.log" for step in ("build", "replay"))
        if (area.digest(build) != row["buildLogSha256"] or area.digest(kernel) != proof["logSha256"]
                or kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]):
            raise ValueError(f"The accepted build or replay transcript changed for {name}.")
        area.validate_axioms(build, row["namedAxioms"])
    return base, area, release, environment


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
    env["LEAN_PATH"] = os.pathsep.join(str(path) for path in (objects, *roots.values(), *cache))
    if area.command_output([lean, "--version"], work, env=env) != identity["compiler"]:
        raise ValueError("The Windows Lean release changed.")
    verified = {}
    for row in plan["modules"]:
        name = row["module"]
        source = HERE / "source" / f"{name}.lean"
        obj = objects / release.module_path(name)
        build, kernel = (work / f"{name}.{step}.log" for step in ("build", "replay"))
        command = [lean, "-j1", "-M3500", *identity["upstreamLeanArgs"]]
        print(f"Checking {name}", flush=True)
        release.wait_for_memory()
        area.logged([*command, f"--root={source.parent}", "-o", obj, source], work, env, build)
        axioms = area.validate_axioms(build, row["namedAxioms"])
        parts = area.object_hashes(obj)
        release.wait_for_memory()
        area.logged([*command, base / "ReplayOne.lean"], work,
                    dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj)), kernel)
        if (kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]
                or parts != area.object_hashes(obj) or parts != row["windowsProof"]["objects"]
                or area.digest(source) != row["sourceSha256"]):
            raise ValueError(f"The independent Windows replay differs for {name}.")
        verified[name] = {"sourceSha256": row["sourceSha256"], "objects": parts, "axioms": axioms,
                          "buildLogSha256": area.digest(build), "kernelLogSha256": area.digest(kernel)}
    area.save(work / "scoped-receipts.json", {"planSha256": area.digest(HERE / "plan.json"),
              "proofEnvironment": identity, "modules": verified})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "check-objects", "replay"))
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    for key in ("split", "area", "table", "project", "lean", "work"):
        parser.add_argument(f"--{key}", type=Path)
    args = parser.parse_args()
    plan = json.loads((HERE / "plan.json").read_bytes())
    base, area, release, environment = check(args.repo.resolve(), plan)
    print("Checked both archived proof scopes and all five named axiom reports.")
    if args.action == "check":
        return
    roles = ("split", "area", "table")
    if not all(getattr(args, key) for key in roles):
        parser.error("Object checks require --split, --area, and --table.")
    roots = {key: getattr(args, key).resolve() for key in roles}
    seen = {}
    for role, root in roots.items():
        seal, _ = release.seal_objects(root, area.digest, seen)
        if seal != plan["objectOwners"][role]:
            raise ValueError(f"The checked {role} object owner differs.")
    for name, row in plan["inputs"].items():
        if area.object_hashes(roots[row["role"]] / release.module_path(name)) != row["objects"]:
            raise ValueError(f"The exact Windows prerequisite differs for {name}.")
    print("All three sealed prerequisite graphs and exact direct objects match.")
    if args.action == "replay":
        if not (args.project and args.lean and args.work):
            parser.error("Replay requires --project, --lean and a new --work directory.")
        replay(plan, roots, args, base, area, release, environment)


if __name__ == "__main__":
    main()
