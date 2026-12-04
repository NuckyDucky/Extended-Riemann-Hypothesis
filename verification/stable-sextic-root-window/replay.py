"""Verify the isolated sextic sources and replay them against the sealed Windows inputs."""

import argparse
import ctypes
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import time
from types import SimpleNamespace


HERE = Path(__file__).resolve().parent
FAMILY_SUFFIXES = (".olean", ".olean.private", ".olean.server")


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def module_path(name):
    return Path(*name.split(".")).with_suffix(".olean")


def verify_payload(repo):
    base = repo / "verification/stable-prime-horn-all-ranks"
    with (HERE / "plan.json").open(encoding="utf-8") as stream:
        plan = json.load(stream)
    for name, expected in plan["primeHornPackage"].items():
        if sha256((base / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"The published Prime Horn input differs: {name}.")
    shared = SimpleNamespace(**runpy.run_path(str(base / "replay.py")))
    base_plan, _ = shared.verify_payload(repo)
    windows = HERE / "windows-receipts"
    for line in (HERE / "payload.sha256").read_text(encoding="utf-8").splitlines():
        expected, filename = line.split("  ", 1)
        if shared.digest(HERE / filename) != expected:
            raise ValueError(f"The sextic package file differs: {filename}.")

    base_modules = {row["module"]: row for row in base_plan["modules"]}
    for name, expected in plan["directPrerequisites"].items():
        if expected["owner"] == "area":
            row = base_modules[name]
            if [row[field] for field in ("stableSha256", "windowsCheckpoint", "windowsObjectHashes")] != [
                    expected[field] for field in ("sourceSha256", "checkpoint", "objects")]:
                raise ValueError(f"The published area receipt does not match {name}.")
        if "publicSource" in expected:
            original = shared.git_bytes(repo, plan["publicOwnersCommit"], expected["publicSource"])
            if sha256(original).hexdigest() != expected["sourceSha256"]:
                raise ValueError(f"The public source does not match the checked {name}.")

    checkpoints = {name: row["checkpoint"] for name, row in plan["directPrerequisites"].items()}
    for row in plan["modules"]:
        name = row["module"]
        if name in checkpoints or name in base_modules:
            raise ValueError(f"The isolated module has another source owner: {name}.")
        source = (HERE / "source" / f"{name}.lean").read_bytes()
        if sha256(source).hexdigest() != row["sourceSha256"]:
            raise ValueError(f"The successful source differs: {name}.")
        if [line.split()[1] for line in source.decode().splitlines() if line.startswith("import ")] != row["imports"]:
            raise ValueError(f"The direct import order changed for {name}.")
        for block in row["retainedBlocks"]:
            if "archivePath" in block:
                original = shared.git_bytes(repo, plan["archiveCommit"], block["archivePath"])
            else:
                original = (windows / block["originalText"]).read_bytes()
            start, count = block["originalOffset"], block["length"]
            if (sha256(original).hexdigest() != block["originalSha256"]
                    or original[start:start + count] != source[block["effectiveOffset"]:][:count]):
                raise ValueError(f"The exact retained declaration bytes differ for {name}.")
        receipt = row["windowsReceipt"]
        inputs = receipt["verifiedInputs"]
        if (inputs != {**plan["proofEnvironment"], "module": name, "sourceSha256": row["sourceSha256"],
                       "dependencies": {dep: checkpoints[dep] for dep in row["imports"]}}
                or fingerprint(inputs) != receipt["key"]
                or fingerprint([receipt["key"], receipt["objects"], receipt["logSha256"]]) != receipt["checkpoint"]):
            raise ValueError(f"The source, dependency, or proof checkpoint differs for {name}.")
        kernel = windows / f"{name}.replay.log"
        build = windows / f"{name}.build.log"
        if (shared.digest(kernel) != receipt["logSha256"] or shared.digest(build) != row["buildLogSha256"]
                or kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {name}"]):
            raise ValueError(f"The successful named logs differ for {name}.")
        shared.validate_axioms(build, row["namedAxioms"])
        recovery = row.get("memoryRecovery")
        if recovery:
            failure = windows / f"{name}.M3500.failure.log"
            if (shared.digest(failure) != recovery["failedLogSha256"]
                    or "lean::memory_exception" not in failure.read_text(encoding="utf-8")
                    or recovery["sourceSha256"] != row["sourceSha256"]
                    or recovery["retryCapMiB"] != row["memoryMiB"]):
                raise ValueError(f"The historical memory recovery differs for {name}.")
        checkpoints[name] = receipt["checkpoint"]
    return plan, base, base_plan, shared


def seal_objects(root, digest, seen):
    """Hash sorted relative object names and bytes, checking overlaps by module family."""
    if not root.is_dir():
        raise ValueError(f"Missing proof owner directory: {root}.")
    parts = sorted((path.relative_to(root).as_posix(), path) for path in root.rglob("*.olean*")
                   if path.is_file() and path.name.endswith(FAMILY_SUFFIXES))
    hashes = {}
    for relative, path in parts:
        prior = seen.get(relative)
        h = prior[1] if prior and os.path.samefile(path, prior[0]) else digest(path)
        if prior and h != prior[1]:
            raise ValueError(f"Competing checked object bytes: {relative}.")
        seen[relative] = (path, h)
        hashes[relative] = h
    families = {name for name in hashes if name.endswith(".olean")}
    if not families or any(name.split(".olean", 1)[0] + ".olean" not in families for name in hashes):
        raise ValueError(f"Empty or incomplete object families: {root}.")
    families = {name: tuple(suffix for suffix in FAMILY_SUFFIXES if name + suffix[6:] in hashes)
                for name in families}
    return {"files": len(hashes), "objectFamilies": len(families), "sha256": fingerprint(hashes)}, families


def verify_objects(plan, base_plan, shared, roots):
    if list(roots) != list(plan["objectOwners"]) or len(set(roots.values())) != len(roots):
        raise ValueError("Give the six sealed owner roles in the printed order, each in its own directory.")
    if len(plan["leanPathOrder"]) != len(roots) or set(plan["leanPathOrder"]) != set(roots):
        raise ValueError("The recorded Lean search path must cover each sealed owner once.")
    seen, families = {}, {}
    for role, root in roots.items():
        seal, current = seal_objects(root, shared.digest, seen)
        if seal != plan["objectOwners"][role]:
            raise ValueError(f"The complete {role} object tree does not match its Windows seal.")
        for name, parts in current.items():
            if name in families and families[name] != parts:
                raise ValueError(f"Competing checked object family parts: {name}.")
        families.update(current)
    for name, row in plan["directPrerequisites"].items():
        if shared.object_hashes(roots[row["owner"]] / module_path(name)) != row["objects"]:
            raise ValueError(f"The direct proof object differs for {name}.")
        namespace = name.split(".", 1)[0]
        lookup = next((roots[role] for role in plan["leanPathOrder"]
                       if (roots[role] / namespace).is_dir()
                       or (roots[role] / f"{namespace}.olean").is_file()), None)
        if lookup is None or shared.object_hashes(lookup / module_path(name)) != row["objects"]:
            raise ValueError(f"Lean's namespace lookup would select a missing or different input for {name}.")
    for row in base_plan["modules"]:
        name = row["module"]
        if shared.object_hashes(roots["area"] / module_path(name)) != row["windowsObjectHashes"]:
            raise ValueError(f"The object is not the area package's checked {name}.")
    if any(module_path(row["module"]).as_posix() in families for row in plan["modules"]):
        raise ValueError("A prerequisite tree supplies one of the four new isolated names.")


def wait_for_memory():
    class Status(ctypes.Structure):
        _fields_ = [("length", ctypes.c_uint32), ("load", ctypes.c_uint32),
                    *((name, ctypes.c_uint64) for name in
                      ("total", "available", "page_total", "page_available", "virtual", "free", "extended"))]

    waiting = False
    while True:
        status = Status(length=ctypes.sizeof(Status))
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        if status.load < 80 and status.available >= 12 * 1024**3 and status.page_available >= 14 * 1024**3:
            return
        if not waiting:
            print("Waiting for 12 GiB of available RAM and 14 GiB of commit headroom.", flush=True)
            waiting = True
        time.sleep(15)


def verify_release(plan, shared, project, lean):
    identity = plan["proofEnvironment"]
    sysroot = lean.parent.parent
    if (os.name != "nt" or shared.digest(lean) != identity["compilerSha256"]
            or shared.digest(sysroot / "lib/lean/LeanChecker.olean") != identity["checkerSha256"]):
        raise ValueError("This warm replay requires the exact released Windows Lean toolchain.")
    manifest = shared.read(project / "lake-manifest.json")
    pinned = plan["packagePins"]
    projected = {row["name"]: {key: row[key] for key in ("url", "rev", "subDir")}
                 for row in manifest["packages"] if row["name"] in pinned}
    if manifest["packagesDir"] != ".lake/packages" or projected != pinned:
        raise ValueError("The relevant Lake package pins differ from the successful replay.")
    packages = project / ".lake/packages"
    cache = []
    for name in sorted(pinned, key=str.casefold):
        checkout = packages / name
        obj_dir = checkout / ".lake/build/lib/lean"
        if shared.command_output(["git", "rev-parse", "HEAD"], checkout) != pinned[name]["rev"]:
            raise ValueError(f"Dependency checkout differs for {name}.")
        if obj_dir.is_dir():
            cache.append(obj_dir)
    return cache


def replay(plan, base, shared, roots, cache, lean, work):
    identity = plan["proofEnvironment"]
    sysroot = lean.parent.parent
    work.mkdir(parents=True, exist_ok=False)
    out = work / "objects"
    out.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(sysroot))
    env.pop("LEAN_SRC_PATH", None)
    env["PATH"] = os.pathsep.join((str(lean.parent), env["PATH"]))
    # Lean resolves the first matching namespace directory before the module file.
    owners_in_search_order = [roots[role] for role in plan["leanPathOrder"]]
    env["LEAN_PATH"] = os.pathsep.join(str(path) for path in (out, *owners_in_search_order, *cache))
    if shared.command_output([lean, "--version"], work, env=env) != identity["compiler"]:
        raise ValueError("Unexpected stable Lean compiler version.")
    receipts = {}
    for row in plan["modules"]:
        module = row["module"]
        src = HERE / "source" / f"{module}.lean"
        obj = out / module_path(module)
        build, kernel = (work / f"{module}.{phase}.log" for phase in ("build", "replay"))
        argv = [lean, "-j1", f"-M{row['memoryMiB']}", *identity["upstreamLeanArgs"]]
        print(f"Compiling {module}", flush=True)
        wait_for_memory()
        shared.logged([*argv, f"--root={src.parent}", "-o", obj, src], work, env, build)
        axioms = shared.validate_axioms(build, row["namedAxioms"])
        parts = shared.object_hashes(obj)
        wait_for_memory()
        checked = dict(env, ERH_BATCH_MODULE=module, ERH_BATCH_OLEAN=str(obj))
        shared.logged([*argv, base / "ReplayOne.lean"], work, checked, kernel)
        if (kernel.read_text(encoding="utf-8").splitlines() != [f"KERNEL_REPLAY {module}"]
                or shared.digest(src) != row["sourceSha256"] or shared.object_hashes(obj) != parts
                or parts != row["windowsReceipt"]["objects"]):
            raise ValueError(f"The new proof does not match the recorded Windows identity for {module}.")
        receipts[module] = {"sourceSha256": row["sourceSha256"], "objects": parts, "axioms": axioms,
                            "memoryMiB": row["memoryMiB"], "buildLogSha256": shared.digest(build),
                            "kernelLogSha256": shared.digest(kernel)}
    shared.save(work / "scoped-receipts.json", {
        "verifiedProofEnvironment": identity, "planSha256": shared.digest(HERE / "plan.json"), "modules": receipts})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "check-objects", "replay"))
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--owner", action="append", default=[], metavar="ROLE=DIRECTORY")
    parser.add_argument("--project", type=Path, help="Checkout with the matching pinned Lake dependency cache")
    parser.add_argument("--lean", type=Path, help="Path to the official Windows lean.exe")
    parser.add_argument("--work", type=Path, help="New directory for the four isolated output modules")
    args = parser.parse_args()
    plan, base, base_plan, shared = verify_payload(args.repo.resolve())
    print(f"Checked the four sextic sources and eleven named axiom reports. Object roles: {', '.join(plan['objectOwners'])}.")
    if args.action == "check":
        return
    owners = [item.split("=", 1) for item in args.owner]
    if any(len(item) != 2 or not all(item) for item in owners) or len(owners) != len({item[0] for item in owners}):
        parser.error("Each proof owner must be passed once as --owner ROLE=DIRECTORY.")
    roots = {role: Path(path).resolve() for role, path in owners}
    verify_objects(plan, base_plan, shared, roots)
    print("Verified all six object tree seals and all 22 published area modules.")
    cache = None
    if args.project or args.lean:
        if not (args.project and args.lean):
            parser.error("Verify the package cache and release binary with both --project and --lean.")
        cache = verify_release(plan, shared, args.project.resolve(), args.lean.resolve())
        print("Verified the Windows release binaries and pinned package checkouts.")
    if args.action == "replay":
        if cache is None or args.work is None:
            parser.error("replay requires --project, --lean and --work.")
        replay(plan, base, shared, roots, cache, args.lean.resolve(), args.work.resolve())


if __name__ == "__main__":
    main()
