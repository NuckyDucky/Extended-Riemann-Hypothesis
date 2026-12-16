#!/usr/bin/env python3
"""Build selected project source closures under Lean 4.37 and replay their declarations."""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parents[2]
LEAN = "leanprover/lean4:v4.37.0"
COMPILER = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
MATHLIB = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta|all) )*import[ \t]+([^\n]+)")
UPSTREAM = {"Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Std", "Init", "LeanChecker"}
PACKAGES = {"mathlib", "plausible", "LeanSearchClient", "importGraph", "proofwidgets",
            "aesop", "Qq", "batteries", "Cli"}
SCOPES = {
    "core": ["StableResults"],
    "cylinder": ["LiuAverageEndpoints", "LiuAverageHeight", "LiuAverageFirstPulse",
                 "LiuAverageAngularUniform", "LiuAverageParityRectangle"],
    "spectral": ["StableResults", "SuperZeta", "SuperZeta.Results", "OriginalSpectralStatements"],
    "field": ["FieldInterfaceAudit"],
}

# Additional proof groups are independent so a new port need only run its own closure.
# Reuse the project's Lake owners. Explicit paths are for standalone Lean files.
VENDOR_SCOPES = {"field"}
EXTRA_SOURCES = {}
for spec in sorted((ROOT / "verification/lean437/scopes").glob("*.json")):
    name = spec.stem
    info = json.loads(spec.read_text(encoding="utf-8"))
    if not re.fullmatch(r"[a-z0-9-]+", name) or name in SCOPES or not info["roots"]:
        raise ValueError(f"Invalid proof group {spec}")
    SCOPES[name] = info["roots"]
    if info.get("vendor", False):
        VENDOR_SCOPES.add(name)
    for module, source in info.get("sources", {}).items():
        path = Path(source)
        if path.suffix != ".lean" or EXTRA_SOURCES.setdefault(module, path) != path:
            raise ValueError(f"Conflicting path for {module}")


def read(file):
    return file.read_text(encoding="utf-8-sig")


def run(*cmd, cwd, **kwargs):
    return subprocess.run(cmd, cwd=cwd, check=True, **kwargs)


def manifest():
    if read(ROOT / "lean-toolchain").strip() != LEAN:
        raise ValueError("Wrong project toolchain")
    lock = json.loads(read(ROOT / "lake-manifest.json"))
    lock["packages"] = [pkg for pkg in lock["packages"] if pkg["name"] in PACKAGES]
    if {p["name"] for p in lock["packages"]} != PACKAGES or len(lock["packages"]) != len(PACKAGES):
        raise ValueError("Incomplete Mathlib lock")
    config = tomllib.loads(read(ROOT / "lakefile.toml"))
    mathlib = next(p for p in config["require"] if p["name"] == "mathlib")
    locked = next(p for p in lock["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB or locked["rev"] != MATHLIB or mathlib["git"] != locked["url"]:
        raise ValueError("Mathlib pin mismatch")
    return lock


def packages(base, prepare):
    lock = manifest()
    if prepare:
        base.mkdir(parents=True, exist_ok=False)
        (base / "lean-toolchain").write_text(LEAN + "\n", encoding="utf-8")
        (base / "lakefile.toml").write_text(
            'name = "erh"\n[[require]]\nname = "mathlib"\n'
            'git = "https://github.com/leanprover-community/mathlib4"\n'
            f'rev = "{MATHLIB}"\n', encoding="utf-8")
        (base / "lake-manifest.json").write_text(json.dumps(lock, indent=2) + "\n", encoding="utf-8")
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=base).strip()
    print(version, flush=True)
    if COMPILER not in version or "version 4.37.0," not in version:
        raise ValueError("Wrong Lean compiler")
    paths = []
    for pkg in lock["packages"]:
        path = base / ".lake/packages" / pkg["name"]
        rev, url = pkg["rev"], pkg["url"]
        if not re.fullmatch(r"[0-9a-f]{40}", rev) or not re.fullmatch(
                r"https://github.com/leanprover(?:-community)?/[\w.-]+", url):
            raise ValueError(f"Unrecognized dependency: {pkg['name']}")
        if prepare:
            path.mkdir(parents=True)
            run("git", "init", "-q", cwd=path)
            run("git", "remote", "add", "origin", url, cwd=path)
            run("git", "fetch", "-q", "--depth=1", "--no-tags", "origin", rev, cwd=path)
            run("git", "checkout", "-q", "--detach", rev, cwd=path)
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=path).strip()
        if head != rev:
            raise ValueError(f"Pin mismatch for {pkg['name']}: {head}")
        paths.append(path / ".lake/build/lib/lean")
    if prepare:
        run("lake", "exe", "cache", "get", cwd=base)
    return paths


def module_path(name):
    if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name):
        raise ValueError(f"Invalid module name {name!r}")
    return Path(*name.split(".")).with_suffix(".lean")


def owners(vendor=False):
    libraries = tomllib.loads(read(ROOT / "lakefile.toml"))["lean_lib"]
    sources = {}
    for library in libraries:
        base = Path(library.get("srcDir", "."))
        if base.parts and (base.parts[0] == ".lake" or (base.parts[0] == "vendor" and not vendor)):
            continue
        for name in library.get("roots", [library["name"]]) + library.get("globs", []):
            path = base / module_path(name)
            if sources.setdefault(name, path) != path:
                raise ValueError(f"Multiple sources for {name}")
    for folder, pattern in [
        ("verification/liu-cylinder", "Liu*.lean"),
        ("verification/cylinder-channels/comparison/source", "Odd*.lean"),
        ("validation/dottie-score/dedekind-mixed-theta", "DedekindDiscriminant23*.lean"),
        ("verification/stable-release", "OriginalSpectralStatements.lean"),
        ("verification/stable-release", "FieldInterfaceAudit.lean"),
    ]:
        for file in sorted((ROOT / folder).glob(pattern)):
            sources.setdefault(file.stem, file.relative_to(ROOT))
    for name, path in EXTRA_SOURCES.items():
        if not vendor and path.parts[0] == 'vendor':
            continue
        if sources.setdefault(name, path) != path:
            raise ValueError(f"Multiple sources for {name}")
    return sources


def imports(file):
    return [name for line in IMPORT.findall(read(file)) for name in line.split("--", 1)[0].split()]


def plan(roots, vendor=False):
    sources = owners(vendor)
    result = {}
    visiting = []
    def visit(name):
        if name.split(".", 1)[0] in UPSTREAM or name in result:
            return
        if name in visiting or name not in sources:
            raise ValueError("Unresolved or cyclic import: " + " -> ".join(visiting + [name]))
        path = sources[name]
        if path.parts[:2] == ("vendor", "openai-math") or name.split(".", 1)[0] in {"OAI", "OpenAI"}:
            raise ValueError(f"Excluded module {name}")
        src = (ROOT / path).resolve(strict=True)
        if not src.is_relative_to(ROOT):
            raise ValueError(f"Source outside checkout: {src}")
        visiting.append(name)
        deps = imports(src)
        for dep in deps:
            visit(dep)
        visiting.pop()
        result[name] = (path, [dep for dep in deps if dep in result])
    for root in roots:
        visit(root)
    return result


def check(args, modules, paths):
    out = args.out.resolve()
    build, logs = out / "lib", out / "logs"
    build.mkdir(parents=True, exist_ok=False)
    logs.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(ROOT / "lean-toolchain", build / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *paths])),
               LEAN_NUM_THREADS="2", LIU_BUILD=str(build), LIU_AUDIT=str(logs))
    lean = ["lean", "-j2", "-M8000", "--tstack=65536", "-DmaxHeartbeats=3600000"]
    results, passed = {}, []
    for index, (name, (path, deps)) in enumerate(modules.items(), 1):
        record = results[name] = {"path": path.as_posix(), "dependencies": deps}
        blocked = [k for k in deps if results[k]["status"] != "passed"]
        if blocked:
            record.update(status="blocked", blocked_by=blocked)
            print(f"{index}/{len(modules)} {name} blocked by {', '.join(blocked)}", flush=True)
            continue
        src = module_path(name)
        (build / src).parent.mkdir(parents=True, exist_ok=True)
        data = (ROOT / path).read_bytes()
        (build / src).write_bytes(data)
        record["sha256"] = hashlib.sha256(data).hexdigest()
        args_lean = lean + (["-DautoImplicit=false"] if name.startswith("Liu") else [])
        start = time.monotonic()
        result = subprocess.run([*args_lean, "-o", src.with_suffix(".olean").as_posix(), src.as_posix()],
                                cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout.decode("utf-8", "replace")
        (logs / (name + ".log")).write_bytes(result.stdout)
        bad = result.returncode or "sorryAx" in output or "uses 'sorry'" in output
        record.update(status="failed" if bad else "passed", returncode=result.returncode,
                      seconds=round(time.monotonic() - start, 2), warnings=output.count("warning:"))
        print(f"{index}/{len(modules)} {name} {record['status']} {record['seconds']}s", flush=True)
        if bad:
            print(output[:3400], flush=True)
        else:
            passed.append(name)
    counts = dict(collections.Counter(v["status"] for v in results.values()))
    report = {"lean": LEAN, "mathlib": MATHLIB, "scope": args.scope, "counts": counts,
              "modules": results, "replay": None}

    def save():
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    save()
    print(counts, flush=True)
    if not passed:
        return 1
    env["LIU_MODULES"] = ",".join(passed)
    checker = ROOT / "verification/liu-cylinder/ReplayLiu.lean"
    replay = subprocess.run([*lean, "--stdin"], input=checker.read_bytes(), cwd=build, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (logs / "replay.log").write_bytes(replay.stdout)
    text = replay.stdout.decode("utf-8", "replace")
    print(text[-1400:], flush=True)
    match = re.search(r"KERNEL_REPLAY (\d+) modules, (\d+) declarations", text)
    if replay.returncode or not match or int(match[1]) != len(passed):
        return 1
    report["replay"] = {"modules": int(match[1]), "declarations": int(match[2])}
    loaded = read(logs / "modules.txt").splitlines()
    if any(name.split(".", 1)[0] in {"OAI", "OpenAI"} for name in loaded):
        raise ValueError("Excluded import found in the kernel environment")
    report["loaded_modules"] = len(loaded)
    report["public_theorems"] = len(read(logs / "theorems.txt").splitlines())
    save()
    if len(passed) != len(modules):
        return 1
    # Isolated builds can succeed even if two roots export the same name.
    # Exercise the real import path before publishing or auditing this group.
    imports = "".join(f"import {name}\n" for name in SCOPES[args.scope])
    combined = subprocess.run([*lean, "--stdin"], input=imports.encode("utf-8"), cwd=build,
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (logs / "imports.log").write_bytes(combined.stdout)
    report["joint_import"] = {"roots": SCOPES[args.scope], "returncode": combined.returncode}
    save()
    if combined.returncode:
        print(combined.stdout.decode("utf-8", "replace")[:3400], flush=True)
        return 1
    if args.paranoid:
        from paranoid import audit
        audit(build, logs, env, SCOPES[args.scope], COMPILER)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=SCOPES)
    parser.add_argument("--package-root", type=Path)
    parser.add_argument("--prepare", action="store_true", help="Populate a new package directory")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--paranoid", action="store_true", help="Audit this milestone on Linux")
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    modules = plan(SCOPES[args.scope], vendor=args.scope in VENDOR_SCOPES)
    if args.plan:
        for name, (path, _) in modules.items():
            print(name, path.as_posix())
        print(f"{len(modules)} modules")
        return 0
    if args.package_root is None or args.out is None:
        parser.error("Compilation requires --package-root and --out")
    paths = packages(args.package_root.resolve(), args.prepare)
    return check(args, modules, paths)


if __name__ == "__main__":
    sys.exit(main())
