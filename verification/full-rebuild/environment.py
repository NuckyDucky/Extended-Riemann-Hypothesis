"""Build and authenticate this campaign's source-built Lean dependency environment.

Only the pinned Lean distribution is a precompiled input. Every dependency
package is fetched at its manifest revision into a fresh checkout and built with
Lake's cache downloads disabled. GRH belongs to the project proof graph, so its
sources are fetched here but its proof objects are built by each project lane.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import subprocess
import time
import traceback

REPOSITORY = "NuckyDucky/Extended-Riemann-Hypothesis"
SOURCE_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
GRH_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"
CONFIG = {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lake-manifest.json": "3cb1f8cd0b6af6bf1a5f7c9d11f5dd726eaf6cf2c23c5218db431f9f29037ac5",
    "lakefile.toml": "d42a54f2b6c4682f1c81ef4f5056447c3fb1553cd70902c022ed4ad58fa98e7f",
}
SCHEMA = "erh-fresh-foundation-v1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    h = sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)


def capture(command, cwd):
    return subprocess.check_output([str(x) for x in command], cwd=cwd, text=True).strip()


def campaign():
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong campaign repository")
    result = {"runId": os.environ.get("GITHUB_RUN_ID"),
              "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "workflowSha": os.environ.get("GITHUB_SHA")}
    require(all(result.values()), "Missing campaign identity")
    require(result["runId"].isdigit() and result["runAttempt"].isdigit(), "Invalid campaign run")
    require(len(result["workflowSha"]) == 40 and
            all(c in "0123456789abcdef" for c in result["workflowSha"]), "Invalid workflow SHA")
    return result


def check_config(repo):
    repo = Path(repo).resolve()
    require(capture(["git", "rev-parse", "HEAD"], repo) == SOURCE_COMMIT,
            "Wrong proof-source checkout")
    require({n: digest(repo / n) for n in CONFIG} == CONFIG, "Proof configuration changed")
    manifest = json.loads((repo / "lake-manifest.json").read_text())
    require(manifest["packagesDir"] == ".lake/packages", "Unexpected package location")
    packages = manifest["packages"]
    require(len({p["name"] for p in packages}) == len(packages), "Duplicate package")
    for p in packages:
        require(p["type"] == "git" and p["url"].startswith("https://github.com/"),
                "Unsupported package origin")
        require(p["name"] and "/" not in p["name"] and p["name"] not in {".", ".."},
                "Unsafe package name")
        require(len(p["rev"]) == 40 and all(c in "0123456789abcdef" for c in p["rev"]),
                "Unpinned package revision")
    revisions = {p["name"]: p["rev"] for p in packages}
    require(revisions["mathlib"] == MATHLIB_COMMIT and revisions["GRH"] == GRH_COMMIT,
            "Wrong primary package pins")
    return packages


def source_packages(repo, fetch=False):
    """Fetch immutable source only; never invoke Lake update or a cache tool."""
    repo = Path(repo).resolve()
    packages = check_config(repo)
    result = {}
    for p in packages:
        folder = repo / ".lake/packages" / p["name"]
        if not folder.exists():
            require(fetch, "Missing package source: " + p["name"])
            folder.mkdir(parents=True)
            subprocess.run(["git", "init", "-q", str(folder)], check=True)
            subprocess.run(["git", "-C", str(folder), "remote", "add", "origin", p["url"]], check=True)
            subprocess.run(["git", "-C", str(folder), "fetch", "--quiet", "--depth=1", "origin", p["rev"]], check=True)
            subprocess.run(["git", "-C", str(folder), "checkout", "--quiet", "--detach", p["rev"]], check=True)
        require(not folder.is_symlink(), "Package source is a symlink")
        require(capture(["git", "rev-parse", "HEAD"], folder) == p["rev"],
                "Package revision mismatch: " + p["name"])
        require(capture(["git", "remote", "get-url", "origin"], folder).removesuffix(".git") ==
                p["url"].removesuffix(".git"), "Package remote mismatch: " + p["name"])
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=folder, check=True)
        result[p["name"]] = p["rev"]
    return result


def regular_files(root):
    root = Path(root)
    require(root.is_dir() and not root.is_symlink(), "Missing or unsafe object directory")
    result = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "Symlink in dependency objects")
        if path.is_file():
            result[path.relative_to(root).as_posix()] = digest(path)
    return result


def validate_receipt(receipt, expected_campaign, package_revisions):
    require(receipt.get("schema") == SCHEMA and receipt.get("accepted") is True,
            "Foundation has no accepted receipt")
    for key, value in expected_campaign.items():
        require(receipt.get(key) == value, "Foundation belongs to another campaign: " + key)
    require(receipt.get("repository") == REPOSITORY and receipt.get("sourceCommit") == SOURCE_COMMIT,
            "Foundation source identity differs")
    require(receipt.get("configuration") == CONFIG, "Foundation configuration differs")
    require(receipt.get("packageRevisions") == package_revisions, "Foundation package revisions differ")
    expected = sorted(n for n in package_revisions if n != "GRH")
    require(receipt.get("builtPackages") == expected, "Incomplete foundation package set")
    require(receipt.get("compilerCommit") == LEAN_COMMIT, "Wrong foundation compiler")
    require(receipt.get("cacheDownloads") is False and receipt.get("previousObjectsUsed") is False,
            "Foundation reused a previous compiled cache")
    require(receipt.get("emptyBuildDirectoriesVerified") is True and
            receipt.get("buildExitCode") == 0, "Incomplete clean foundation build")
    require(receipt.get("buildCommand") == ["lake", "--no-cache", "--rehash", "build"] +
            ["@" + n for n in expected], "Unexpected foundation build command")
    require(receipt.get("widgetSourceBuildCommand") ==
            ["lake", "--no-cache", "--rehash", "build", "widgetJsAll"] and
            receipt.get("widgetSourceBuildExitCode") == 0 and
            receipt.get("widgetSourceBuildLogSha256"), "Widget assets were not built from source")
    require(receipt.get("objectCount", 0) > 0 and receipt.get("objectInventorySha256"),
            "Foundation object inventory missing")


def build_foundation(repo, out):
    repo, out = Path(repo).resolve(), Path(out).resolve()
    require(not out.exists(), "Foundation output must be absent")
    out.mkdir(parents=True)
    state = {"schema": SCHEMA, "accepted": False, **campaign(), "repository": REPOSITORY,
             "sourceCommit": SOURCE_COMMIT, "configuration": CONFIG, "compilerCommit": LEAN_COMMIT,
             "cacheDownloads": False, "previousObjectsUsed": False}
    started = time.monotonic()
    save(out / "foundation-status.json", state)
    try:
        packages = check_config(repo)
        state["packageRevisions"] = source_packages(repo, fetch=True)
        roots = [repo / ".lake/build"] + [repo / ".lake/packages" / p["name"] /
                 (p.get("subDir") or "") / ".lake/build" for p in packages]
        require(all(not r.exists() for r in roots), "A build directory predates the clean campaign")
        state["emptyBuildDirectoriesVerified"] = True
        env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1", LEAN_NUM_THREADS="2")
        version = capture(["lean", "--version"], repo)
        require("version 4.35.0," in version and LEAN_COMMIT in version, "Wrong Lean distribution")
        state["leanVersion"] = version
        # Mathlib's exact dependency configuration intentionally rejects a
        # fresh widget JS build. Build that pinned source target in its own
        # package context first; the parent build then uses this run's trace.
        # No Lean object or third-party prebuilt widget archive is restored.
        widget_command = ["lake", "--no-cache", "--rehash", "build", "widgetJsAll"]
        state["widgetSourceBuildCommand"] = widget_command
        widget_root = repo / ".lake/packages/proofwidgets"
        with (out / "widget-source-build.log").open("wb") as log:
            widget = subprocess.run(widget_command, cwd=widget_root, env=env,
                                    stdout=log, stderr=subprocess.STDOUT, timeout=1200)
        state["widgetSourceBuildExitCode"] = widget.returncode
        require(widget.returncode == 0, "Fresh widget source build failed; see widget-source-build.log")
        state["widgetSourceBuildLogSha256"] = digest(out / "widget-source-build.log")
        built = sorted(p["name"] for p in packages if p["name"] != "GRH")
        command = ["lake", "--no-cache", "--rehash", "build"] + ["@" + n for n in built]
        state.update(builtPackages=built, buildCommand=command, status="building-source-packages")
        save(out / "foundation-status.json", state)
        with (out / "source-build.log").open("wb") as log:
            process = subprocess.Popen(command, cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT)
            try:
                while process.poll() is None:
                    print(f"Foundation source build running: {int(time.monotonic()-started)}s; "
                          f"log bytes {(out / 'source-build.log').stat().st_size}", flush=True)
                    time.sleep(30)
                state["buildExitCode"] = process.returncode
            finally:
                if process.poll() is None:
                    process.terminate()
                    process.wait(timeout=30)
        require(state["buildExitCode"] == 0, "Fresh foundation build failed; see source-build.log")
        require(source_packages(repo) == state["packageRevisions"], "Dependency sources changed during build")
        check_config(repo)
        dependency_objects = out / "dependency-objects"
        dependency_objects.mkdir()
        widget_assets = dependency_objects / "package-assets/proofwidgets/widget"
        require((widget_root / "widget/js/lake.trace").is_file(), "Fresh widget JS trace is absent")
        shutil.copytree(widget_root / "widget/js", widget_assets / "js")
        # Lake file-target traces live beside their source file, outside the
        # normal .lake/build directory. Preserve generated lockfile metadata.
        for name in ("package-lock.json.trace", "package-lock.json.hash",
                     "package.json.hash", "rollup.config.js.hash", "tsconfig.json.hash"):
            source = widget_root / "widget" / name
            if source.is_file():
                shutil.copyfile(source, widget_assets / name)
        source_inventory = {}
        for p in packages:
            source_root = repo / ".lake/packages" / p["name"]
            names = subprocess.check_output(["git", "ls-files", "-z"], cwd=source_root).split(b"\0")
            for raw in names:
                if raw:
                    name = raw.decode()
                    source_inventory[p["name"] + "/" + name] = digest(source_root / name)
            if p["name"] == "GRH":
                require(not (source_root / "grh-compact/.lake/build").exists(),
                        "GRH proofs unexpectedly entered the foundation")
                continue
            build_root = source_root / (p.get("subDir") or "") / ".lake/build"
            require(build_root.is_dir(), "Package did not build: " + p["name"])
            require(any((build_root / "lib/lean").rglob("*.olean")),
                    "Package emitted no Lean objects: " + p["name"])
            shutil.copytree(build_root, dependency_objects / "package-builds" / p["name"])
        objects = regular_files(dependency_objects)
        require("package-builds/mathlib/lib/lean/Mathlib.olean" in objects,
                "Complete Mathlib root did not build")
        save(out / "foundation-objects.json", objects)
        save(out / "foundation-sources.json", source_inventory)
        state.update(accepted=True, status="fresh-foundation-accepted", objectCount=len(objects),
                     objectInventorySha256=digest(out / "foundation-objects.json"),
                     sourceInventorySha256=digest(out / "foundation-sources.json"),
                     sourceBuildLogSha256=digest(out / "source-build.log"), elapsedSeconds=time.monotonic()-started)
        validate_receipt(state, campaign(), state["packageRevisions"])
        save(out / "foundation-receipt.json", state)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as output:
                output.write("receipt_sha256=" + digest(out / "foundation-receipt.json") + "\n")
    except BaseException:
        state["accepted"] = False
        state["status"] = "foundation-incomplete"
        (out / "failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        save(out / "foundation-status.json", state)


def verify_fresh_environment(repo: Path, receipt_path: Path, dependency_objects: Path) -> dict:
    repo, receipt_path = Path(repo).resolve(), Path(receipt_path).resolve()
    require(not Path(dependency_objects).is_symlink(), "Unsafe object directory symlink")
    dependency_objects = Path(dependency_objects).resolve()
    expected_digest = os.environ.get("EXPECTED_FOUNDATION_RECEIPT_SHA256")
    require(expected_digest and len(expected_digest) == 64 and digest(receipt_path) == expected_digest,
            "Foundation receipt differs from the producing job output")
    receipt = json.loads(receipt_path.read_text())
    packages = source_packages(repo, fetch=True)
    validate_receipt(receipt, campaign(), packages)
    inventory_path = receipt_path.parent / "foundation-objects.json"
    require(digest(inventory_path) == receipt["objectInventorySha256"], "Object manifest changed")
    inventory = json.loads(inventory_path.read_text())
    require(len(inventory) == receipt["objectCount"], "Object count differs")
    for name in inventory:
        relative = PurePosixPath(name)
        require(relative.as_posix() == name and not relative.is_absolute() and
                all(x not in {"", ".", ".."} for x in relative.parts), "Unsafe object path")
        package_object = (len(relative.parts) > 3 and relative.parts[0] == "package-builds" and
                          relative.parts[1] in receipt["builtPackages"])
        widget_asset = (len(relative.parts) >= 4 and
                        relative.parts[:3] == ("package-assets", "proofwidgets", "widget"))
        require(package_object or widget_asset, "Unexpected object family")
    require(regular_files(dependency_objects) == inventory, "Fresh dependency objects changed or incomplete")
    source_inventory_path = receipt_path.parent / "foundation-sources.json"
    require(digest(source_inventory_path) == receipt["sourceInventorySha256"], "Source inventory changed")
    sources = json.loads(source_inventory_path.read_text())
    for name, expected in sources.items():
        relative = PurePosixPath(name)
        require(not relative.is_absolute() and ".." not in relative.parts and
                relative.parts[0] in packages, "Unsafe source inventory path")
        require(digest(repo / ".lake/packages" / name) == expected, "Source bytes differ: " + name)
    version = capture(["lean", "--version"], repo)
    require(version == receipt["leanVersion"], "Consumer compiler differs")
    prefix = Path(capture(["lean", "--print-prefix"], repo)).resolve()
    require(LEAN_COMMIT in version, "Wrong compiler commit")
    search = [str(dependency_objects / "package-builds" / n / "lib/lean")
              for n in receipt["builtPackages"]]
    search.append(str(prefix / "lib/lean"))
    return {"accepted": True, "leanPath": os.pathsep.join(search), "leanPrefix": str(prefix),
            "leanVersion": version, "mathlibCommit": MATHLIB_COMMIT,
            "packageRevisions": packages, "receiptSha256": digest(receipt_path),
            **campaign(), "sourceCommit": SOURCE_COMMIT}


if __name__ == "__main__":
    def interrupted(signum, _frame):
        raise TimeoutError(f"Foundation source rebuild interrupted by signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    build = commands.add_parser("build")
    build.add_argument("--repo", type=Path, required=True)
    build.add_argument("--out", type=Path, required=True)
    verify = commands.add_parser("verify")
    for name in ("repo", "receipt", "objects"):
        verify.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    if args.command == "build":
        build_foundation(args.repo, args.out)
    else:
        print(json.dumps(verify_fresh_environment(args.repo, args.receipt, args.objects), indent=2))
