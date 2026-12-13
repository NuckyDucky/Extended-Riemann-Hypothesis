"""Authenticate the complete Windows Dottie release without cross-ABI restoration."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()

def run(work):
    p = json.loads((HERE / "windows-dottie-checkpoint.json").read_text())
    require(os.environ.get("GITHUB_REPOSITORY") == p["repository"], "Wrong repository")
    work.mkdir(parents=True, exist_ok=False)
    files = work / "downloads"
    files.mkdir()
    meta = json.loads(subprocess.check_output(["gh", "api", "repos/" +
                     p["repository"] + "/releases/tags/" + p["tag"]]))
    require(meta["id"] == p["releaseId"] and meta["target_commitish"] == p["sourceCommit"]
            and not meta["draft"], "Checkpoint release identity changed")
    observed = {a["name"]: (a["id"], a["size"], a["digest"], a["state"]) for a in meta["assets"]}
    expected = {a["name"]: (a["id"], a["bytes"], "sha256:" + a["sha256"], "uploaded")
                for a in p["assets"]}
    require(observed == expected, "Release asset metadata changed")
    subprocess.run(["gh", "release", "download", p["tag"], "--repo",
                    p["repository"], "--dir", str(files)], check=True)
    require({x.name for x in files.iterdir()} == set(expected), "Missing/extra release member")
    for a in p["assets"]:
        f = files / a["name"]
        require(f.is_file() and not f.is_symlink() and f.stat().st_size == a["bytes"]
                and digest(f) == a["sha256"], "Release asset bytes changed: " + a["name"])
    sums = {}
    for line in (files / "SHA256SUMS.txt").read_text(encoding="utf-8-sig").splitlines():
        hit = re.fullmatch(r"([0-9a-fA-F]{64})  (.+)", line)
        require(hit and hit[2] not in sums, "Malformed checksum manifest")
        sums[hit[2]] = hit[1].lower()
    require(sums == {a["name"]: a["sha256"] for a in p["assets"]
                      if a["name"] != "SHA256SUMS.txt"}, "Local checksum manifest differs")
    metadata = json.loads((files / "checkpoint.json").read_text(encoding="utf-8-sig"))
    require(metadata["sourceCommit"] == p["sourceCommit"] and
            metadata["target"] == p["buildTarget"] and metadata["platform"] == "Windows"
            and p["leanCommit"] in metadata["lean"], "Local toolchain metadata differs")
    log = (files / "build.log").read_bytes()
    # PowerShell may store Unicode or UTF-8. The completion marker is ASCII.
    require(b"Build completed successfully (10598 jobs)." in log or
            "Build completed successfully (10598 jobs).".encode("utf-16-le") in log,
            "Missing successful build marker")
    archive = files / (p["tag"] + ".7z.001")
    with (work / "archive-test.log").open("wb") as out:
        subprocess.run(["7z", "t", str(archive)], stdout=out, stderr=subprocess.STDOUT, check=True)
    test = (work / "archive-test.log").read_text(errors="replace")
    require("Everything is Ok" in test, "No complete archive integrity marker")
    for field, val in (("Files", p["reportedFileCount"]), ("Size", p["reportedUncompressedBytes"])):
        require(re.search(r"(?m)^" + field + r":\s*" + str(val) + r"\s*$", test),
                "Archive census differs: " + field)
    raw = subprocess.check_output(["7z", "l", "-slt", "-ba", str(archive)]).decode("utf-8", "replace")
    names = [s.replace("\\", "/") for s in re.findall(r"(?m)^Path = (.+)\r?$", raw)]
    require(names and len(names) == len(set(names)), "Missing/duplicate archive paths")
    for n in names:
        path = PurePosixPath(n)
        require(not path.is_absolute() and ".." not in path.parts and ":" not in n,
                "Unsafe archive path")
    wanted = ["lakefile.dottie-local.toml", "lean-toolchain", "lake-manifest.json",
              ".lake/dottie-local-source/DottieLocalAll.lean"]
    require(set(wanted) <= set(names) and ".lake/build/lib/lean/DottieLocalAll.olean" in names,
            "Generated target, config or root proof object absent")
    extracted = {}
    for name in wanted:
        data = subprocess.check_output(["7z", "e", "-so", str(archive), name])
        require(0 < len(data) < 32 * 1024 * 1024, "Unexpected metadata payload: " + name)
        f = work / ("archived-" + PurePosixPath(name).name)
        f.write_bytes(data)
        extracted[name] = {"file": f.name, "bytes": len(data), "sha256": digest(f)}
    require((work / "archived-lean-toolchain").read_text().strip() ==
            "leanprover/lean4:v4.35.0", "Archived Lean toolchain differs")
    conf = tomllib.loads((work / "archived-lakefile.dottie-local.toml").read_text())
    require([x.get("rev") for x in conf.get("require", []) if x["name"] == "mathlib"] ==
            [p["mathlibCommit"]], "Archived Mathlib pin differs")
    modules = []
    for line in re.findall(r"(?m)^(?:(?:public|private|meta) )*import\s+([^\n]+)",
                          (work / "archived-DottieLocalAll.lean").read_text()):
        modules.extend(line.split("--", 1)[0].split())
    owners = {}
    for lib in conf["lean_lib"]:
        for name in dict.fromkeys(lib.get("roots", [lib["name"]]) + lib.get("globs", [])):
            if not name.endswith((".+", ".*")):
                owners.setdefault(name, []).append({"library": lib["name"], "srcDir": lib.get("srcDir", ".")})
    member_set = set(names)
    rows = []
    for name in modules:
        object_path = ".lake/build/lib/lean/" + name.replace(".", "/") + ".olean"
        rows.append({"module": name, "registeredOwners": owners.get(name, []),
                     "expectedObject": object_path, "objectPresent": object_path in member_set})
    (work / "checkpoint-inventory.json").write_text(json.dumps({
        "schema": "erh-windows-dottie-authenticated-inventory-v1", "release": p["tag"],
        "assetBytesAuthenticated": True, "archiveIntegrityPassed": True,
        "checksumManifestMatched": True, "archiveFileCount": p["reportedFileCount"],
        "archiveUncompressedBytes": p["reportedUncompressedBytes"],
        "directTargetImports": rows, "extractedMetadata": extracted,
        "platform": p["platform"], "linuxObjectRestorationPerformed": False,
        "kernelReplayPerformed": False, "proofAcceptanceIssued": False,
    }, indent=2) + "\n")
    print("WINDOWS_DOTTIE_ARCHIVE_AUTHENTICATED", len(rows), "direct target imports", flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    run(parser.parse_args().work.resolve())
