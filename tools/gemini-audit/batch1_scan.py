"""Collect lexical trust-boundary evidence from an exact repository checkout."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import zipfile

NEEDLES = ["sorry", "admit", "axiom ", "opaque", "unsafe", "native_decide",
           "implemented_by", "extern", "warn.sorry", "addDeclWithoutChecking", "skipKernelTC"]

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def collect(source, output, expected):
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
    if actual != expected:
        raise ValueError("Source checkout is not the requested immutable commit.")
    output.mkdir(parents=True, exist_ok=False)
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=source).decode("utf-8").split("\0")
    tracked = sorted(path for path in tracked if path)
    lean = [path for path in tracked if path.endswith(".lean")]
    listed = subprocess.check_output(
        ["rg", "--files", "--hidden", "--no-ignore", "-g", "*.lean", "-g", "!.git/**"],
        cwd=source, text=True).splitlines()
    if set(listed) != set(lean):
        raise ValueError("ripgrep and Git disagree about the complete Lean file inventory.")
    command = ["rg", "--line-number", "--with-filename", "--color", "never", "--fixed-strings",
               "--hidden", "--no-ignore", "--text", "-g", "*.lean", "-g", "!.git/**"]
    for needle in NEEDLES:
        command.extend(["-e", needle])
    command.append(".")
    with (output / "tracked-lean-matches.txt").open("wb") as stdout, \
         (output / "ripgrep-stderr.txt").open("wb") as stderr:
        checked = subprocess.run(command, cwd=source, stdout=stdout, stderr=stderr)
    if checked.returncode not in (0, 1):
        raise RuntimeError("ripgrep failed; see ripgrep-stderr.txt.")
    needle_bytes = {needle: needle.encode("utf-8") for needle in NEEDLES}
    counts = {needle: 0 for needle in NEEDLES}
    inventory = []
    matched_files = set()
    line_count = 0
    for path in lean:
        target = source / path
        inventory.append({"path": path, "bytes": target.stat().st_size, "sha256": digest(target)})
        with target.open("rb") as stream:
            for line in stream:
                hits = [name for name, value in needle_bytes.items() if value in line]
                if hits:
                    matched_files.add(path)
                    line_count += 1
                    for name in hits:
                        counts[name] += 1
    archive_records = []
    embedded_counts = {needle: 0 for needle in NEEDLES}
    embedded_files = 0
    embedded_lines = 0
    embedded_configs = []
    with (output / "embedded-lean-matches.txt").open("w", encoding="utf-8", newline="\n") as findings:
        for path in tracked:
            if not path.lower().endswith(".zip"):
                continue
            archive_record = {"path": path, "sha256": digest(source / path), "leanMembers": []}
            with zipfile.ZipFile(source / path) as archive:
                for member_index, member in enumerate(archive.infolist()):
                    if member.is_dir():
                        continue
                    name = member.filename
                    basename = Path(name).name
                    if basename in {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}:
                        content = archive.read(member).decode("utf-8")
                        config = {"archive": path, "member": name, "memberIndex": member_index}
                        if basename == "lake-manifest.json":
                            manifest = json.loads(content)
                            config["nonMathlibPackages"] = [
                                {"name": package.get("name"),
                                 "url": package.get("url"),
                                 "rev": package.get("rev"),
                                 "subDir": package.get("subDir", package.get("subdir")),
                                 "type": package.get("type"),
                                 "path": package.get("path")}
                                for package in manifest.get("packages", [])
                                if str(package.get("name", "")).lower() != "mathlib"]
                        else:
                            config["content"] = content
                        embedded_configs.append(config)
                    if not name.endswith(".lean"):
                        continue
                    embedded_files += 1
                    sha = hashlib.sha256()
                    size = 0
                    matches = 0
                    with archive.open(member) as stream:
                        for number, line in enumerate(stream, 1):
                            sha.update(line)
                            size += len(line)
                            hits = [key for key, value in needle_bytes.items() if value in line]
                            if hits:
                                matches += 1
                                embedded_lines += 1
                                for key in hits:
                                    embedded_counts[key] += 1
                                text = line.decode("utf-8", errors="backslashreplace").rstrip("\r\n")
                                findings.write(f"{path}!{name}:{number}:{text}\n")
                    if size != member.file_size:
                        raise ValueError("An embedded Lean source was not read in full.")
                    archive_record["leanMembers"].append(
                        {"member": name, "memberIndex": member_index, "bytes": size,
                         "sha256": sha.hexdigest(), "matchingLines": matches})
            archive_records.append(archive_record)
    summary = {
        "repository": "NuckyDucky/Extended-Riemann-Hypothesis",
        "commit": actual,
        "baseReadingPackageCommit": "388230f992d2b49255e26b648716bc497be9a781",
        "scope": "All tracked .lean files and every .lean member of every tracked ZIP archive.",
        "needles": NEEDLES,
        "matchingMethod": "Case-sensitive literal substrings. Comments and strings are included.",
        "interpretation": "Lexical hits are evidence for review, not a kernel verdict or an axiom-dependency report.",
        "ripgrepVersion": subprocess.check_output(["rg", "--version"], text=True).splitlines()[0],
        "ripgrepCommand": command,
        "ripgrepExitCode": checked.returncode,
        "trackedLeanFiles": len(lean),
        "trackedMatchingFiles": len(matched_files),
        "trackedMatchingLines": line_count,
        "trackedLineCountsByNeedle": counts,
        "zipArchives": len(archive_records),
        "embeddedLeanMembers": embedded_files,
        "embeddedMatchingLines": embedded_lines,
        "embeddedLineCountsByNeedle": embedded_counts,
        "embeddedConfigurationFiles": len(embedded_configs),
        "unscannedTrackedArchives": [
            path for path in tracked
            if path.lower().endswith((".7z", ".tar", ".tar.gz", ".tar.xz", ".tar.zst", ".tgz"))],
        "compilerInvoked": False,
    }
    for filename, content in [
        ("scan-summary.json", summary),
        ("tracked-lean-inventory.json", inventory),
        ("embedded-lean-inventory.json", archive_records),
        ("embedded-configurations.json", embedded_configs),
    ]:
        (output / filename).write_text(json.dumps(content, indent=2) + "\n", encoding="utf-8")
    with (output / "SHA256SUMS.txt").open("w", encoding="utf-8", newline="\n") as sums:
        for path in sorted(output.iterdir()):
            if path.name != "SHA256SUMS.txt":
                sums.write(f"{digest(path)}  {path.name}\n")
    print(json.dumps(summary, indent=2), flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--commit", required=True)
    arguments = parser.parse_args()
    collect(arguments.source.resolve(), arguments.output.resolve(), arguments.commit)
