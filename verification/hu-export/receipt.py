import hashlib
import json
import shutil
import sys
import tarfile
from pathlib import Path, PurePosixPath


STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
LEAN_ACCEPTS = "Lean default kernel accepts the solution"
RELEASE = "https://github.com/Rogerhu12/hecke-seven-eighths/releases/tag/lake-cache-c77efa9"
MATHLIB = "0493595ecd5da8ef14742febab99728f98e948e8"
TAUCETI = "c197d7bdbae257e85d23443c89aa7cd34c13410b"


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def phase(path, name, milestone, code, start, resources):
    write_json(path, {"phase": name, "milestone": milestone, "exitCode": int(code),
                      "startedUtc": start, "resources": Path(resources).read_text().splitlines()})


def manifest(path, revision, asset, sha):
    data = read_json(path)
    require(data["commit"] == revision and data["tag"] == "lake-cache-c77efa9", "Wrong Hu release identity")
    require(data["lean_toolchain"] == "leanprover/lean4:v4.35.0-rc3", "Wrong cache toolchain")
    require(data["parts"] == [{"name": asset, "bytes": 1_592_731_266, "sha256": sha}], "Wrong cache asset")
    require(data["uncompressed_bytes"] == 6_562_528_875, "Wrong unpacked cache size")
    require(set(data["build_roots"]) == {".lake/build", "vendor/class-field-theory/.lake/build",
                                        ".lake/packages/TauCeti/.lake/build"}, "Unexpected cache roots")
    require(not data["excluded_module_prefixes"] and not data["skipped_stale_modules"], "Incomplete release cache")


def restore(path, *libraries):
    destination = Path(path).resolve(strict=True)
    roots = tuple(PurePosixPath(library) for library in libraries)
    counts = {root: 0 for root in roots}
    suffixes = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.private", ".ir.server")
    with tarfile.open(fileobj=sys.stdin.buffer, mode="r|") as archive:
        for member in archive:
            relative = PurePosixPath(member.name)
            require(not relative.is_absolute() and ".." not in relative.parts, "Unsafe release archive path")
            root = next((root for root in roots if relative.is_relative_to(root)), None)
            if root is None or not relative.name.endswith(suffixes):
                continue
            require(member.isfile(), f"Expected a regular Lean object: {relative}")
            target = destination.joinpath(*relative.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(member) as source, target.open("xb") as output:
                shutil.copyfileobj(source, output)
            if relative.name.endswith(".olean"):
                counts[root] += 1
    while sys.stdin.buffer.read(1024 * 1024):
        pass
    for root, count in counts.items():
        require(count > 0, f"No Lean objects restored under {root}")
        print(f"Restored {count} Lean modules under {root}", flush=True)


def inspect_export(path, roots, rc3_commit):
    names = {0: ""}
    expected_kinds = {name: "thm" if index == 0 else "def" for index, name in enumerate(roots)}
    found = {}
    axioms = set()
    with Path(path).open("rb") as stream:
        metadata = json.loads(next(stream))["meta"]
        require(metadata["lean"] == {"githash": rc3_commit, "version": "4.35.0-rc3"}, "Unexpected exporter version")
        require(metadata["format"]["version"] == "3.1.0", "Unexpected export format")
        for line in stream:
            # Expression nodes are the bulk of the export and are read by the official checker.
            if b'"ie":' in line or b'"il":' in line:
                continue
            record = json.loads(line)
            if "in" in record:
                key = "str" if "str" in record else "num"
                node = record[key]
                parent = names[node["pre"]]
                component = str(node["str" if key == "str" else "i"])
                names[record["in"]] = f"{parent}.{component}" if parent else component
            for kind in ("axiom", "def", "thm"):
                declaration = record.get(kind)
                if declaration is None:
                    continue
                name = names[declaration["name"]]
                if kind == "axiom":
                    axioms.add(name)
                if name in expected_kinds:
                    require(kind == expected_kinds[name] and "value" in declaration, f"No proof or value for {name}")
                    found[name] = {"kind": kind, "typeExpression": declaration["type"]}
    require(set(found) == set(roots), f"Missing declaration(s): {set(roots) - set(found)}")
    require(axioms == STANDARD_AXIOMS, f"Axioms in export: {sorted(axioms)}")
    return metadata, {name: found[name] for name in roots}, sorted(axioms)


def export(path, receipt, manifest_path, solution_sha, rc3_commit, *roots):
    metadata, declarations, axioms = inspect_export(path, roots, rc3_commit)
    cache_manifest = read_json(manifest_path)
    write_json(receipt, {"release": RELEASE, "sourceCommit": cache_manifest["commit"],
                         "mathlibCommit": MATHLIB, "taucetiCommit": TAUCETI,
                         "manifestSha256": digest(manifest_path), "cacheAsset": cache_manifest["parts"][0],
                         "uncompressedCacheBytes": cache_manifest["uncompressed_bytes"],
                         "solutionOleanSha256": solution_sha, "exportMetadata": metadata,
                         "exportSha256": digest(path), "exportBytes": Path(path).stat().st_size,
                         "declarations": declarations, "axiomsInExport": axioms})


def identity(path, receipt):
    data = read_json(receipt)
    require(Path(path).stat().st_size == data["exportBytes"] and digest(path) == data["exportSha256"],
            "Export no longer matches its receipt")
    return data


def accepted(path, receipt):
    require(identity(path, receipt)["accepted"] is True, "Stable acceptance is required to retain the export")


def verdict(path, export_receipt, receipt, lean, code, checker_log):
    original = identity(path, export_receipt)
    log = Path(checker_log)
    with log.open("rb") as stream:
        stream.seek(max(0, log.stat().st_size - 8192))
        tail = stream.read().decode("utf-8", errors="replace")
    accepted = int(code) == 0 and LEAN_ACCEPTS in tail.splitlines()
    write_json(receipt, {"accepted": accepted, "check": "leanchecker --from-export",
                         "toolchain": lean, "exitCode": int(code),
                         "exportSha256": original["exportSha256"], "exportBytes": original["exportBytes"],
                         "exportReceiptSha256": digest(export_receipt),
                         "declarations": list(original["declarations"]),
                         "axiomsInExport": original["axiomsInExport"],
                         "checkerOutputTail": tail})
    require(accepted, f"Stable kernel did not accept the export (exit {code})")


if __name__ == "__main__":
    operation, *args = sys.argv[1:]
    {"phase": phase, "manifest": manifest, "restore": restore, "export": export,
     "identity": identity, "accepted": accepted, "verdict": verdict}[operation](*args)
