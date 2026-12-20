"""Rebuild just the current-Mathlib source proof of the finite-grid result.

This is the historical argument, with its original external inputs.  The
separate cylinder checker continues to exclude the OpenAI proof modules.
"""
import argparse
import collections
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VENDOR = ROOT / "stable-ports/vendor"
sys.path.insert(0, str(ROOT / "verification/lean437"))
import check as base

ARCHIVE = "67d4ee4b08b9b51177f3bb899cda75334ac63ff4c9b40f8186aeadcc75bfc62d"
TARGET = "FieldTarget.FiniteGrid.supplied_erh"
SPEC = "FormalTargets.ExtendedRiemannHypothesis"
LIBRARIES = base.UPSTREAM | {"Lake", "ImportGraph", "ProofWidgets", "LeanSearchClient", "Plausible"}
METHODS = {
    "class-field-theory": VENDOR / "class-field-theory/lean437.patch",
    "openai-math": VENDOR / "openai-math/lean437.patch",
    "extra-owners": VENDOR / "extra-owners/lean437.patch",
    "grh": HERE / "grh.patch",
    "local": HERE / "lean437.patch",
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lf(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def source_path(folder, path):
    p = (folder / path).resolve(strict=True)
    check(p.is_relative_to(folder.resolve()) and p.suffix == ".lean", f"Invalid source path {path}")
    return p


def patches(path):
    """Each hunk is checked at its exact recorded line by the shared patch reader."""
    entries = {}
    lines = lf(path).decode().split("\n")
    i = 0
    while i < len(lines) - 1:
        check(lines[i].startswith("--- a/"), f"Invalid patch header in {path}")
        key = lines[i][6:]
        check(key not in entries and lines[i+1] == "+++ b/" + key, f"Invalid patch for {key}")
        first = i = i+2
        while i < len(lines) - 1 and not lines[i].startswith("--- a/"):
            i += 1
        entries[key] = lines[first:i]
    check(lines[i:] == [""], f"Truncated patch in {path}")
    return entries


def sources(args):
    spec = importlib.util.spec_from_file_location("overlay", VENDOR / "class-field-theory/materialize.py")
    overlay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(overlay)
    edits = {k: patches(v) for k, v in METHODS.items()}
    archive = args.archive.read_bytes()
    check(digest(archive) == ARCHIVE, "Unexpected historical source archive")
    origins = {"@landau": args.landau, "@openai": args.openai}
    graph, data, kinds = {}, {}, collections.Counter()
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        check(len(z.namelist()) == len(z.NameToInfo), "Duplicate archive member")
        for row in lf(HERE / "sources.tsv").decode().splitlines():
            name, origin, method, before, after = row.split("\t")
            rel = base.module_path(name).as_posix()
            check(name not in data and name.split(".")[0] not in LIBRARIES, f"Duplicate or reserved {name}")
            if origin == "@archive":
                text = z.read("src/" + rel)
            elif origin in origins:
                text = lf(source_path(origins[origin], rel))
            else:
                text = lf(source_path(ROOT, origin))
            check(digest(text) == before, f"Original hash mismatch for {name}")
            if method != "-":
                text = overlay._apply(text.decode(), edits[method].pop(rel))
            check(digest(text) == after, f"Final hash mismatch for {name}")
            kinds[method] += 1
            parents = set()
            for line in base.IMPORT.findall(text.decode("utf-8-sig")):
                for dep in line.split("--", 1)[0].split():
                    if dep != "all" and dep.split(".")[0] not in LIBRARIES:
                        check(dep in data, f"Undeclared or late import of {dep} from {name}")
                        parents.add(dep)
            graph[name] = parents
            data[name] = text
    needed = {"FiniteGridERH"}
    for name in reversed(graph):
        if name in needed:
            needed.update(graph[name])
    check(len(data) == 2414 and needed == data.keys(), "Unexpected import closure")
    check(sum(n.startswith("OAI.") for n in data) == 798, "Wrong historical OpenAI module count")
    check(all(not v for k, v in edits.items() if k != "extra-owners"), "Unapplied port changes")
    check(data[SPEC] == lf(ROOT / "verification/formal-target-integration/FormalTargets/ExtendedRiemannHypothesis.lean"),
          "Different target definition")
    print(f"Verified {len(data)} sources, {len(data)-kinds['-']} patched", flush=True)
    return data


def replay(data, audit, objects, run):
    """Check the goal and replay the full project closure in a second Lean process."""
    names = list(data)
    paths = [objects[n].resolve(strict=True).as_posix() for n in names]
    check(len(set(paths)) == len(names) and not any("\n" in p for p in paths), "Invalid objects")
    (audit / "names.txt").write_bytes(",".join(names).encode())
    (audit / "objects.txt").write_bytes("\n".join(paths).encode())
    statement = lf(HERE / "Statement437.lean")
    log = run("statement", ["--stdin"], statement)
    checks = re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", log, re.S)
    expected = {TARGET, "FieldTarget.Recovery.supplied_erh", "FieldTarget.Recovery.matrix_obstruction"}
    check(len(checks) == 3 and {n for n, _ in checks} == expected, "Missing axiom reports")
    for name, line in checks:
        check(set(re.split(r",\s*", line.strip())) == {"propext", "Classical.choice", "Quot.sound"},
              f"Unexpected axioms for {name}")
    checker = lf(HERE / "ReplayRoot.lean")
    out = run("replay", ["--stdin"], checker)
    match = re.search(r"^KERNEL_REPLAY (\d+) modules, (\d+) declarations\r?$", out, re.M)
    check(match and int(match[1]) == len(data), "Incomplete kernel replay")
    modules = (audit / "modules.txt").read_text(encoding="utf-8").splitlines()
    thms = (audit / "theorems.txt").read_text(encoding="utf-8").splitlines()
    upstream = set(modules).difference(data)
    check(set(data).issubset(modules) and all(n.split(".")[0] in LIBRARIES for n in upstream),
          "Unexpected preloaded modules")
    check(TARGET in thms, "Missing root theorem")
    print(match[0].strip())
    report = dict(target=TARGET, compiler=base.COMPILER, mathlib=base.MATHLIB,
                  spec=digest(data[SPEC]), statement=digest(statement), checker=digest(checker),
                  axioms=dict(checks), modules=len(data), upstream=len(upstream),
                  publicTheoremEntries=len(thms), declarations=int(match[2]),
                  inventory=digest(lf(HERE / "sources.tsv")))
    (audit / "result.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
    return report


def build(data, out, packages):
    paths = base.packages(packages.resolve(), False)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lib, audit = out / "lib", out / "audit"
    lib.mkdir()
    audit.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", ROOT437_AUDIT=str(audit),
               LEAN_PATH=os.pathsep.join(map(str, [lib, *paths])))
    lean = ["lean", "-j1", "-M8500", "--tstack=65536", "-DmaxHeartbeats=3600000", "-DmaxRecDepth=4096"]

    def run(label, argv, data_in=None):
        proc = subprocess.run([*lean, *argv], cwd=audit if data_in else lib, env=env,
                              input=data_in, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = audit / (label + ".log")
        log.write_bytes(proc.stdout)
        if proc.returncode or b"sorryAx" in proc.stdout or b"uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"Lean failed for {label}, see {log}")
        return proc.stdout.decode("utf-8")

    objects = {}
    for i, (name, text) in enumerate(data.items(), 1):
        path = base.module_path(name)
        obj = path.with_suffix(".olean")
        (lib / path).parent.mkdir(parents=True, exist_ok=True)
        (lib / path).write_bytes(text)
        run(name, ["-o", obj.as_posix(), path.as_posix()])
        objects[name] = lib / obj
        print(f"{i}/{len(data)} {name}", flush=True)
    replay(data, audit, objects, run)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "standalone/sources.zip")
    parser.add_argument("--openai", type=Path, required=True, help="directory containing the 37 OAI sources")
    parser.add_argument("--landau", type=Path, required=True, help="directory containing Development")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="verify sources and imports without Lean")
    mode.add_argument("--out", type=Path, help="new, empty build destination")
    parser.add_argument("--package-root", type=Path)
    args = parser.parse_args()
    if args.out and not args.package_root:
        parser.error("--out needs --package-root")
    data = sources(args)
    if args.out:
        build(data, args.out, args.package_root)
    else:
        print("Source inventory", digest(lf(HERE / "sources.tsv")))


if __name__ == "__main__":
    main()
