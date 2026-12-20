"""Check the historical 4.37 target inventory and optionally rebuild it offline."""
import argparse
from contextlib import nullcontext
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
GRID = HERE.parent / "finite-grid-437/source"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


grid = load("grid", GRID / "build.py")
overlay = load("overlay", grid.VENDOR / "class-field-theory/materialize.py")
check, digest, lf = grid.check, grid.digest, grid.lf
base = grid.base


def joint(roots):
    imports = "".join(f"import {name}\n" for name in roots)
    return (imports + r'''
open Lean in
run_cmd do
  let xs := (← getEnv).header.moduleNames
  IO.FS.writeFile "loaded.txt" (String.intercalate "\n" (xs.toList.map Name.toString))
  IO.println s!"JOINTLY IMPORTED {xs.size}"
''').encode()


def inventory():
    shared = {}
    for row in lf(GRID / "sources.tsv").decode().splitlines():
        key = row.split("\t", 1)[0]
        check(key not in shared, f"Duplicate grid entry {key}")
        shared[key] = row
    rows = []
    for row in lf(HERE / "sources.tsv").decode().splitlines():
        if "\t" not in row:
            check(row in shared, f"Missing grid entry {row}")
            row = shared[row]
        rows.append(row)
    return rows


def sources(args):
    rows = inventory()
    roots = lf(HERE / "targets.txt").decode().splitlines()
    expected = json.loads(lf(HERE / "result.json"))
    pins = dict(compiler=base.COMPILER, mathlib=base.MATHLIB,
                inventory=digest(("\n".join(rows) + "\n").encode()),
                joint=digest(joint(roots)), checker=digest(lf(GRID / "ReplayRoot.lean")),
                ownerAudit=digest(lf(HERE / "CheckNames.lean")), targets=len(roots), modules=len(rows))
    check(all(expected[k] == v for k, v in pins.items()), "Source or checker inventory changed")
    check(roots and len(set(roots)) == len(roots), "Empty or duplicate target list")
    archive = args.archive.read_bytes()
    check(digest(archive) == grid.ARCHIVE, "Wrong source archive")
    origins = {"@openai": [args.openai], "@landau": args.landau, "@grh": [args.grh]}
    edits = {k: grid.patches(p) for k, p in {**grid.METHODS, "targets": HERE / "lean437.patch"}.items()}
    data, graph = {}, {}
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        check(len(z.namelist()) == len(z.NameToInfo), "Duplicate archive member")
        for row in rows:
            name, origin, method, before, after = row.split("\t")
            check(name not in data and name.split(".")[0] not in grid.LIBRARIES, f"Invalid owner {name}")
            rel = base.module_path(name).as_posix()
            if origin == "@archive":
                text = z.read("src/" + rel)
            elif origin in origins:
                folder = next((d for d in origins[origin] if (d / rel).is_file()), None)
                check(folder, f"Missing {origin} source {rel}")
                text = lf(grid.source_path(folder, rel))
            else:
                text = lf(grid.source_path(grid.ROOT, origin))
            check(digest(text) == before, f"Original hash mismatch for {name}")
            if method != "-":
                text = overlay._apply(text.decode(), edits[method].pop(rel))
            check(digest(text) == after, f"Final hash mismatch for {name}")
            parents = set()
            for line in base.IMPORT.findall(text.decode("utf-8-sig")):
                for dep in line.split("--", 1)[0].split():
                    if dep != "all" and dep.split(".")[0] not in grid.LIBRARIES:
                        check(dep in data, f"Missing or late import {dep} in {name}")
                        parents.add(dep)
            graph[name] = parents
            data[name] = text
    needed = set(roots)
    for name in reversed(graph):
        if name in needed:
            needed.update(graph[name])
    check(needed == data.keys(), f"Import closure differs at {sorted(needed ^ data.keys())[:5]}")
    check(not edits["targets"], "Unused target edits")
    check(sum(n.startswith("OAI.") for n in data) == expected["openai"], "Wrong historical input count")
    print(f"Verified {len(data)} sources for {len(roots)} targets", pins["inventory"], flush=True)
    return roots, data, expected


def verify_names(data, expected, log):
    entries = re.findall(r"^ALTERNATE (\S+) (\S+) (\S+)$", log, re.M)
    owners = {n for _, a, b in entries for n in (a, b)}
    done = re.findall(r"^REPLAYED (\S+)$", log, re.M)
    header = re.findall(r"^NAME_AGREEMENT (\d+) (\d+) (\d+)$", log, re.M)
    check(header == [(str(expected["declarations"]), str(expected["repeated"]), str(len(owners)))],
          "Missing or unexpected declaration name totals")
    check(owners <= data.keys() and sorted(owners) == sorted(done), "Incomplete individual replay")
    check(sorted(owners) == expected["variantOwners"] and len(entries) == expected["variants"],
          "Unexpected set of alternative proofs")


def verify(data, expected, imported, replayed):
    """Compare both Lean processes with the pinned result, retaining multiplicities."""
    loaded = lf(imported / "loaded.txt").decode().splitlines()
    modules = lf(replayed / "modules.txt").decode().splitlines()
    theorems = lf(replayed / "theorems.txt").decode().splitlines()
    upstream = set(modules).difference(data)
    check(len(set(modules)) == len(modules) and sorted(loaded) == sorted(modules),
          "Import and replay disagree")
    check(set(data).issubset(modules) and all(n.split(".")[0] in grid.LIBRARIES for n in upstream),
          "Unexpected module set")
    check(lf(replayed / "names.txt") == ",".join(data).encode(), "Wrong module order")
    log = lf(imported / "import.log").decode()
    replay = lf(replayed / "replay.log").decode()
    check(re.findall(r"^JOINTLY IMPORTED (\d+)$", log, re.M) == [str(len(loaded))],
          "Missing joint import confirmation")
    matches = re.findall(r"^KERNEL_REPLAY (\d+) modules, (\d+) declarations$", replay, re.M)
    check(len(matches) == 1 and int(matches[0][0]) == len(data), "Incomplete kernel replay")
    actual = dict(upstream=len(upstream), publicTheoremEntries=len(theorems),
                  uniquePublicNames=len(set(theorems)),
                  declarations=int(matches[0][1]),
                  moduleNames=digest("\n".join(sorted(modules)).encode()),
                  theoremNames=digest("\n".join(sorted(theorems)).encode()))
    for name, value in actual.items():
        check(value == expected[name], f"Unexpected {name} in replay")
    print(f"Kernel replay matched for {len(data)} modules and {actual['declarations']} declarations")


def build(roots, data, expected, args):
    gate = load("gate", args.gate).slot if args.gate else lambda _: nullcontext()
    with gate("target-preflight"):
        packages = base.packages(args.package_root.resolve(), False)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lib, audit = out / "lib", out / "audit"
    lib.mkdir()
    audit.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", ROOT437_AUDIT=str(audit), REPLAY_PROOF_OWNERS="1",
               LEAN_PATH=os.pathsep.join(map(str, [lib, *packages])))
    lean = ["lean", "-j1", "-M8500", "--tstack=65536", "-DmaxHeartbeats=3600000", "-DmaxRecDepth=4096"]

    def run(label, argv, stdin=None):
        with gate("target-replay" if label == "replay" else "target"):
            proc = subprocess.run([*lean, *argv], cwd=audit if stdin else lib, env=env,
                                  input=stdin, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = audit / (label + ".log")
        log.write_bytes(proc.stdout)
        if proc.returncode or b"sorryAx" in proc.stdout or b"uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"Lean failed for {label}, see {log}")

    objects = []
    for i, (name, text) in enumerate(data.items(), 1):
        src = base.module_path(name)
        obj = src.with_suffix(".olean")
        (lib / src).parent.mkdir(parents=True, exist_ok=True)
        (lib / src).write_bytes(text)
        run(name, ["-o", obj.as_posix(), src.as_posix()])
        objects.append((lib / obj).resolve(strict=True).as_posix())
        print(f"{i}/{len(data)} {name}", flush=True)
    check(len(set(objects)) == len(data) and not any("\n" in p for p in objects), "Invalid objects")
    (audit / "names.txt").write_bytes(",".join(data).encode())
    (audit / "objects.txt").write_bytes("\n".join(objects).encode())
    run("import", ["--stdin"], joint(roots))
    run("owners", ["--stdin"], lf(HERE / "CheckNames.lean"))
    verify_names(data, expected, lf(audit / "owners.log").decode())
    run("replay", ["--stdin"], lf(GRID / "ReplayRoot.lean"))
    verify(data, expected, audit, audit)
    (audit / "result.json").write_bytes((json.dumps(expected, indent=2) + "\n").encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=grid.ROOT / "standalone/sources.zip")
    parser.add_argument("--openai", type=Path, required=True, help="directory containing OAI")
    parser.add_argument("--landau", type=Path, required=True, action="append",
                        help="directory containing Development or Formalism, may be repeated")
    parser.add_argument("--grh", type=Path, required=True, help="directory containing Statements.lean")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="verify sources without running Lean")
    mode.add_argument("--out", type=Path, help="new build destination")
    parser.add_argument("--package-root", type=Path)
    parser.add_argument("--gate", type=Path, help="optional trusted local worker gate (exports slot)")
    args = parser.parse_args()
    if args.out and not args.package_root:
        parser.error("--out needs --package-root")
    roots, data, expected = sources(args)
    if args.out:
        build(roots, data, expected, args)


if __name__ == "__main__":
    main()
