"""Reproduce the historical Liu entry points in an isolated Lean 4.37.0 build."""
import argparse
from contextlib import nullcontext
import importlib.util
import io
import json
import re
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
TARGETS = HERE.parents[1] / "target-replay-437"
spec = importlib.util.spec_from_file_location("target_replay", TARGETS / "build.py")
shared = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)
grid, base = shared.grid, shared.base
check, lf, digest = shared.check, shared.lf, shared.digest


def inventory():
    common = {}
    for row in lf(shared.GRID / "sources.tsv").decode().splitlines() + shared.inventory():
        name = row.split("\t", 1)[0]
        check(common.setdefault(name, row) == row, f"Conflicting common row for {name}")
    for line in lf(HERE / "sources.tsv").decode().splitlines():
        if "\t" not in line:
            check(line in common, f"No common source for {line}")
            line = common[line]
        yield line


def extract(text, recipe):
    """Keep whole one-based, inclusive source ranges with explicit imports and scope commands."""
    imports, *parts = recipe
    identifier = r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*"
    check(isinstance(imports, list) and len(imports) == len(set(imports))
          and all(re.fullmatch(identifier, n) for n in imports), "Invalid support imports")
    lines = text.decode().splitlines(keepends=True)
    out = [f"import {name}\n" for name in imports]
    last = 0
    for part in parts:
        if isinstance(part, str):
            check(part.endswith("\n") and "\r" not in part, "Unterminated scope command")
            for line in part.split("\n"):
                check(line in ("", "end") or re.fullmatch(fr"open(?: {identifier})+|end {identifier}", line),
                      f"Unexpected inserted command {line!r}")
            out.append(part)
        else:
            start, stop = part
            stop = len(lines) if stop is None else stop
            check(type(start) is int and type(stop) is int and last < start <= stop <= len(lines), f"Invalid range {start}..{stop}")
            out.extend(lines[start-1:stop])
            last = stop
    return "".join(out).encode()


def sources(args):
    rows = list(inventory())
    roots = lf(HERE / "targets.txt").decode().splitlines()
    check(len(set(roots)) == len(roots) == 14, "Expected fourteen distinct targets")
    outside = lf(TARGETS / "outside.tsv").decode().splitlines()
    check(set(roots) == {s.split("\t", 1)[0] for s in outside if s.startswith("Liu")},
          "Expected all Liu entries from the outside inventory")
    archive = args.archive.read_bytes()
    check(digest(archive) == grid.ARCHIVE, "Wrong source archive")
    origins = {"@openai": [args.openai], "@landau": args.landau}
    edits = {k: grid.patches(p) for k, p in
             {**grid.METHODS, "targets": TARGETS / "lean437.patch"}.items()}
    recipes = json.loads(lf(HERE / "support.json"))
    extracted = len(recipes)
    check(not set(roots).intersection(recipes), "Entry points cannot be sliced")
    data, graph = {}, {}
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        check(len(z.namelist()) == len(z.NameToInfo), "Ambiguous source archive")
        for row in rows:
            name, origin, method, before, after = row.split("\t")
            check(name not in data and name.split(".")[0] not in grid.LIBRARIES,
                  f"Duplicate or shadowed module {name}")
            rel = base.module_path(name).as_posix()
            if name in roots:
                check(name.startswith("Liu") and origin == f"verification/liu-cylinder/{rel}"
                      and method == "-" and before == after, f"Edited target {name}")
            if origin == "@archive":
                text = z.read("src/" + rel)
            elif origin in origins:
                root = next((d for d in origins[origin] if (d / rel).is_file()), None)
                check(root, f"Missing source {origin} {rel}")
                text = lf(grid.source_path(root, rel))
            else:
                text = lf(grid.source_path(grid.ROOT, origin))
            check(digest(text) == before, f"Original hash mismatch for {name}")
            if method == "extract":
                text = extract(text, recipes.pop(name))
            elif method != "-":
                text = shared.overlay._apply(text.decode(), edits[method].pop(rel))
            check(digest(text) == after, f"Final hash mismatch for {name}")
            graph[name] = set()
            for line in base.IMPORT.findall(text.decode("utf-8-sig")):
                for parent in line.split("--", 1)[0].split():
                    if parent != "all" and parent.split(".")[0] not in grid.LIBRARIES:
                        check(parent in data, f"Missing or late import {parent} in {name}")
                        graph[name].add(parent)
            data[name] = text
    check(not recipes, "Unused support recipes")
    needed = set(roots)
    for name in reversed(graph):
        if name in needed:
            needed.update(graph[name])
    check(needed == data.keys(), f"Incorrect import closure {sorted(needed ^ data.keys())[:5]}")
    pins = dict(compiler=base.COMPILER, mathlib=base.MATHLIB,
                inventory=digest(("\n".join(rows) + "\n").encode()),
                joint=digest(shared.joint(roots)), checker=digest(lf(shared.GRID / "ReplayRoot.lean")),
                ownerAudit=digest(lf(TARGETS / "CheckNames.lean")),
                support=digest(lf(HERE / "support.json")), selections=extracted,
                targets=len(roots), modules=len(rows), openai=sum(n.startswith("OAI.") for n in data))
    return roots, data, pins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=grid.ROOT / "standalone/sources.zip")
    parser.add_argument("--openai", type=Path, required=True, help="directory containing OAI")
    parser.add_argument("--landau", type=Path, required=True, action="append",
                        help="directory containing Development or Formalism, may be repeated")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="verify the inputs without invoking Lean")
    mode.add_argument("--out", type=Path, help="new build destination")
    parser.add_argument("--package-root", type=Path)
    parser.add_argument("--gate", type=Path, help="optional trusted local worker gate (exports slot)")
    args = parser.parse_args()
    if args.out and not args.package_root:
        parser.error("--out requires --package-root")
    roots, data, pins = sources(args)
    expected = json.loads(lf(HERE / "result.json"))
    check(all(expected[k] == v for k, v in pins.items()), "Source or checker inventory changed")
    print(f"Verified {len(data)} sources for {len(roots)} complete targets", pins["inventory"], flush=True)
    if args.out:
        shared.build(roots, data, expected, args)
        review = shared.load("liu_graphs", HERE / "audit.py")
        gate = shared.load("gate", args.gate).slot if args.gate else lambda _: nullcontext()
        with gate("liu-preflight"):
            packages = base.packages(args.package_root.resolve(), False)
        out = args.out.resolve()
        matrix = review.trace_matrix(out / "lib", out / "matrix", packages, data["LiuAudit"], gate)
        rows = review.compare(out / "lib" / "LiuCylinder.ndjson", matrix)
        (out / "audit" / "graphs.json").write_bytes((json.dumps(rows, indent=2) + "\n").encode())


if __name__ == "__main__":
    main()
