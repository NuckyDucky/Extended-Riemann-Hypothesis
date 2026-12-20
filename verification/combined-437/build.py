"""Reconstruct the project or the historical Lean 4.37 graph. Work offline by default."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import graphlib
import heapq
from collections import Counter
from contextlib import ExitStack, nullcontext
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


target = load("combined_targets", HERE.parent / "target-replay-437/build.py")
grid, base, overlay = target.grid, target.base, target.overlay
vendor = load("combined_vendor", grid.VENDOR / "check.py")
check, digest, lf = grid.check, grid.digest, grid.lf
JOIN = ["DirichletMajorant", "DirichletPath", "DirichletSharp"]


def lines(values):
    return ("\n".join(values) + "\n").encode()


def compact_index():
    """Final source hashes for the historical library. Research builds need no copies of it."""
    folder = grid.VENDOR / "grh-compact"
    rows = {}
    for filename, fields in (("sha256.tsv", 3), ("unchanged.tsv", 2)):
        for line in lf(folder / filename).decode().splitlines():
            values = line.split("\t")
            name = values[0]
            check(len(values) == fields and name not in rows
                  and all(re.fullmatch("[0-9a-f]{64}", x) for x in values[1:]),
                  f"Invalid compact record for {name}")
            rows[name] = values[-1]
    check(len(rows) == 447, "Incomplete compact index")
    return rows


def inventory(*, index_only=False):
    """Use the grid, then the target and compact lists. Reject ANY source conflict."""
    base.manifest()
    rows = {}
    compact = {} if index_only else vendor.load_sources("grh-compact", None)[1]
    hashes = compact_index()
    if not index_only:
        check({n: digest(t) for n, t in compact.items()} == hashes, "Changed historical library")
        # Keep the original topological order for historical replay receipts.
        hashes = {n: hashes[n] for n in compact}

    def add(part, seq, fresh=False):
        seen = set()
        for row in seq:
            name, origin, method, before, after = row.split("\t")
            base.module_path(name)
            check(name not in seen and name.split(".")[0] not in grid.LIBRARIES,
                  f"Duplicate or reserved {part} module {name}")
            seen.add(name)
            check(re.fullmatch("[0-9a-f]{64}", before) and re.fullmatch("[0-9a-f]{64}", after),
                  f"Bad hash for {name}")
            if name in rows:
                check(not fresh and rows[name][-1] == after, f"Conflicting sources for {name}")
            else:
                rows[name] = (origin, method, before, after)

    add("grid", lf(target.GRID / "sources.tsv").decode().splitlines())
    add("targets", target.inventory())
    add("compact", ("\t".join([n, "@compact", "-", h, h]) for n, h in hashes.items()))
    add("native", lf(HERE / "sources.tsv").decode().splitlines(), fresh=True)
    add("extended", lf(HERE / "extended.tsv").decode().splitlines(), fresh=True)
    return rows, compact


def signature(rows):
    native = lf(HERE / "native.txt").decode().splitlines()
    check(native and native == sorted(set(native)) and set(native) <= rows.keys(),
          "Invalid list of native modules")
    encoded = lines("\t".join([n, *rows[n]]) for n in sorted(rows))
    return dict(compiler=base.COMPILER, mathlib=base.MATHLIB, modules=len(rows),
                openai=sum(n.startswith("OAI.") for n in rows), inventory=digest(encoded),
                native=len(native), nativeNames=digest(lines(native)),
                patch=digest(lf(HERE / "lean437.patch")),
                extension=digest(lf(HERE / "extended.patch")))


def parse_imports(data):
    return sorted({d for line in base.IMPORT.findall(data.decode("utf-8-sig"))
                   for d in line.split("--", 1)[0].split()
                   if d != "all" and d.split(".")[0] not in grid.LIBRARIES})


def project_sources():
    """Resolve every group of the research port with the same source ownership rules."""
    base.manifest()
    group_roots = {s: set(ns) for s, ns in base.SCOPES.items()}
    selected = sorted(set.union(*group_roots.values()))
    public = sorted({n for s, ns in group_roots.items() if s not in base.VENDOR_SCOPES for n in ns})
    strict = base.plan(public, vendor=False)
    graph = base.plan(selected, vendor=True)
    check(all(graph[n] == row for n, row in strict.items()), "Vendor lookup changed an owner")
    check("StableResults" in graph and set(selected) <= graph.keys(), "Missing project root")
    data = {}
    for name, (path, parents) in graph.items():
        check(name.split(".")[0] not in {"OpenAI", "OAI"} | grid.LIBRARIES, f"Excluded owner {name}")
        text = lf(grid.source_path(grid.ROOT, path.as_posix()))
        check(parse_imports(text) == sorted(set(parents)) and set(parents) <= data.keys(),
              f"Project import graph changed at {name}")
        data[name] = text
    roots = sorted(data.keys() - {p for _, parents in graph.values() for p in parents})
    check(roots and set(roots) <= set(selected), "Unexpected project roots")
    rows, _ = inventory(index_only=True)
    check(signature(rows) == json.loads(lf(HERE / "snapshot.json")), "Historical inventory changed")
    common = rows.keys() & data.keys()
    for name in common:
        check(rows[name][-1] == digest(data[name]), f"Historical source mismatch for {name}")
    order = digest(lines(f"{n}\t{digest(t)}" for n, t in data.items()))
    print(f"Project: {len(group_roots)} groups, {len(selected)} requested roots, "
          f"{len(roots)} outer roots and {len(data)} modules", flush=True)
    print(f"Same source hash for all {len(common)} shared historical names. Order {order}", flush=True)
    return roots, data


def sources(args):
    if getattr(args, "project", False):
        return project_sources()
    rows, compact = inventory()
    pins = signature(rows)
    check(pins == json.loads(lf(HERE / "snapshot.json")), "Changed versions or inventory")
    selected = args.root or (JOIN if args.dirichlet else None)
    if args.native:
        selected = lf(HERE / "native.txt").decode().splitlines()
    if args.core or args.extended:
        extra = {r.split("\t")[0] for r in lf(HERE / "extended.tsv").decode().splitlines()}
        selected = [n for n in rows if (n in extra) == args.extended]
    origins = {"@openai": [args.openai], "@landau": args.landau, "@grh": [args.grh],
               "@tau": [args.tau], "@dedekind": args.dedekind}
    edits = {k: grid.patches(p) for k, p in {
        **grid.METHODS, "targets": target.HERE / "lean437.patch", "native": HERE / "lean437.patch",
        "extended": HERE / "extended.patch",
    }.items()}
    data, graph, visiting = {}, {}, set()
    archive = None

    def visit(name):
        nonlocal archive
        if name in data:
            return
        check(name in rows, f"Missing source for {name}")
        check(name not in visiting, f"Import cycle at {name}")
        visiting.add(name)
        origin, method, before, after = rows[name]
        rel = base.module_path(name).as_posix()
        if origin == "@archive":
            if archive is None:
                raw = args.archive.read_bytes()
                check(digest(raw) == grid.ARCHIVE, "Wrong historical source archive")
                archive = stack.enter_context(zipfile.ZipFile(io.BytesIO(raw)))
                check(len(archive.namelist()) == len(archive.NameToInfo), "Duplicate archive entry")
            text = archive.read("src/" + rel)
        elif origin == "@compact":
            text = compact[name]
        elif origin in origins:
            # The pinned repository contains its class field library in a subtree.
            if origin == "@dedekind" and not name.startswith("DedekindZetaZeroFree."):
                subpath = "vendor/class-field-theory/Lean4/" + rel
            else:
                subpath = rel
            paths = ((d, path) for d in origins[origin] if d
                     for path in dict.fromkeys((subpath, rel)) if (d / path).is_file())
            path = next(paths, None)
            check(path, f"Need --{origin[1:]} with {subpath}")
            text = lf(grid.source_path(*path))
        else:
            text = lf(grid.source_path(grid.ROOT, origin))
        check(digest(text) == before, f"Wrong original {name}")
        if method != "-":
            check(method in edits and rel in edits[method], f"Missing {method} edit for {name}")
            text = overlay._apply(text.decode(), edits[method].pop(rel))
        check(digest(text) == after, f"Wrong final {name}")
        graph[name] = parse_imports(text)
        for parent in graph[name]:
            visit(parent)
        visiting.remove(name)
        data[name] = text

    with ExitStack() as stack:
        for name in selected or rows:
            visit(name)
    if not selected:
        check(data.keys() == rows.keys() and not edits["native"] and not edits["extended"],
              "Incomplete combined inventory")
    roots = sorted(data.keys() - {p for parents in graph.values() for p in parents})
    check(roots, "No roots")
    if args.extended:
        check(not edits["extended"] and extra <= data.keys(), "Incomplete extension")
    if args.core:
        check(len(data) == 4049 and len(roots) == 78, "Core closure changed")
    if args.dirichlet:
        check(roots == JOIN and len(data) == 214, "Dirichlet closure changed")
    if args.native:
        check(len(roots) == 57 and len(data) == 2819, "Native closure changed")
    if roots == JOIN:
        receipt = json.loads(lf(HERE / "dirichlet.json"))
        order = digest(lines(f"{n}\t{digest(t)}" for n, t in data.items()))
        check(order == receipt["order"] and roots == receipt["roots"]
              and receipt["modules"] == len(data) and receipt["compiler"] == base.COMPILER
              and receipt["mathlib"] == base.MATHLIB, "Dirichlet replay inputs changed")
    print(f"Checked {len(data)} sources and {len(roots)} roots against {pins['inventory']}", flush=True)
    print("Origins", dict(Counter(rows[n][0].split("/")[0] for n in data)), flush=True)
    return roots, data


def export(out, roots, data):
    """Write only checked project sources to a new directory. Never modify a shared tree."""
    out.mkdir(parents=True, exist_ok=False)
    lib = out / "lib"
    lib.mkdir()
    for name, text in data.items():
        src = lib / base.module_path(name)
        src.parent.mkdir(parents=True, exist_ok=True)
        with src.open("xb") as f:
            f.write(text)
    (out / "roots.txt").write_bytes(lines(roots))
    (out / "order.tsv").write_bytes(lines(f"{n}\t{digest(t)}" for n, t in data.items()))
    return lib


def compile_order(data, jobs, compile_one):
    """Build each name once. Release its consumers only after Lean has exited successfully."""
    if jobs == 1:
        for name in data:
            compile_one(name)
        return
    graph = {n: parse_imports(t) for n, t in data.items()}
    sorter = graphlib.TopologicalSorter(graph)
    sorter.prepare()
    # Favor the longer chains. Keep object and report order independent of completion order.
    depth = {n: 0 for n in graph}
    for name in reversed(graph):
        for source in graph[name]:
            depth[source] = max(depth[source], depth[name] + 1)
    pending, ready = {}, []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while sorter.is_active():
            for n in sorter.get_ready():
                heapq.heappush(ready, (-depth[n], n))
            while ready and len(pending) < jobs:
                _, name = heapq.heappop(ready)
                pending[pool.submit(compile_one, name)] = name
            check(pending, "No buildable module")
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                sorter.done(pending.pop(task))


def build(args, roots, data):
    gate = load("gate", args.gate).slot if args.gate else lambda _: nullcontext()
    with gate("combined-preflight"):
        packages = base.packages(args.package_root.resolve(), False)
    out = args.out.resolve()
    lib = export(out, roots, data)
    audit = out / "audit"
    audit.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", ROOT437_AUDIT=str(audit), REPLAY_PROOF_OWNERS="1",
               LEAN_PATH=os.pathsep.join(map(str, [lib, *packages])))
    lean = ["lean", "-j1", "-M8500", "--tstack=65536", "-DmaxHeartbeats=3600000", "-DmaxRecDepth=4096"]

    def run(name, argv, stdin=None):
        with gate("combined"):
            proc = subprocess.run([*lean, *argv], cwd=lib if stdin is None else audit, env=env,
                                  input=stdin, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = audit / (name + ".log")
        log.write_bytes(proc.stdout)
        if proc.returncode or b"sorryAx" in proc.stdout or b"uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"Lean failed for {name}, see {log}\n{proc.stdout[-1500:].decode(errors='replace')}")
        return lf(log).decode()

    position = {name: i for i, name in enumerate(data, 1)}

    def compile_one(name):
        src = base.module_path(name)
        obj = src.with_suffix(".olean")
        check((lib / src).read_bytes() == data[name], f"Source changed for {name}")
        flags = ["-DautoImplicit=false"] if getattr(args, "project", False) and name.startswith("Liu") else []
        run(name, [*flags, "-o", obj.as_posix(), src.as_posix()])
        print(f"{position[name]}/{len(data)} {name}", flush=True)

    compile_order(data, args.jobs, compile_one)
    objects = [(lib / base.module_path(n).with_suffix(".olean")).resolve(strict=True).as_posix()
               for n in data]
    check(len(set(objects)) == len(data) and all("\n" not in p for p in objects), "Invalid objects")
    (audit / "names.txt").write_bytes(",".join(data).encode())
    (audit / "objects.txt").write_bytes("\n".join(objects).encode())
    (audit / "roots.txt").write_bytes(lines(roots))
    (audit / "order.tsv").write_bytes((out / "order.tsv").read_bytes())
    imported = run("import", ["--stdin"], target.joint(roots))
    loaded = lf(audit / "loaded.txt").decode().splitlines()
    check(len(set(loaded)) == len(loaded) and set(data) <= set(loaded)
          and all(n.split(".")[0] in grid.LIBRARIES for n in set(loaded) - data.keys()),
          "Unexpected joint imports")
    check(re.findall(r"^JOINTLY IMPORTED (\d+)$", imported, re.M) == [str(len(loaded))],
          "Missing import confirmation")
    print(f"Jointly imported {len(data)} project modules", flush=True)
    if getattr(args, "project", False):
        check(all(m.split(".")[0] not in {"OAI", "OpenAI"} for m in loaded), "Excluded project import")
    if not args.replay:
        return
    name_log = run("owners", ["--stdin"], lf(target.HERE / "CheckNames.lean"))
    replay = run("replay", ["--stdin"], lf(target.GRID / "ReplayRoot.lean"))
    matches = re.findall(r"^KERNEL_REPLAY (\d+) modules, (\d+) declarations$", replay, re.M)
    counts = re.findall(r"^NAME_AGREEMENT (\d+) (\d+) (\d+)$", name_log, re.M)
    check(len(matches) == len(counts) == 1 and int(matches[0][0]) == len(data)
          and counts[0][0] == matches[0][1], "Incomplete replay")
    owners = re.findall(r"^ALTERNATE (\S+) (\S+) (\S+)$", name_log, re.M)
    theorems = lf(audit / "theorems.txt").decode().splitlines()
    modules = lf(audit / "modules.txt").decode().splitlines()
    report = dict(compiler=base.COMPILER, mathlib=base.MATHLIB, roots=roots, modules=len(data),
                  declarations=int(matches[0][1]), repeated=int(counts[0][1]), variants=len(owners),
                  variantOwners=sorted({m for _, x, y in owners for m in (x, y)}),
                  upstream=len(set(loaded) - data.keys()), publicTheoremEntries=len(theorems),
                  uniquePublicNames=len(set(theorems)), order=digest(lf(audit / "order.tsv")),
                  moduleNames=digest("\n".join(sorted(modules)).encode()),
                  theoremNames=digest("\n".join(sorted(theorems)).encode()))
    target.verify_names(data, report, name_log)
    target.verify(data, report, audit, audit)
    if roots == JOIN:
        check(report == json.loads(lf(HERE / "dirichlet.json")), "Dirichlet replay report changed")
    (audit / "result.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())


def compare_audit(roots, data, audit, *, project=False):
    """Check a saved report against these sources. This does not run Lean."""
    report = json.loads(lf(audit / "result.json"))
    expected = lines(f"{n}\t{digest(t)}" for n, t in data.items())
    check(lf(audit / "order.tsv") == expected and report["order"] == digest(expected),
          "Source hashes or import order do not match the report")
    check(lf(audit / "roots.txt") == lines(roots) and roots == report["roots"]
          and len(data) == report["modules"], "Different set of roots or module count")
    check(report["compiler"] == base.COMPILER and report["mathlib"] == base.MATHLIB,
          "Report uses different version pins")
    target.verify_names(data, report, lf(audit / "owners.log").decode())
    target.verify(data, report, audit, audit)
    if project:
        loaded = lf(audit / "loaded.txt").decode().splitlines()
        check(all(n.split(".")[0] not in {"OAI", "OpenAI"} for n in loaded), "Excluded project import")
    for name in ("import", "owners", "replay"):
        log = lf(audit / (name + ".log"))
        check(b"sorryAx" not in log and b"uses 'sorry'" not in log, "Admission in " + name)
    if roots == JOIN:
        check(report == json.loads(lf(HERE / "dirichlet.json")), "Dirichlet replay report changed")
    print("Saved report matches the selected source graph. No Lean process ran.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=grid.ROOT / "standalone/sources.zip")
    p.add_argument("--openai", type=Path, help="directory containing OAI")
    p.add_argument("--landau", type=Path, action="append", default=[], help="directory containing Development or Formalism")
    p.add_argument("--grh", type=Path, help="directory containing Statements.lean and New")
    p.add_argument("--tau", type=Path, help="directory containing TauCeti")
    p.add_argument("--dedekind", type=Path, action="append", default=[],
                   help="pinned DedekindZetaZeroFree checkout or existing source roots")
    choose = p.add_mutually_exclusive_group()
    choose.add_argument("--project", action="store_true", help="joint check of every Lean 4.37 project group")
    choose.add_argument("--core", action="store_true", help="the first 4,049 modules with 78 roots")
    choose.add_argument("--extended", action="store_true", help="the port extensions with their dependencies")
    choose.add_argument("--native", action="store_true", help="the 342 native modules with their dependencies")
    choose.add_argument("--dirichlet", action="store_true", help="test the shared Gaussian import")
    choose.add_argument("--root", action="append", help="check the closure of one or more named modules")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="verify sources without running Lean")
    mode.add_argument("--audit", type=Path, help="check a saved replay directory against these sources without Lean")
    mode.add_argument("--export", type=Path, help="write verified Lean sources in import order to a new directory")
    mode.add_argument("--out", type=Path, help="build and import in a new directory")
    p.add_argument("--package-root", type=Path, help="existing pinned Lean 4.37 package directory")
    p.add_argument("--jobs", type=int, default=1, choices=(1, 2), help="maximum concurrent compilers")
    p.add_argument("--gate", type=Path, help="trusted local worker gate exporting slot")
    p.add_argument("--replay", action="store_true", help="check name collisions and replay the compiled proof objects")
    args = p.parse_args()
    if args.jobs != 1 and (args.gate or not args.out):
        p.error("--jobs 2 needs --out and a dedicated build machine without --gate")
    if args.out and not args.package_root:
        p.error("--out needs --package-root")
    if args.replay and not args.out:
        p.error("--replay needs --out")
    roots, data = sources(args)
    if args.audit:
        compare_audit(roots, data, args.audit, project=args.project)
    if args.export:
        export(args.export.resolve(), roots, data)
    if args.out:
        build(args, roots, data)


if __name__ == "__main__":
    main()
