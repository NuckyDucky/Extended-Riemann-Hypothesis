"""Reconstruct one historical Lean 4.37 source graph. Work offline by default."""
import argparse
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


def inventory():
    """Use the grid, then the target and compact lists. Reject ANY source conflict."""
    base.manifest()
    rows = {}
    compact = vendor.load_sources("grh-compact", None)[1]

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
    add("compact", ("\t".join([n, "@compact", "-", digest(t), digest(t)])
                    for n, t in compact.items()))
    add("native", lf(HERE / "sources.tsv").decode().splitlines(), fresh=True)
    return rows, compact


def signature(rows):
    native = lf(HERE / "native.txt").decode().splitlines()
    check(native and native == sorted(set(native)) and set(native) <= rows.keys(),
          "Invalid list of native modules")
    encoded = lines("\t".join([n, *rows[n]]) for n in sorted(rows))
    return dict(compiler=base.COMPILER, mathlib=base.MATHLIB, modules=len(rows),
                openai=sum(n.startswith("OAI.") for n in rows), inventory=digest(encoded),
                native=len(native), nativeNames=digest(lines(native)),
                patch=digest(lf(HERE / "lean437.patch")))


def parse_imports(data):
    return sorted({d for line in base.IMPORT.findall(data.decode("utf-8-sig"))
                   for d in line.split("--", 1)[0].split()
                   if d != "all" and d.split(".")[0] not in grid.LIBRARIES})


def sources(args):
    rows, compact = inventory()
    pins = signature(rows)
    check(pins == json.loads(lf(HERE / "snapshot.json")), "Changed versions or inventory")
    selected = args.root or (JOIN if args.dirichlet else None)
    if args.native:
        selected = lf(HERE / "native.txt").decode().splitlines()
    origins = {"@openai": [args.openai], "@landau": args.landau, "@grh": [args.grh],
               "@tau": [args.tau]}
    edits = {k: grid.patches(p) for k, p in {
        **grid.METHODS, "targets": target.HERE / "lean437.patch", "native": HERE / "lean437.patch"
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
            paths = (d for d in origins[origin] if d and (d / rel).is_file())
            path = next(paths, None)
            check(path, f"Need --{origin[1:]} with {rel}")
            text = lf(grid.source_path(path, rel))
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
        check(data.keys() == rows.keys() and not edits["native"], "Incomplete combined inventory")
    roots = sorted(data.keys() - {p for parents in graph.values() for p in parents})
    check(roots, "No roots")
    if args.dirichlet:
        check(roots == JOIN and len(data) == 214, "Dirichlet closure changed")
    if args.native:
        check(len(roots) == 57 and len(data) == 2819, "Native closure changed")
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

    objects = []
    for i, (name, text) in enumerate(data.items(), 1):
        src = base.module_path(name)
        obj = src.with_suffix(".olean")
        check((lib / src).read_bytes() == text, f"Source changed for {name}")
        run(name, ["-o", obj.as_posix(), src.as_posix()])
        objects.append((lib / obj).resolve(strict=True).as_posix())
        print(f"{i}/{len(data)} {name}", flush=True)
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
    (audit / "result.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=grid.ROOT / "standalone/sources.zip")
    p.add_argument("--openai", type=Path, help="directory containing OAI")
    p.add_argument("--landau", type=Path, action="append", default=[], help="directory containing Development or Formalism")
    p.add_argument("--grh", type=Path, help="directory containing Statements.lean and New")
    p.add_argument("--tau", type=Path, help="directory containing TauCeti")
    choose = p.add_mutually_exclusive_group()
    choose.add_argument("--native", action="store_true", help="the 342 native modules with their dependencies")
    choose.add_argument("--dirichlet", action="store_true", help="test the shared Gaussian import")
    choose.add_argument("--root", action="append", help="check the closure of one or more named modules")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="verify sources without running Lean")
    mode.add_argument("--export", type=Path, help="write verified Lean sources in import order to a new directory")
    mode.add_argument("--out", type=Path, help="build and import in a new directory")
    p.add_argument("--package-root", type=Path, help="existing pinned Lean 4.37 package directory")
    p.add_argument("--gate", type=Path, help="trusted local worker gate exporting slot")
    p.add_argument("--replay", action="store_true", help="check name collisions and replay the compiled proof objects")
    args = p.parse_args()
    if args.out and not args.package_root:
        p.error("--out needs --package-root")
    if args.replay and not args.out:
        p.error("--replay needs --out")
    roots, data = sources(args)
    if args.export:
        export(args.export.resolve(), roots, data)
    if args.out:
        build(args, roots, data)


if __name__ == "__main__":
    main()
