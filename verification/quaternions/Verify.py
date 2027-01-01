"""Rebuild the quaternion paper in a fresh directory and check its axiom reports."""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
import io
import json
import os
from pathlib import Path
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "verification/liu-cylinder/research/prime-orb"))
import Replay as r

check, grid = r.check, r.grid
GROUPS = {"shared", "comparison"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def blocked(name):
    return name.startswith("OAI.") and ("Tensor" in name or "Price" in name)


def check_roots(groups):
    # Lean chooses a search directory by the first component of the module.
    owners = {}
    for name, group in groups.items():
        head = name.partition(".")[0]
        prior = owners.setdefault(head, group)
        check(prior == group, f"Split Lean module root {head}: {prior} and {group}")


def sources(args):
    edits = {k: grid.patches(v) for k, v in grid.METHODS.items()}
    origins = {"@openai": args.openai, "@landau": args.landau}
    archive = (ROOT / "standalone/sources.zip").read_bytes()
    check(r.digest(archive) == grid.ARCHIVE, "Historical source archive changed")
    groups, data, graph = {}, {}, {}
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        check(len(z.namelist()) == len(z.NameToInfo), "Duplicate archive member")
        for line in r.read(HERE / "Sources.tsv").splitlines():
            name, group, origin, method, before, after = line.split("\t")
            check(group in GROUPS and name not in data and not blocked(name), f"Invalid module {name}")
            check(name.split(".")[0] not in grid.LIBRARIES, name)
            rel = r.base.module_path(name).as_posix()
            if group != "shared":
                p = grid.source_path(ROOT, origin)
                check(p.name == Path(rel).name and method == "-", f"Unexpected local source {name}")
                source = p.read_bytes()
            elif origin == "@archive":
                source = z.read("src/" + rel)
            elif origin in origins:
                source = grid.lf(grid.source_path(origins[origin], rel))
            else:
                source = grid.lf(grid.source_path(ROOT, origin))
            check(r.digest(source) == before, f"Original hash mismatch {name}")
            if method != "-":
                source = r.target.overlay._apply(source.decode(), edits[method].pop(rel))
            check(r.digest(source) == after, f"Port hash mismatch {name}")
            groups[name] = group
            data[name] = source
            graph[name] = sorted(r.imports(source))
            check(not any(blocked(x) for x in graph[name]), f"Forbidden import from {name}")
    check_roots(groups)
    order = list(TopologicalSorter(graph).static_order())
    check(data.keys() == set(order), f"Unknown sources {set(order) - data.keys()}")
    needed = {"PaperComplete"}
    for name in reversed(order):
        if name in needed:
            needed.update(graph[name])
    check(set(data) == needed, f"Unneeded sources {set(data) - needed}")
    for name in order:
        if groups[name] == "shared":
            check(all(groups[x] == "shared" for x in graph[name]), f"Back edge at {name}")
    names = json.loads(r.read(HERE / "Reports.json"))
    check(len(names) == len(set(names)) == 231, "Report list changed")
    check(len(re.findall(rb"^#print axioms ", data["PaperComplete"], re.M)) == len(names),
          "Unexpected query count")
    print("SOURCE PLAN", len(order), dict(Counter(groups.values())), flush=True)
    print(sum(n.startswith("OAI.") for n in order), "OAI modules. No OAI tensor or price modules.")
    print("SOURCE LEDGER", r.digest((HERE / "Sources.tsv").read_bytes()))
    # Ledger groups record how the bytes are reconstructed. Compile all dependencies
    # in the same fresh tree and with the Lean 4.37 port flags (-DmaxHeartbeats=3600000
    # and -DmaxRecDepth=4096). The manuscript remains a downstream standalone check.
    layout = {n: "comparison" if n == "PaperComplete" else "shared" for n in order}
    check_roots(layout)
    check(not any("PaperComplete" in ds for ds in graph.values()), "Unexpected manuscript caller")
    check(order[-1] == "PaperComplete", "Wrong replay root")
    print("BUILD PLAN", dict(Counter(layout.values())), flush=True)
    return [(n, data[n], layout[n]) for n in order], names


def reports(logs, queries):
    text = r.read(logs / "PaperComplete.log")
    query_rx = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    actual = []
    for name, axioms in query_rx.findall(text):
        if axioms:
            check({a.strip() for a in axioms.split(",")} <= ALLOWED, f"Unexpected axiom in {name}")
        actual.append(name)
    check(sorted(actual) == sorted(queries), "Unexpected Lean report names")
    for message in ("PASS window (630651,1261302] sums=-137,169 diagonal=45868",
                    "PASS through 1048576 (turn,swap,ramified,split)=#[27412, 41206, 4, 13645]",
                    "PASS Frobenius and polynomial gcd root counts agree for every sieved prime"):
        check(message in text, f"Missing census result {message}")
        print(message, flush=True)
    return sorted(actual)


def replay(args, order, queries):
    args.compile_only = True
    args.mounted = False
    args.pure = None
    run, libs, packages = r.build(args, order)
    run_dir = args.out / "work" / r.B.name
    logdir = args.out / "logs"
    targets = reports(logdir, queries)
    report = run_dir / "supported"
    report.mkdir()
    (report / "targets.txt").write_bytes(("\n".join(targets) + "\n").encode())
    src = "ReplayPaper.lean"
    (run_dir / src).write_bytes((HERE / src).read_bytes() + b"\n#eval replayPaper\n")
    text = run("ReplayPaper", run_dir, [src], libs)
    print(text, flush=True)
    check("KERNEL_REPLAY " in text and f"CLOSURE {len(targets)} roots," in text, "Incomplete replay")
    rows = [line.split("\t") for line in r.read(report / "modules.tsv").splitlines()]
    actual = {row[0] for row in rows}
    check(len(actual) == len(rows) and actual == {n for n, _, _ in order}, "Loaded module list changed")
    check(not any(blocked(n) for n in actual), "Excluded module in loaded proof")
    print("VERIFIED", len(actual), "project modules and", len(targets), "declaration reports")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--openai", type=Path, required=True)
    parser.add_argument("--landau", type=Path, required=True)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--package-root", type=Path)
    parser.add_argument("--workers", type=int, choices=[1, 2, 3, 4], default=1)
    parser.add_argument("--gate", type=Path)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    order, queries = sources(args)
    if args.plan:
        return
    check(args.out and args.package_root, "Pass --out and --package-root, or --plan")
    args.out = args.out.resolve()
    args.package_root = args.package_root.resolve(strict=True)
    check(not args.out.exists() and not args.out.is_relative_to(args.package_root),
          "Use a fresh build directory outside the package store")
    if args.gate:
        check(args.workers == 1, "Use one local worker with a gate")
    replay(args, order, queries)


if __name__ == "__main__":
    main()
