"""Reconstruct the exact TurnCheck and TurnSlack closure and replay it in Lean 4.37.0.

The repository supplies the port reader, compiler wrapper and baseline pins.
Run with -I -B, and pass a fresh output directory for a source build.
"""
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
GROUPS = {"shared", "original", "new", "extra", "proof"}
TYPES = {"extra": "comparison", "proof": "comparison"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def blocked(name):
    return name.startswith("OAI.") and ("Tensor" in name or "Price" in name)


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
                check(p.name == rel and method == "-", f"Unexpected local source {name}")
                if group == "proof":
                    check(p.parent == HERE / "proofs", f"Wrong proof location {name}")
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
    order = list(TopologicalSorter(graph).static_order())
    check(data.keys() == set(order), f"Unknown sources {set(order) - data.keys()}")
    needed = {"TurnCheck", "TurnSlack"}
    for name in reversed(order):
        if name in needed:
            needed.update(graph[name])
    check(data.keys() == needed, f"Unneeded sources {data.keys() - needed}")
    proofs = {n for n in order if groups[n] == "proof"}
    check(proofs == {p.stem for p in (HERE/"proofs").glob("*.lean")}, "Wrong proof inventory")
    for n in order:
        if groups[n] in ("shared", "original"):
            check(all(groups[d] in {"shared", groups[n]} for d in graph[n]), f"Back edge {n}")
    queries = json.loads(r.read(HERE / "Queries.json"))
    check(queries.keys() == proofs, "Unexpected query list")
    for n, q in queries.items():
        check(q == re.findall(r"^#print\s+axioms\s+([^\s]+)", data[n].decode("utf-8-sig"), re.M),
              f"Changed checks in {n}")
    print("SOURCE PLAN", len(order), dict(Counter(groups.values())), flush=True)
    print(sum(n.startswith("OAI.") for n in order), "OpenAI modules, zero tensor or price modules")
    print("SOURCE LEDGER", r.digest((HERE / "Sources.tsv").read_bytes()))
    return [(n, data[n], TYPES.get(groups[n], groups[n])) for n in order], queries


def reports(logs, queries):
    query_rx = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    names = []
    for module, requests in sorted(queries.items()):
        text = r.read(logs / (module + ".log"))
        if module == "TurnCheck":
            check("No OAI tensor or price modules." in text, "TurnCheck did not run")
        matches = list(query_rx.finditer(text))
        check(len(matches) == len(requests), f"Missing or extra axiom reports for {module}")
        actual = []
        for match in matches:
            name, axioms = match.groups()
            actual.append(name)
            if axioms:
                check({a.strip() for a in axioms.split(",")} <= ALLOWED, f"Unexpected axiom in {name}")
        for req in sorted(requests, key=len, reverse=True):
            choices = [k for k in actual if k == req or k.endswith("." + req)]
            check(len(choices) == 1, f"Query {req} in {module} has matches {choices}")
            names.append(choices[0])
            actual.remove(choices[0])
        print(module, len(requests), "axiom reports", flush=True)
    check(names and len(names) == len(set(names)), "Repeated or empty target list")
    return sorted(names)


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
    src = "ReplayTurn.lean"
    (run_dir / src).write_bytes((HERE / src).read_bytes() + b"\n#eval replayTurn\n")
    text = run("ReplayTurn", run_dir, [src], libs)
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
