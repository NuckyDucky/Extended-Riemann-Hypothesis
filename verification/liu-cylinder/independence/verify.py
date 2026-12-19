"""Review the sources, theorem types and used declarations of selected cylinder proofs.

This detector is scoped to the claims listed in claims.txt. It deliberately
does not classify an arbitrary mathematical proof by searching for words.
The reviewed source digests and types must match as well as the dependency
tests. No network, package installation or historical proof inputs.
"""
import argparse
from collections import deque
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "verification/lean437"))
import check as base

AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
LIBRARIES = base.UPSTREAM | {"Lake", "ImportGraph", "ProofWidgets", "LeanSearchClient", "Plausible"}
BLOCKED = re.compile(
    r"(?:^|\.)(?:RH|GRH|ERH|OAI|OpenAI|sorryAx|ofReduceBool|ofReduceNat)(?:\.|$)|"
    r"riemannhyp|dedekindzeta|riemannzeta|matrix_obstruction|supplied_erh|"
    r"tensor|spectral|heightineq|finitegrid|recoveryprice", re.I)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def lines(p):
    data = p.read_text(encoding="utf-8").splitlines()
    require(data and all(data) and len(set(data)) == len(data), f"Invalid entries in {p.name}")
    return data


def digest(p):
    return sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def plan():
    imports, roots = lines(HERE / "imports.txt"), lines(HERE / "claims.txt")
    reviewed = json.loads((HERE / "sources.json").read_bytes())
    base.manifest()
    modules = base.plan(imports, vendor=True)
    require(set(modules) == set(reviewed), "Changed import closure. Recheck the sources and statements.")
    for m, (name, _) in modules.items():
        require(not m.startswith(("OAI.", "OpenAI.")), f"Historical import {m}")
        require(name.as_posix() == reviewed[m]["path"] and
                digest(ROOT / name) == reviewed[m]["sha256"], f"Unreviewed source change in {m}")
    statements((HERE / "statements.txt").read_text(encoding="utf-8"), roots)
    print(f"Reviewed inputs match for {len(modules)} project modules and {len(roots)} claims.")
    return imports, roots, modules


def statements(log, roots):
    # Check both the ordered type list and the associated axiom reports.
    rows = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.M)
    require([name for name, _ in rows] == roots, "Incomplete or reordered axiom checks")
    for name, axs in rows:
        require(set(re.split(r",\s*", axs)) <= AXIOMS, "Unexpected axiom at " + name)
    require(re.findall(r"^@?([\w.]+) :", log, re.M) == roots, "Incomplete type checks")
    saved = (HERE / "statements.txt").read_text(encoding="utf-8")
    require(log.split() == saved.split(), "The printed theorem statements or axioms have changed.")


def inspect(folder, roots, modules):
    require(lines(folder / "claims.txt") == roots, "Wrong roots in trace")
    require(lines(folder / "imports.txt") == lines(HERE / "imports.txt"), "Wrong imports in trace")
    loaded = set(lines(folder / "modules.txt"))
    require(set(modules) <= loaded, "Missing project import")
    for m in loaded - set(modules):
        require(m.split(".")[0] in LIBRARIES, f"Unreviewed module {m}")
    statements((folder / "Statements.lean.log").read_text(encoding="utf-8"), roots)
    rows = {}
    with (folder / "graph.jsonl").open(encoding="utf-8") as f:
        for line in f:
            m, name, kind, *deps = json.loads(line)
            require(name not in rows and m in loaded, f"Duplicate or unowned declaration {name}")
            rows[name] = (m, kind, deps)
    result = walk(rows, roots, set(modules))
    print(json.dumps(result, indent=2))
    return result


def walk(rows, roots, project):
    """Visit types and bodies. Retain a shortest witness for a failed check."""
    todo = deque(roots)
    prev = dict.fromkeys(roots)
    used, axioms = set(), set()
    own = 0
    for root in roots:
        require(root in rows and rows[root][1] == "theorem" and rows[root][0] in project,
                f"Expected a project theorem at {root}")
    while todo:
        name = todo.popleft()
        require(name in rows, f"Missing dependency record for {name}")
        m, kind, deps = rows[name]
        if BLOCKED.search(m) or BLOCKED.search(name) or (kind == "axiom" and name not in AXIOMS):
            chain = [name]
            while prev[chain[-1]] is not None:
                chain.append(prev[chain[-1]])
            raise ValueError(f"Review required in {m}: " + " -> ".join(reversed(chain)))
        if kind == "axiom":
            axioms.add(name)
        used.add(m)
        own += int(m in project)
        for d in deps:
            if d not in prev:
                prev[d] = name
                todo.append(d)
    require(len(prev) == len(rows), "Extraneous rows in trace")
    return dict(roots=len(roots), axioms=sorted(axioms), totalDeclarations=len(rows),
                usedModules=len(used), usedProjectModules=len(used & project),
                projectDeclarations=own, upstream=sorted(set(m.split(".")[0] for m in used - project)))


def rebuild(out, package_root, imports, roots, modules):
    # Use the repository's existing compiler pins and independent replay.
    require(not out.exists(), "Choose a fresh output directory.")
    paths = base.packages(package_root.resolve(), False)
    scope = "reviewed-cylinder"
    base.SCOPES[scope] = imports
    args = SimpleNamespace(scope=scope, paranoid=False, out=out)
    require(base.check(args, modules, paths) == 0, "Independent source replay failed")
    folder = out / "trace"
    folder.mkdir()
    for name in ("imports.txt", "claims.txt"):
        (folder / name).write_bytes((HERE / name).read_bytes().replace(b"\r\n", b"\n"))
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out / "lib", *paths])),
                       LEAN_NUM_THREADS="1")
    checks = ("".join(f"import {m}\n" for m in imports) + "\nset_option pp.proofs false\n"
              + "".join(f"#check @{n}\n#print axioms {n}\n" for n in roots))
    for label, data in (("Trace.lean", (HERE / "Trace.lean").read_bytes()),
                        ("Statements.lean", checks.encode())):
        p = subprocess.run(["lean", "-j1", "--tstack=65536", "--stdin"], input=data, cwd=folder,
                           env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (folder / (label + ".log")).write_bytes(p.stdout)
        require(p.returncode == 0, f"Check failed. See {label}.log")
    return folder


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true", help="Verify the reviewed sources only")
    mode.add_argument("--inspect", type=Path, help="Inspect an existing local trace")
    mode.add_argument("--out", type=Path, help="Recompile, replay and trace into a new directory")
    p.add_argument("--package-root", type=Path)
    args = p.parse_args()
    imports, roots, modules = plan()
    if args.plan:
        return
    if args.out and args.package_root is None:
        p.error("--out needs --package-root")
    folder = args.inspect or rebuild(args.out.resolve(), args.package_root, imports, roots, modules)
    actual = inspect(folder, roots, modules)
    expected = json.loads((HERE / "review.json").read_bytes())
    require(actual == expected, "Transitive dependency counts changed. Review the new graph.")


if __name__ == "__main__":
    main()
