"""Inspect complete 4.37 dependency traces for the two historical Liu statements."""
from collections import Counter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("liu_historical_checks", HERE.parent / "check.py")
legacy = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(legacy)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matrix_source(audit):
    """Change only the three strings used by the original matrix check."""
    for old, new in (
        (b"import LiuCylinder", b"import LiuWindows"),
        (b"LiuCylinder.ndjson", b"LiuWindows.ndjson"),
        (b"FieldTarget.LiuCylinder.conclusion", b"FieldTarget.LiuWindows.criterion"),
    ):
        require(audit.count(old) == 1, f"Unexpected graph driver at {old!r}")
        audit = audit.replace(old, new)
    return audit


def trace_matrix(lib, dest, packages, source, gate):
    dest.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [lib, *packages])))
    with gate("liu-matrix"):
        proc = subprocess.run(["lean", "-j1", "-M8500", "--tstack=65536", "--stdin"],
                              input=matrix_source(source), env=env, cwd=dest,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = dest / "LiuWindowsAudit.log"
    log.write_bytes(proc.stdout)
    require(proc.returncode == 0 and b"CHECKED_GRAPH FieldTarget.LiuWindows.criterion " in proc.stdout
            and b"sorryAx" not in proc.stdout and b"uses 'sorry'" not in proc.stdout,
            f"Matrix trace failed, see {log}")
    return dest / "LiuWindows.ndjson"


def index_hash(values):
    return hashlib.sha256("\n".join(sorted(values)).encode()).hexdigest()


def inspect_graph(path, key, historical):
    """Check traversal order, completeness, axiom leaves and historical markers."""
    require(__debug__, "Run without Python optimization to keep historical checks enabled")
    names, leaves, owners = set(), set(), Counter()
    frontier = 1
    with path.open(encoding="utf-8") as graph:
        header = json.loads(next(graph))
        imports = json.loads(next(graph))
        modules = set(imports)
        require(len(imports) == len(modules), "Repeated import")
        require(not any(m.startswith(legacy.BANNED) for m in modules), "Unexpected comparison import")
        for row, line in enumerate(graph):
            name, module, kind, deps, body = json.loads(line)
            require(row < frontier and module in modules and name not in names, f"Invalid row {row}")
            if row == 0:
                require(name == historical[key]["root"] and kind == "theorem", "Wrong entry point")
            names.add(name)
            owners[module] += 1
            require(kind in ("", "axiom", "theorem"), f"Unexpected declaration kind for {name}")
            if kind == "axiom":
                leaves.add(name)
            require(len(set(deps)) == len(deps) and set(body).issubset(deps)
                    and (not body or kind == "theorem"), f"Invalid proof edges for {name}")
            for child in deps:
                require(type(child) is int and 0 <= child <= frontier, f"Invalid dependency of {name}")
                if child == frontier:
                    frontier += 1
    require(frontier == len(names), "Incomplete graph")
    require(set(header) == leaves == legacy.ALLOWED, f"Unexpected axioms {sorted(leaves)}")
    info = legacy.describe(path, clean=True, matrix=key == "integer_matrices")
    require(info["used"] == historical[key]["used"], "Historical OpenAI support modules changed")
    require(info["markers"] == historical[key]["markers"], "Historical proof markers changed")
    # Avoid relying on the order of independent kernel hash-set traversals.
    return {
        "root": info["root"], "axioms": sorted(leaves), "declarations": len(names),
        "edges": info["dependency_edges"], "imports": len(imports), "owners": len(owners),
        "openaiImported": info["openai_modules_imported"], "openaiUsed": info["openai_modules_used"],
        "bannedImports": [], "markers": info["markers"],
        "importNames": index_hash(modules), "ownerNames": index_hash(owners),
        "declarationNames": index_hash(names),
    }


def inspect(cylinder, matrix):
    old = json.loads((HERE.parent / "closure.json").read_bytes())
    return {key: inspect_graph(path, key, old)
            for key, path in [("conditional", cylinder), ("integer_matrices", matrix)]}


def compare(cylinder, matrix):
    got = inspect(cylinder, matrix)
    require(got == json.loads((HERE / "graphs.json").read_bytes()), "Dependency report changed")
    for row in got.values():
        print(f'{row["root"]} matched {row["declarations"]} declarations and {row["owners"]} owners')
    return got


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cylinder", type=Path, help="LiuCylinder.ndjson")
    parser.add_argument("matrix", type=Path, help="LiuWindows.ndjson")
    args = parser.parse_args()
    compare(args.cylinder, args.matrix)
