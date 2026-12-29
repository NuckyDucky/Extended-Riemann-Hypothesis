"""Replay exactly the listed source closure with the repository's Lean 4.37 checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = runpy.run_path(str(ROOT / "verification/lean437/check.py"))
SCOPE = "orb-cylinder"
DATA = json.loads((HERE / "Proofs.json").read_bytes())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
QUERY = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def plan():
    order = {}
    active = []
    proofs = DATA["sources"]

    def visit(name):
        head = name.split(".")[0]
        if head in BASE["UPSTREAM"] or name in order:
            return
        require(head not in ("OAI", "OpenAI") and name in proofs and name not in active,
                f"unlisted or cyclic import {active + [name]}")
        spec = proofs[name]
        path = Path(spec["path"])
        file = (ROOT / path).resolve(strict=True)
        require(file.is_relative_to(ROOT) and not path.is_absolute() and file.suffix == ".lean",
                f"invalid path for {name}")
        BASE["module_path"](name)
        require(digest(file) == spec["sha256"], f"wrong source for {name}")
        active.append(name)
        deps = BASE["imports"](file)
        for child in deps:
            visit(child)
        active.pop()
        order[name] = path, [d for d in deps if d in order]

    roots = list(dict.fromkeys(n for group in DATA["batches"].values() for n in group))
    require(bool(roots), "empty proof list")
    for root in roots:
        visit(root)
        require(proofs[root]["queries"] > 0, f"no axiom query in {root}")
    require(set(order) == set(proofs), "unused inputs")
    BASE["SCOPES"][SCOPE] = roots
    print(f"{len(roots)} selected roots, {len(order)} modules", flush=True)
    return order


def verify_logs(out, modules):
    reports = {}
    errors = {}
    for name, (path, deps) in modules.items():
        log = out / "logs" / (name + ".log")
        obj = out / "lib" / BASE["module_path"](name).with_suffix(".olean")
        if not log.is_file() or not obj.is_file():
            errors[name] = "no log or object"
            continue
        raw = log.read_text(encoding="utf-8", errors="replace")
        rows = QUERY.findall(raw)
        extra = {a.strip() for _, body in rows for a in body.split(",") if a.strip()} - AXIOMS
        if extra:
            errors[name] = f"unexpected axioms {sorted(extra)}"
        if path.is_relative_to("verification/orb-cylinder/proofs"):
            if len(rows) != DATA["sources"][name]["queries"]:
                errors[name] = f"axiom reports {len(rows)}"
            reports[name] = dict(log=digest(log), source=digest(ROOT / path), object=digest(obj),
                                 names=[n for n, _ in rows], extra_axioms=sorted(extra))
    evidence = dict(commit=os.environ["GITHUB_SHA"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                    run=os.environ["GITHUB_RUN_ID"], manifest=digest(ROOT / "lake-manifest.json"),
                    plan=digest(HERE / "Proofs.json"), compiler=BASE["COMPILER"],
                    mathlib=BASE["MATHLIB"], reports=reports, errors=errors)
    (out / "Proofs.json").write_bytes((HERE / "Proofs.json").read_bytes())
    (out / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print("Authored files", len(reports), "axiom reports", sum(len(r["names"]) for r in reports.values()))
    require(not errors, str(errors))


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--check", action="store_true")
    opt = args.parse_args()
    closure = plan()
    if opt.check:
        require(os.environ.get("GITHUB_ACTIONS") == "true", "hosted runner only")
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        require(head == os.environ["GITHUB_SHA"], "wrong commit")
        work = Path(os.environ["RUNNER_TEMP"])
        packages = BASE["packages"](work / "erh-packages", True)
        inputs = SimpleNamespace(scope=SCOPE, out=work / "proof-run", paranoid=False)
        ret = BASE["check"](inputs, closure, packages)
        verify_logs(inputs.out, closure)
        raise SystemExit(ret)
