#!/usr/bin/env python3
"""Use the existing pinned supplier/replay runner, without changing its plan."""
import importlib.util
import pathlib
import shutil
import sys

root = pathlib.Path(__file__).resolve().parents[2]
here = root / "verification/heat-landau-application"
sys.path.insert(0, str(here))
spec = importlib.util.spec_from_file_location("gaussian_runner", here / "run_gaussian_frobenius.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
jobs = {j["target"]: j for j in runner.PLAN["jobs"]}

def unique(xs):
    return list(dict.fromkeys(xs))

def install_source(target):
    shutil.copyfile(pathlib.Path(__file__).with_name(target + ".lean"), here / (target + ".lean"))

def closure(target, suppliers, roots=(), extra_prereqs=()):
    inputs, prereqs, historical = [], [], []
    for j in suppliers:
        inputs += j["inputs"]
        prereqs += j["prereqs"] + [j["target"]]
        historical += j.get("historicalRoots", [])
    return {"target": target, "inputs": unique(inputs),
            "prereqs": unique(prereqs + list(extra_prereqs)),
            "historicalRoots": unique(historical + list(roots))}

backward = closure("GaussianBackwardWindows", [jobs["GaussianSuppliedERH"], jobs["GaussianSignedFiniteTail"]])
runner.PLAN["jobs"].append(backward)
target = "GaussianBackwardWindows"
if len(sys.argv) > 1 and sys.argv[1] in {"GaussianBackwardWindows", "GaussianHistoricalCells", "GaussianFactorialCells"}:
    target = sys.argv.pop(1)
install_source("GaussianBackwardWindows")
if target in {"GaussianHistoricalCells", "GaussianFactorialCells"}:
    install_source("GaussianHistoricalCells")
    historical = closure("GaussianHistoricalCells", [backward, jobs["GaussianAllFieldGrowth"]],
        roots=["DedekindCenteredPrimeArea"])
    runner.PLAN["jobs"].append(historical)
    if target == "GaussianFactorialCells":
        install_source(target)
        runner.PLAN["jobs"].append(closure(target, [historical],
            roots=["DedekindPrimeAreaFinite", "DedekindIntegralGenerator"]))
sys.argv.insert(1, target)
runner.main()
