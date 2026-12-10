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
anchor = jobs["GaussianSuppliedERH"]
finite = jobs["GaussianSignedFiniteTail"]

def unique(xs):
    return list(dict.fromkeys(xs))

target = "GaussianBackwardWindows"
shutil.copyfile(pathlib.Path(__file__).with_name(target + ".lean"), here / (target + ".lean"))
runner.PLAN["jobs"].append({
    "target": target,
    "inputs": unique(anchor["inputs"] + finite["inputs"]),
    "prereqs": unique(anchor["prereqs"] + finite["prereqs"] + [anchor["target"], finite["target"]]),
    "historicalRoots": unique(anchor.get("historicalRoots", []) + finite.get("historicalRoots", [])),
})
sys.argv.insert(1, target)
runner.main()
