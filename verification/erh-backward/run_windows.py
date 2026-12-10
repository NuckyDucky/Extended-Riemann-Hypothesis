#!/usr/bin/env python3
"""Use the existing pinned supplier/replay runner, without changing its plan."""
import hashlib
import importlib.util
import json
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

def add_pins(filename):
    pins = json.loads(pathlib.Path(__file__).with_name(filename).read_text())
    runner.PLAN.setdefault("historicalSources", {}).update(pins)

def historical_excerpt(path, sha256, start, stop):
    source = (root / path).read_text(encoding="utf-8")
    if hashlib.sha256(source.encode("utf-8")).hexdigest() != sha256:
        raise RuntimeError(f"historical source changed: {path}")
    return source[source.index(start):source.index(stop)]

def install_prime_error():
    port = pathlib.Path(__file__).with_name("HistoricalRelativePrimeError.lean")
    body = historical_excerpt("validation/dottie-score/dedekind-mixed-theta/DedekindRelativePrimePrefix.lean",
        "58115e462e5e296436c23c95beb00e024cf0dcb704316409ea6f04fa423f8280",
        "private theorem relativePrefix_error_term", "theorem relativeDedekindPrimePrefix_iff")
    if port.read_text(encoding="utf-8").count(body.rstrip()) != 1:
        raise RuntimeError("historical relative prefix proof bodies changed")
    install_source("HistoricalRelativePrimeError")

def install_grid_scope():
    # Keep the original module and declarations. Only the generic grid is needed
    # for the Gaussian job. Its archived sextic and descent consumers stay separate.
    body = historical_excerpt("verification/stable-field-results/source/CylinderDyadicWindows.lean",
        "e39040d2683b359f6ed0fed5477c65809e4c1c0b8212fd1e6e0580b288349634",
        "/-- The prime cutoffs are", "private theorem sextic_area_subwindow")
    header = "import Mathlib\n\nnamespace FieldTarget.CylinderWindows\nnoncomputable section\n\n"
    footer = ("end\nend FieldTarget.CylinderWindows\n\n"
              "#print axioms FieldTarget.CylinderWindows.windowBudget_of_dyadicBudget\n"
              "#print axioms FieldTarget.CylinderWindows.dyadicBudget_of_windowBudget\n")
    (here / "CylinderDyadicWindows.lean").write_text(header + body + footer, encoding="utf-8")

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
chain = ["GaussianBackwardWindows", "GaussianHistoricalCells", "GaussianFactorialCells",
         "GaussianQuotientCells", "GaussianRelativeCutoffCells", "GaussianNormWitnessCells"]
if len(sys.argv) > 1 and sys.argv[1] in [*chain, "GaussianDyadicArea"]:
    target = sys.argv.pop(1)
install_source("GaussianBackwardWindows")
if target == "GaussianDyadicArea":
    install_grid_scope()
    install_source(target)
    runner.PLAN["jobs"].append(closure(target, [backward], extra_prereqs=["CylinderDyadicWindows"]))
if target in chain[1:]:
    install_source("GaussianHistoricalCells")
    historical = closure("GaussianHistoricalCells", [backward, jobs["GaussianAllFieldGrowth"]],
        roots=["DedekindCenteredPrimeArea"])
    runner.PLAN["jobs"].append(historical)
if target in chain[2:]:
    install_source("GaussianFactorialCells")
    factorial = closure("GaussianFactorialCells", [historical],
        roots=["DedekindPrimeAreaFinite", "DedekindIntegralGenerator"])
    runner.PLAN["jobs"].append(factorial)
if target in chain[3:]:
    add_pins("quotient-source-pins.json")
    install_source("GaussianQuotientCells")
    quotient = closure("GaussianQuotientCells", [factorial],
        roots=["DedekindDyadicSquarefree", "PolynomialQuotientCount", "DedekindFactorialLatticeIndex"])
    runner.PLAN["jobs"].append(quotient)
if target in chain[4:]:
    add_pins("relative-cutoff-source-pins.json")
    install_prime_error()
    install_source("GaussianRelativeCutoffCells")
    relative = closure("GaussianRelativeCutoffCells", [quotient, jobs["GaussianRelativeRiesz"]],
        roots=["LiuCutoffTelescope", "DedekindRelativeRampArea", "FactorialTwoCutoffIndex"],
        extra_prereqs=["HistoricalRelativePrimeError"])
    runner.PLAN["jobs"].append(relative)
if target == "GaussianNormWitnessCells":
    add_pins("norm-witness-source-pins.json")
    install_source(target)
    runner.PLAN["jobs"].append(closure(target, [relative], roots=["PrimeHornNormWitness"]))
sys.argv.insert(1, target)
runner.main()
