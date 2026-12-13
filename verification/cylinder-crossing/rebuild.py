"""Rebuild the finite cylinder results from source in a fresh directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CHANNELS = HERE.parent / "cylinder-channels"
PHASE = CHANNELS / "comparison/axis/collision/radix/phase"
PATCH = "OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing"
NS = "OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing"
MODULES = ("CylinderRelation CylinderCut CylinderRectangle CylinderScale "
           "CylinderSeparation CylinderCases CylinderProfile CylinderRank "
           "CylinderProjection CylinderSandwich CylinderProducts CylinderContrast "
           "CylinderCore CylinderBlind CylinderPadding CylinderBoolean "
           "CylinderCounts CylinderCollision CylinderSplit CylinderAlternating "
           "CylinderCentering CylinderBalanced").split()

sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "standalone"))
from verify import checker, require


def support():
    """Expose the same finite definitions without importing the field arguments."""
    yield PATCH, (ROOT / "vendor/openai-math/lean" / (PATCH.replace(".", "/") + ".lean"))
    yield "CylinderTwelve", CHANNELS / "source/CylinderTwelve.lean"
    yield "CylinderWire", PHASE / "rooted/CylinderWire.lean"
    a = (PHASE.parent / "square/AxisTables.lean").read_text(encoding="utf-8")
    finite = (a[a.index("def Binary (t"):a.index("theorem tables ")]
              + a[a.index("private lemma sum_bound"):a.index("/-- Absorb a common residue")])
    # Raw.edge uses this product for the index of a pair of edges.
    finite = finite.replace("(cross w).X", "((Label w × Label w) × (Label w × Label w))")
    yield "AxisTables", (f"import {PATCH}\nimport Mathlib.Tactic.Positivity\n"
                         "import Mathlib.Tactic.NormNum\n"
                         f"noncomputable section\nopen {NS}\nopen scoped Classical\n"
                         "namespace FieldTarget.AxisTables\nvariable {w : ℕ}\n"
                         + finite + "end FieldTarget.AxisTables\nend\n")
    yield "CylinderShop", PHASE / "rooted/CylinderShop.lean"
    yield "AxisFejer", PHASE / "AxisFejer.lean"
    yield "AxisResidue", PHASE / "AxisResidue.lean"
    p = (PHASE / "rooted/RootedPrice.lean").read_text(encoding="utf-8")
    yield "RootedPrice", ("import CylinderShop\nimport AxisResidue\nnoncomputable section\n"
                          f"open Filter {NS}\nopen scoped Classical\n"
                          "namespace FieldTarget.RootedPrice\nopen AxisTables\n"
                          + p[p.index("def Fit "):p.index("/-- Convert a matrix offer")]
                          + "end FieldTarget.RootedPrice\nend\n")


def libraries(packages):
    pins = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    for pkg in reversed(pins):
        if pkg["name"] in ("GRH", "Cli"):
            continue
        base = packages / pkg["name"]
        commit = subprocess.check_output(
            ["git", "-C", base, "rev-parse", "HEAD"], text=True).strip()
        require(commit == pkg["rev"], f"Wrong revision for {base}")
        lib = base / ".lake/build/lib/lean"
        require(lib.is_dir(), f"Missing compiled library {lib}")
        yield str(lib)


def compile_all(d, exe, env, libs):
    env = dict(env, LEAN_PATH=os.pathsep.join([str(d), *libs]), LEAN_NUM_THREADS="3")
    lean = exe.with_name("lean" + exe.suffix)
    sources = list(support()) + [(m, HERE / (m + ".lean")) for m in MODULES]
    for name, src in sources:
        path = Path(name.replace(".", "/") + ".lean")
        (d / path).parent.mkdir(parents=True, exist_ok=True)
        if isinstance(src, Path):
            shutil.copyfile(src, d / path)
        else:
            (d / path).write_text(src, encoding="utf-8", newline="\n")
        print("COMPILE", name, flush=True)
        subprocess.run([lean, "-j3", "--tstack=65536", "-DmaxHeartbeats=3000000",
                        "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path],
                       cwd=d, env=env, check=True)
    print("FINITE_BUILD_PASS", flush=True)
    return env


def roots():
    result = []
    for m in MODULES:
        lines = (HERE / (m + ".lean")).read_text(encoding="utf-8").splitlines()
        result.extend(line.split()[-1] for line in lines if line.startswith("#print axioms "))
    require(len(set(result)) == len(result) == 98, "Unexpected finite root list")
    return result


def export(d, exe, env, path):
    exporter = exe.with_name("leanexport" + exe.suffix)
    with path.open("xb") as out:
        subprocess.run([exporter, "CylinderBalanced", "CylinderBlind", "--", *roots()],
                       cwd=d, env=env, stdout=out, check=True)


def replay(path, exe, env):
    with tempfile.TemporaryDirectory(prefix="cross-check-") as t:
        result = subprocess.run([exe, "--from-export", path], cwd=t,
                                env=env, stdout=subprocess.PIPE, text=True, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        require("Lean default kernel accepts the solution" in result.stdout.splitlines(),
                "Missing kernel acceptance")


def audit(path):
    names = {0: ""}
    seen = set()
    axioms = []
    upstream = set()
    with path.open("rb") as f:
        for line in f:
            if line.startswith(b'{"in":'):
                rec = json.loads(line)
                value = rec.get("str", rec.get("num"))
                prefix = names[value["pre"]]
                suffix = str(value.get("str", value.get("num")))
                names[rec["in"]] = (prefix + "." if prefix else "") + suffix
            elif line.startswith(b'{"thm":'):
                th = json.loads(line)["thm"]
                require("value" in th, "Missing proof")
                name = names[th["name"]]
                seen.add(name)
                if name.startswith("OAI."):
                    upstream.add(name)
            elif line.startswith(b'{"axiom":'):
                ax = json.loads(line)["axiom"]
                require(not ax["isUnsafe"], "Unsafe axiom")
                axioms.append(names[ax["name"]])
    missing = set(roots()) - seen
    require(not missing, f"Missing theorem roots {missing}")
    require(sorted(axioms) == ["Classical.choice", "Quot.sound", "propext"],
            f"Unexpected axioms {axioms}")
    require(upstream == {NS + ".Term.width"}, f"Unexpected OAI theorems {upstream}")
    print("FINITE_ROOTS", len(roots()))
    print("AXIOMS", *sorted(axioms))
    print("OAI_THEOREMS", *sorted(upstream), flush=True)


FINITE_SHA = "d3a026120f6af92a016ca3d3fcac1a718ed508c3982864764150dda801e4e19a"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("packages", type=Path, help="Lake .lake/packages directory")
    args = ap.parse_args()
    exe, env = checker()
    libs = list(libraries(args.packages.resolve()))
    with tempfile.TemporaryDirectory(prefix="cylinder-") as t:
        d = Path(t)
        imports = compile_all(d, exe, env, libs)
        path = d / "finite.ndjson"
        export(d, exe, imports, path)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        print("REBUILT_SHA256", digest, flush=True)
        audit(path)
        replay(path, exe, env)
        print("FINITE_REBUILD_PASS", flush=True)
        print("Byte match to the archived Windows export", digest == FINITE_SHA)


if __name__ == "__main__":
    main()
