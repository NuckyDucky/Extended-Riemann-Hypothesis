"""Recheck the Liu modules using a prepared cylinder LEAN_PATH, then audit the kernel graph."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[2]
LOCAL = WORK / "tmp/pdfs/liu16"
FILES = ["LiuPrime", "LiuLayer", "LiuOneWeight", "LiuGrid", "LiuPhase", "LiuGaussian",
         "LiuImport", "LiuCylinder", "LiuDifference", "LiuCancellation", "LiuMarks",
         "LiuAxes", "LiuWindows", "LiuDottie", "LiuDiagonal", "LiuFrequency",
         "LiuTriangles", "LiuOpposite", "LiuReturn", "LiuBalanced", "LiuMoments",
         "CylinderDualPlanimeter", "CylinderCounterexampleLines", "QuarterLiftOrientation",
         "LiuParity", "LiuChecksum", "LiuReading", "LiuDual", "LiuMask",
         "LiuAveragePhase", "LiuAverageRows", "LiuTagged", "LiuAverage",
         "LiuAverageFactorial", "LiuAverageGaussian", "LiuAverageRate", "LiuAverageTransform",
         "LiuAverageSeries", "LiuAverageRectangle", "LiuAverageMesh", "LiuAverageZeta",
         "LiuAverageDecay", "LiuAverageField", "LiuPolynomialAverage",
         "LiuPaint", "LiuOriented", "LiuQuarter", "LiuRotor", "LiuJoint",
         "DottieCircle", "DottieWords", "DottieFrame", "DottieGain", "DottieShadow",
         "DottieHistory", "DottieMarks", "DottieRotor",
         "DedekindDiscriminant23Field", "DedekindDiscriminant23Quadratic",
         "LiuAverageSplit", "LiuAverageCharacter", "LiuAverageProduct",
         "LiuAverageQuadratic", "LiuAverageStrip", "LiuAverageHeight",
         "DottieFlank", "DottieShell", "DottieTilt", "DottieSlice", "LiuDottieDepth",
         "DottieReference", "LiuRingPaint", "LiuRingDiagonal", "LiuRingPairs",
         "LiuRingChord", "LiuRingRates", "LiuRingCylinder", "LiuRingLoss",
         "LiuRingAnchor", "LiuRingShell"]
# Compile these existing sources under the flat module names used by the
# independent research build. Never change their locations in the project.
SUPPORT = {
    name: HERE.parent / "cylinder-painting-research" / (name + ".lean")
    for name in ["CylinderDualPlanimeter", "CylinderCounterexampleLines"]
}
SUPPORT["QuarterLiftOrientation"] = (HERE.parents[1] / "lean" / "SuperZeta" /
                                  "QuarterLine" / "QuarterLiftOrientation.lean")
SUPPORT.update({
    name: HERE.parents[1] / "validation" / "dottie-score" / "dedekind-mixed-theta" / (name + ".lean")
    for name in ["DedekindDiscriminant23Field", "DedekindDiscriminant23Quadratic"]
})
# The older cylinder imports these two files through its upstream field library.
# Replay them directly against Mathlib first, then use those freshly built objects.
FIELD_FILES = ["DedekindDiscriminant23Field", "DedekindDiscriminant23Quadratic"]
REPLAY_BATCHES = [FIELD_FILES, [name for name in FILES if name not in FIELD_FILES]]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = ("OAI.NumberTheory.Transcendence.Tensor.",
          "OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.",
          "OAI.NumberTheory.ExtendedRiemannHypothesis.Price.",
          "OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.",
          "OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.")
ORIGINAL = WORK / "RESULTS/erh-verification-20261212/channel-analysis/axis-grid/grid-graph.ndjson"
CHECKER = WORK / "ERH-Square-Blocks-Windows/verification/stable-prime-horn-all-ranks/ReplayOne.lean"


def digest(path):
    with path.open("rb") as f:
        return sha256(f.read()).hexdigest()


def describe(path, *, clean, matrix=False):
    with path.open(encoding="utf-8") as f:
        axioms, imports = json.loads(next(f)), json.loads(next(f))
        modules, names, edges = set(), set(), 0
        first = None
        for line in f:
            name, module, _, children, _body = json.loads(line)
            if first is None:
                first = name
            modules.add(module)
            names.add(name)
            edges += len(children)
    used = sorted(m for m in modules if m.startswith("OAI."))
    loaded = sorted(m for m in imports if m.startswith("OAI."))
    blocked = [m for m in loaded if m.startswith(BANNED)]
    markers = {n: n in names for n in [
        "FieldTarget.Recovery.matrix_obstruction", "FieldTarget.Recovery.control_of_matrix",
        "FieldTarget.FiniteGrid.supplied_erh", "FieldTarget.LiuOneWeight.detect",
        "FieldTarget.LiuGaussian.vanish", "FieldTarget.LiuGrid.two_limits",
        "FieldTarget.FiniteGrid.disk", "FieldTarget.Recovery.reconstruct",
        "FieldTarget.LiuDottie.widths", "SuperZeta.StirlingCorrection.dottieFlankHeight_inverse",
        "SuperZeta.StirlingCorrection.height_from_marked_arrow", "FieldTarget.CylinderDyadic.real_nonzero"]}
    if clean:
        assert first == ("FieldTarget.LiuWindows.criterion" if matrix else "FieldTarget.LiuCylinder.conclusion")
        assert not blocked and not any(m.startswith(BANNED) for m in used)
        if matrix:
            assert {"FieldTarget.LiuAxes.exact_height", "FieldTarget.LiuAxes.le_of_fits",
                    "FieldTarget.PrimePairs.CylinderDet.det_oriented"}.issubset(names)
        assert set(axioms) == ALLOWED
        assert not any(list(markers.values())[:3])
        assert all(list(markers.values())[3:])
        assert not {"RecoveryERH", "FiniteGridERH", "CompareRoutes"}.intersection(imports)
    return dict(root=first, axioms=axioms, graph_sha256=digest(path), declarations=len(names),
                dependency_edges=edges, modules_used=len(modules), modules_imported=len(imports),
                openai_modules_used=len(used), openai_modules_imported=len(loaded),
                openai_tensor_modules_used=sum(m.startswith(BANNED[0]) for m in used),
                openai_tensor_modules_imported=sum(m.startswith(BANNED[0]) for m in loaded),
                groups=dict(sorted(Counter(".".join(m.split(".")[:4]) for m in used).items())),
                markers=markers, **({"used": used, "loaded_only": sorted(set(loaded)-set(used))}
                                    if clean else {}))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default=None)
    ap.add_argument("--path-file", type=Path, help="File containing the prepared project LEAN_PATH")
    ap.add_argument("--replay", type=Path, help="LeanChecker ReplayOne.lean")
    ap.add_argument("--compare", action="store_true", help="Also compile the isolated old route")
    ap.add_argument("--graph", type=Path, help="Only inspect an existing LiuCylinder.ndjson")
    ap.add_argument("--matrix-graph", type=Path, help="LiuWindows.ndjson from the same build")
    ap.add_argument("--output", type=Path, help="Write a JSON report")
    opt = ap.parse_args()
    graph = opt.graph
    matrix_graph = opt.matrix_graph
    if not graph:
        local = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe"
        lean = opt.lean or (str(local) if local.exists() else "lean")
        if opt.path_file:
            path = opt.path_file.read_text(encoding="utf-8-sig").strip()
        elif (LOCAL / "lp").exists():
            path = (LOCAL / "lp").read_text(encoding="utf-8-sig").strip()
        else:
            path = os.environ["LEAN_PATH"]
        # Only take already compiled upstream objects. Rebuild the local modules in order.
        build = Path(tempfile.mkdtemp(prefix="liu-cylinder-"))
        print("Build directory", build, flush=True)
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + path, LEAN_NUM_THREADS="2")
        args = [lean, "-j2", "-M9500", "--tstack=65536", "-DmaxHeartbeats=2400000",
                "-DautoImplicit=false"]

        def run(extra):
            proc = subprocess.run(args + extra, env=env, cwd=build, encoding="utf-8",
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            if "sorryAx" in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
                raise RuntimeError("unexpected placeholder")

        for name in FILES + (["CompareRoutes"] if opt.compare else []):
            src = name + ".lean"
            shutil.copyfile(SUPPORT.get(name, HERE / src), build / src)
            run(["-o", name + ".olean", src])
            if opt.replay or (name == "CompareRoutes" and CHECKER.exists()):
                env.update(ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(build / (name + ".olean")))
                run([str((opt.replay or CHECKER).resolve())])
        if not opt.replay:
            for batch in REPLAY_BATCHES:
                env.update(LIU_MODULES=",".join(batch), LIU_BUILD=str(build))
                run([str(HERE / "ReplayLiu.lean")])
        shutil.copyfile(HERE / "LiuAudit.lean", build / "LiuAudit.lean")
        run(["LiuAudit.lean"])
        graph = build / "LiuCylinder.ndjson"
        src = (HERE / "LiuAudit.lean").read_text(encoding="utf-8")
        src = src.replace("import LiuCylinder", "import LiuWindows")
        src = src.replace("LiuCylinder.ndjson", "LiuWindows.ndjson")
        src = src.replace("FieldTarget.LiuCylinder.conclusion", "FieldTarget.LiuWindows.criterion")
        (build / "LiuWindowsAudit.lean").write_text(src, encoding="utf-8")
        run(["LiuWindowsAudit.lean"])
        matrix_graph = build / "LiuWindows.ndjson"
    data = {"conditional": describe(graph, clean=True)}
    if matrix_graph:
        data["integer_matrices"] = describe(matrix_graph, clean=True, matrix=True)
    if ORIGINAL.exists():
        data["original"] = describe(ORIGINAL, clean=False)
    data["sources"] = {p.name: digest(p) for p in sorted(HERE.glob("*.lean"))}
    data["support_sources"] = {p.relative_to(HERE.parents[1]).as_posix(): digest(p)
                               for p in sorted(SUPPORT.values())}
    report = json.dumps(data, indent=2) + "\n"
    if opt.output:
        opt.output.write_text(report, encoding="utf-8")
    else:
        print(report)


if __name__ == "__main__":
    main()
