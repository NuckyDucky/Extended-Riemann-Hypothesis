"""Replay the quaternion place proofs with the pinned Mathlib environment."""

import os
from pathlib import Path
import subprocess
import tempfile


DIRECTORY = Path(__file__).resolve().parent
LEAN_SOURCES = DIRECTORY.parent.parent / "lean"
MODULES = (
    "QuaternionPlaceMatrices",
    "QuaternionPlaceLifts",
    "QuaternionPrimePowerPaths",
    "QuaternionDottieSwap",
    "ReturnWordCancellation",
    "DottieReturnWordCancellation",
    "ScaledDottieTurns",
    "ReturnWordGap73",
    "WeightedWordPolynomials",
    "QuaternionTurnProduct",
)


def compile_lean(source, root, target, env):
    print(f"Building {source.name}", flush=True)
    subprocess.run(
        [
            "lean", "-j1", "-s32768", "-DwarningAsError=true",
            "-DmaxHeartbeats=360000", f"--root={root}",
            "-o", str(target), str(source),
        ],
        env=env,
        check=True,
    )


def main():
    with tempfile.TemporaryDirectory(prefix="quaternion-place-paths-") as temporary:
        build = Path(temporary)
        reciprocal = build / "SuperZeta" / "Reciprocal.olean"
        reciprocal.parent.mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            part for part in (str(build), env.get("LEAN_PATH")) if part
        )
        subprocess.run(["lean", "--version"], env=env, check=True)
        compile_lean(LEAN_SOURCES / "SuperZeta" / "Reciprocal.lean", LEAN_SOURCES, reciprocal, env)
        for module in MODULES:
            compile_lean(DIRECTORY / f"{module}.lean", DIRECTORY, build / f"{module}.olean", env)
        print("Quaternion place replay passed.", flush=True)


if __name__ == "__main__":
    main()
