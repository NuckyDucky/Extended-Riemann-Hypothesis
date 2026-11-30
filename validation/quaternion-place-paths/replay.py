"""Replay the quaternion place proofs with the pinned Mathlib environment."""

import os
from pathlib import Path
import subprocess
import tempfile


DIRECTORY = Path(__file__).resolve().parent
RECIPROCAL = DIRECTORY.parent.parent / "lean" / "SuperZeta" / "Reciprocal.lean"
MODULES = (
    "QuaternionPlaceMatrices",
    "QuaternionPlaceLifts",
    "QuaternionPrimePowerPaths",
    "QuaternionDottieSwap",
)

OLD_DERIVATIVE_PROOF = """  convert h using 1
  dsimp [scalarReturn]
  ring
"""
PORTED_DERIVATIVE_PROOF = """  have hCoefficient :
      exp (L * exp (-L * z)) * (L * (exp (-L * z) * (-L * 1))) =
        -L^2 * exp (-L * z) * scalarReturn L z := by
    unfold scalarReturn
    ring
  exact hCoefficient ▸ (show
    HasDerivAt (scalarReturn L)
      (exp (L * exp (-L * z)) * (L * (exp (-L * z) * (-L * 1)))) z from h)
"""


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
    source = RECIPROCAL.read_text(encoding="utf-8")
    if source.count(OLD_DERIVATIVE_PROOF) != 1:
        raise ValueError("Could not identify the derivative proof in Reciprocal.lean.")
    with tempfile.TemporaryDirectory(prefix="quaternion-place-paths-") as temporary:
        build = Path(temporary)
        reciprocal = build / "SuperZeta" / "Reciprocal.lean"
        reciprocal.parent.mkdir()
        reciprocal.write_text(
            source.replace(OLD_DERIVATIVE_PROOF, PORTED_DERIVATIVE_PROOF),
            encoding="utf-8",
        )
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            part for part in (str(build), env.get("LEAN_PATH")) if part
        )
        subprocess.run(["lean", "--version"], env=env, check=True)
        compile_lean(reciprocal, build, reciprocal.with_suffix(".olean"), env)
        for module in MODULES:
            compile_lean(DIRECTORY / f"{module}.lean", DIRECTORY, build / f"{module}.olean", env)
        print("Quaternion place replay passed.", flush=True)


if __name__ == "__main__":
    main()
