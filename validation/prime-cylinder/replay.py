"""Replay the prime-cylinder, field and corner theorems on the field Lean pin."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
FIELD = HERE.parent / "dottie-score" / "dedekind-mixed-theta"
PIN = "470d5ce1400764999581fd26d5d72b00d990b0f4"
MATHLIB = "0493595ecd5da8ef14742febab99728f98e948e8"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)
PRINT_AXIOMS = re.compile(r"^#print axioms\s+([\w.]+)", re.M)
FIELD_MODULES = ("CenteredFieldScope", "NonCMFieldDescent", "SplitAt59", "AllFieldGreenRanks")
CORNER_MODULES = ("CylinderCornerReadout", "CylinderQuaternionCorners", "CylinderStabilizedAxis")
WINDOW_MODULES = ("CylinderPartnerMarks", "CylinderTensorWeight", "CylinderDyadicWindows")
LINKED_MODULES = ("DirichletFieldApplications", "CompactDirichletComposition", "DirectAbelianScope")
ROTATION_MODULES = ("SuperZeta.CylinderPhase", "SuperZeta.CylinderWindowStability",
                    "CylinderAxialTrace", "SexticCylinderRotation", "SexticRootWindow")


def run(command, **kwargs):
    result = subprocess.run([str(arg) for arg in command], text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs)
    if result.returncode:
        raise RuntimeError(result.stdout or f"{command[0]} exited with {result.returncode}")
    return result.stdout.strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prior_inventory():
    receipt = (HERE / "cylinder-audit-replay.txt").read_text(encoding="utf-8")
    return {name: (sha, int(count)) for name, sha, count in
            re.findall(r"^(\w+) \| ([0-9a-f]{64}) \| (\d+)$", receipt, re.M)}


def get_paths(manifest):
    if manifest is None:
        return []
    manifest = manifest.resolve()
    paths = [(manifest.parent / line.strip()).resolve() for line in
             manifest.read_text(encoding="utf-8-sig").splitlines()
             if line.strip() and not line.lstrip().startswith("#")]
    for path in paths:
        if not path.is_dir():
            raise ValueError(f"Import directory does not exist: {path}")
    return list(dict.fromkeys(paths))


class Replay:
    def __init__(self, lean, stage, paths, sources, source_deps):
        self.lean = lean
        self.stage = stage
        self.paths = list(dict.fromkeys([stage, *paths]))
        self.sources = sources
        self.source_deps = source_deps
        self.toolchain = Path(run([lean, "--print-prefix"]))
        self.env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, self.paths)),
                        LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(self.toolchain))
        self.flags = [lean, "-j1", "-s32768", "-M10000", "-DwarningAsError=true"]
        self.checked = {}
        self.active = set()
        self.lines = []

    def source(self, name):
        relative = Path(*name.split(".")).with_suffix(".lean")
        for root in self.sources:
            candidate = root / relative
            if candidate.is_file():
                return candidate, root
        return None

    def compile(self, name, required=False):
        if name in self.checked:
            return self.checked[name]
        if name in self.active:
            raise ValueError(f"Import cycle involving {name}")
        result = self.source(name)
        if result is None:
            if required:
                raise ValueError(f"Missing source for {name}")
            return None
        source, root = result
        relative = Path(*name.split(".")).with_suffix(".olean")
        if not required and any((path / relative).is_file() for path in
                                [*self.paths, self.toolchain / "lib" / "lean"]):
            return None
        if not required and not self.source_deps:
            return None
        self.active.add(name)
        content = source.read_text(encoding="utf-8-sig")
        for dep in IMPORT.findall(content):
            self.compile(dep)
        obj = self.stage / relative
        obj.parent.mkdir(exist_ok=True, parents=True)
        output = run([*self.flags, "--root=" + str(root), "-o", obj, source], env=self.env)
        if not obj.is_file():
            raise RuntimeError(f"Missing .olean output for {name}")
        reports = REPORT.findall(output)
        found = [n for n, _ in reports]
        for declaration in PRINT_AXIOMS.findall(content):
            if not any(n == declaration or n.endswith("." + declaration) for n in found):
                raise RuntimeError(f"{name}: missing axiom report for {declaration}")
        for declaration, axioms in reports:
            unexpected = {ax.strip() for ax in (axioms or "").split(",") if ax.strip()} - ALLOWED
            if unexpected:
                raise RuntimeError(f"{declaration}: unexpected axioms {', '.join(sorted(unexpected))}")
        self.checked[name] = output
        self.active.remove(name)
        self.lines += [f"{name}.lean SHA256 {digest(source)}", output]
        print(f"{name} compiled and reported axioms checked", flush=True)
        return output

    def kernel_replay(self, names):
        if not names:
            return
        probe = self.stage / "ReplaySelected.lean"
        lines = ["import LeanChecker", "", "#eval do"]
        for name in names:
            lines += [f"  replayFromImports \u0060{name}", f'  IO.println "KERNEL_REPLAY {name}"']
        probe.write_text("\n".join(lines) + "\n", encoding="utf-8")
        output = run([*self.flags, probe], env=self.env)
        expected = [f"KERNEL_REPLAY {name}" for name in names]
        if output.splitlines() != expected:
            raise RuntimeError("Unexpected independent kernel output:\n" + output)
        self.lines.append(output)
        print(output, flush=True)


def check_two_scale_sources(replay, project):
    """Recompile Grant's two imported modules and check the two excerpted proofs."""
    revision = "b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7"
    root = project.resolve() / "src"
    files = ["Statements.lean", "Scalar.lean", "FixedZero.lean", "New/Endgame/PrimeError.lean"]
    run(["git", "-C", root, "diff", "--quiet", revision, "--", *files])
    excerpts = (HERE / "GrantTwoScale.lean").read_text(encoding="utf-8")
    for filename, decl in [("Scalar.lean", "collective_scalar_comparison"),
                           ("FixedZero.lean", "fixed_zero_exponents")]:
        source = (root / filename).read_text(encoding="utf-8")
        start = source.index("theorem " + decl)
        block = source[start:source.index("\n\n", start)]
        if block not in excerpts:
            raise ValueError(f"GrantTwoScale.lean differs from the published proof of {decl}")

    replay.lines.append("Grant two-scale source " + revision)
    for module in ["Statements", "New.Endgame.PrimeError"]:
        relative = Path(*module.split("."))
        source = root / relative.with_suffix(".lean")
        # New is also the root of the full compact proof's module tree.
        # Keep the isolated recompile outside that import tree and verify
        # its bytes against the very object our bridge will import.
        if module == "Statements":
            obj = replay.stage / "Statements.olean"
        else:
            obj = replay.stage / "upstream" / relative.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run([*replay.flags, "--root=" + str(root), "-o", obj, source], env=replay.env)
        if module != "Statements":
            imports = next((path for path in replay.paths if (path / "New").is_dir()), None)
            if imports is None or digest(imports / relative.with_suffix(".olean")) != digest(obj):
                raise ValueError(f"The compact dependency for {module} differs from the fresh compile")
        replay.lines.append(f"Recompiled {module} from Grant source; object SHA256 {digest(obj)}")
    print("Upstream inputs recompiled and excerpted proof bodies matched", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=("audit", "field", "corners", "windows", "linked", "abelian",
                                          "field-results", "rotations", "green-blocks", "excursions",
                                          "contributions", "two-scale"))
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True, help="checkout at the field Mathlib pin")
    parser.add_argument("--imports", type=Path, required=True, help="ordered manifest of compiled import directories")
    parser.add_argument("--stage", type=Path, help="fresh build directory (default: a temporary directory)")
    parser.add_argument("--source-deps", action="store_true",
                        help="build missing imports from the repository's source directories")
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--two-scale-source", type=Path, help="Grant checkout's papers/two-scale directory")
    args = parser.parse_args()
    lean = args.lean.resolve()
    version = run([lean, "--version"])
    revision = run(["git", "-C", args.mathlib, "rev-parse", "HEAD"])
    if PIN not in version or revision != MATHLIB:
        raise ValueError("Lean or Mathlib differs from the field pin")
    stage = args.stage.resolve() if args.stage else Path(tempfile.mkdtemp(prefix="prime-cylinder-"))
    if stage.exists() and any(stage.iterdir()):
        raise ValueError("Choose an empty stage so old objects cannot shadow the audited source")
    stage.mkdir(exist_ok=True, parents=True)
    sources = [HERE, FIELD, ROOT / "validation" / "quaternion-place-paths",
               ROOT / "validation" / "alpoge-super-zeta",
               ROOT / "validation" / "alpoge-super-zeta" / "gaussian-prime-windows",
               ROOT / "lean-ideal73", ROOT / "lean"]
    replay = Replay(lean, stage, get_paths(args.imports), sources,
                    args.source_deps or args.scope == "audit")
    replay.lines.extend([version, "Mathlib " + revision])
    if args.scope == "audit":
        inventory = prior_inventory()
        if len(inventory) != 55:
            raise ValueError("Unexpected cylinder audit inventory")
        for name, (sha, _) in inventory.items():
            source = replay.source(name)
            if source is None or digest(source[0]) != sha:
                raise ValueError(f"{name} does not match the audited source SHA-256")
        # The combined module must be compiled with the audited source set
        # ahead of each caller-supplied olean directory.
        remaining = set(inventory) - {"PrimeCylinderAudit"}
        while remaining:
            ready = sorted(name for name in remaining if not (
                set(IMPORT.findall(replay.source(name)[0].read_text(encoding="utf-8-sig"))) & remaining))
            if not ready:
                raise ValueError("Cycle in the audited module inventory")
            for name in ready:
                replay.compile(name, required=True)
            remaining.difference_update(ready)
        output = replay.compile("PrimeCylinderAudit", required=True)
        counts = {name: int(count) for name, count in re.findall(
            r"^AUDIT_(?:MODULE|CURRENT)\s+(\w+)\s+(\d+)\s*$", output, re.M)}
        if counts != {name: count for name, (_, count) in inventory.items()}:
            raise RuntimeError("The theorem inventory differs from the saved cylinder audit")
        names = ("PrimeHornAllRanks", "PrimeCylinderAudit")
    else:
        if args.scope in ("linked", "abelian", "windows", "field-results", "rotations",
                          "green-blocks", "excursions", "contributions", "two-scale"):
            replay.flags = [lean, "-j1", "-s65536", "-M21500", "-DwarningAsError=true"]
        if args.scope == "two-scale":
            if args.two_scale_source is None:
                parser.error("two-scale requires --two-scale-source")
            check_two_scale_sources(replay, args.two_scale_source)
        if args.scope == "field":
            for name in ("DedekindDiscriminant23TwentyEndpointLogic", "DedekindDiscriminant23TwentyBand"):
                replay.compile(name, required=True)
        names = {
            "field": FIELD_MODULES,
            "corners": CORNER_MODULES,
            "windows": ("AllFieldGreenRanks", *WINDOW_MODULES),
            "linked": LINKED_MODULES,
            "abelian": ("DirectAbelianScope",),
            "field-results": ("CylinderPrimePairOverlap", "FieldResults"),
            "rotations": ROTATION_MODULES,
            "green-blocks": (*ROTATION_MODULES, "SuperZeta.CylinderAdaptiveProjection",
                             "GreenBlockVolume", "SexticGreenRotations", "SexticJoinedWindows",
                             "CylinderCornerReadout", "CylinderQuaternionCorners",
                             "SexticQuaternionTriples", "SexticPrefixVolume", "SexticTriplePaint",
                             "SexticTrioExamples", "SexticTrioWindow", "SexticFourFive",
                             "SexticPrimeNTuples", "SexticGroupCriterion"),
            "excursions": ("SexticLogCancellation", "SexticCountExcursions"),
            "two-scale": ("GrantTwoScale", "TwoScalePrimeWeights", "TwoScalePaint", "TwoScaleSextic"),
            "contributions": ("Discriminant23ThetaEnvelope", "DedekindDiscriminant23CharacterPolynomial",
                              "DedekindDiscriminant23CharacterComplex", "FoldedExponentialTaylor",
                              "DedekindDiscriminant23CharacterMoments", "SexticContributionAudit"),
        }[args.scope]
        for name in names:
            replay.compile(name, required=True)
    if args.scope == "two-scale":
        names = ("Statements", "New.Endgame.PrimeError", *names)
    replay.kernel_replay(names)
    if args.receipt:
        args.receipt.write_text("\n".join(replay.lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError) as error:
        sys.exit(str(error))
