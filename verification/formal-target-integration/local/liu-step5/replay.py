"""Rebuild selected Liu/Tau sources, audit named declarations, and replay the exact objects."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from recovery import EVIDENCE, HERE, module_path, read, require, sha, verified, write_json

REPO = HERE.parents[3]
COMPILER = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PORTS = [
    "LiuStepFive", "LiuSplitComparison", "Step5PrimeSupport", "Step5CharacterFilter",
    "CommutatorSplitPushforward", "LiuDyadicSplitCount", "LiuRieszPrefixControl",
    "LiuRieszAccuracy", "LiuFixedFieldFourCut", "LiuRieszSummatoryTailPort",
    "LiuFixedFieldSummatoryCount",
]
CHECKER = REPO / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
AUDITOR = REPO / "verification/ordered-mass-cylinder/verify_axioms.py"


def run(cmd, env, log):
    with log.open("wb") as stream:
        code = subprocess.call([str(x) for x in cmd], env=env, cwd=REPO,
                               stdout=stream, stderr=subprocess.STDOUT)
    if code:
        print(log.read_text(encoding="utf-8", errors="replace"), flush=True)
        raise RuntimeError(f"exit {code}: {log.name}")
    return log.read_text(encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recovery", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--supplier", type=Path, action="append", default=[])
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    src = args.recovery.resolve() / "source"
    out = args.out.resolve()
    objects, logs = out / "objects", out / "logs"
    for directory in [objects, logs]:
        directory.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    import_dirs = [str(objects), *[str(x.resolve()) for x in args.supplier], env.get("LEAN_PATH", "")]
    env["LEAN_PATH"] = os.pathsep.join(x for x in import_dirs if x)
    version = run([args.lean, "--version"], env, logs / "compiler.log").strip()
    require(COMPILER in version and "4.35.0," in version, version)
    manifest = read(REPO / "lake-manifest.json")
    require(any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in manifest["packages"]),
            "different mathlib pin")
    intake = read(EVIDENCE / "intake.json")
    # The full upstream declaration owner is blocked. Check its exact source and both
    # reducible aliases before relating the locally scoped predicate to that owner.
    originals = {
        "New/Reduction/Data/GeneralFieldsAndPlaces.lean": (
            "42fc6da9848e9824e1e1cfc483f798a994dc94f8e596faf415710267216bc441",
            ["∀ w : FinPlace K, (p : 𝓞 K) ∈ w.asIdeal → w.q = p ∧ (p : 𝓞 K) ∉ w.asIdeal ^ 2"]),
        "Lib/Adelic/Adeles/Basic.lean": (
            "5d28ea45c3d60dba4b6968a556db0ef0ebb9e64cad4f3f0a54ba9b0070f8a1e5",
            ["abbrev FinPlace : Type _ := HeightOneSpectrum (𝓞 E)",
             "abbrev FinPlace.q : ℕ := w.asIdeal.absNorm"]),
    }
    for path, (digest, excerpts) in originals.items():
        verified(src / path, digest)
        contents = (src / path).read_text(encoding="utf-8")
        require(all(x in contents for x in excerpts), "split-predicate source mismatch: " + path)
    items = [(x["module"], x["sourceSHA256"], src) for x in intake["selectedSources"]]
    if not args.sources_only:
        split_sources = HERE / "split-suppliers"
        provenance = read(split_sources / "provenance.json")
        require(provenance["commit"] == intake["tauCetiPin"], "different Tau Ceti source revision")
        items.extend((row["module"], row["sourceSHA256"], split_sources) for row in provenance["modules"])
        items.extend((name, None, HERE) for name in PORTS)
    records = {}
    for name, expected, base in items:
        rel = module_path(name)
        source = base / rel.with_suffix(".lean")
        if expected is None:
            expected = sha(source)
        else:
            verified(source, expected)
        target = objects / rel.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        opts = ["-j1", "-M10000", "--tstack=65536", "-DautoImplicit=false", "-DmaxHeartbeats=4000000"]
        if base == HERE:
            opts.append("-DwarningAsError=true")
        elif name.startswith("New."):
            opts += ["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true"]
        build = logs / (name + ".build.log")
        run([args.lean, *opts, "--root=" + str(base), "-o", target, source], env, build)
        replay = logs / (name + ".replay.log")
        replay_env = dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(target))
        check = run([args.lean, "-j1", "-M10000", "--tstack=65536", CHECKER], replay_env, replay)
        require(check.strip() == "KERNEL_REPLAY " + name, f"unexpected kernel receipt for {name}")
        record = {"sourceSHA256": expected, "oleanSHA256": sha(target), "buildLogSHA256": sha(build),
                  "kernelReplayLogSHA256": sha(replay)}
        if base == HERE:
            audit = logs / (name + ".axioms.log")
            run([sys.executable, AUDITOR, source, build], env, audit)
            record["axiomLogSHA256"] = sha(audit)
            record["auditedDeclarations"] = re.findall(r"^#print axioms (\S+)", source.read_text(encoding="utf-8"), re.M)
        records[name] = record
        write_json(out / "receipt.json", {"lean": version, "compilerCommit": COMPILER, "mathlibCommit": MATHLIB,
                                         "recoveryArchiveSHA256": intake["archiveSHA256"], "modules": records})
        print("BUILT_AND_REPLAYED", name, flush=True)


if __name__ == "__main__":
    main()
