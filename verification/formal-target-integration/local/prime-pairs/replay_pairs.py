"""Native replay over the signed supplier manifest. The complete linked graph
also needs the local TenthPass, Liu and Tau Ceti objects. The hosted build
checks the shared arithmetic declarations and a separate direct strip proof.
"""
import argparse
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO / "verification/ordered-mass-cylinder"))
import replay_green_trajectory as green


def shared_source(out):
    """Keep the exact proofs of the selected declarations, without Hu/Tau imports."""
    body = ["import SignedPrimePairDistance", "import DirichletFieldApplications",
            "import NonCMFieldDescent", "import MinimalCompositumFiniteCells"]
    pieces = [
        ("ERH", "supplied_erh_of_pairs", ["field_of_pairs"]),
        ("Endgame", "supplied_erh_of_distant_pairs", ["total_square", "far_to_pairs"]),
        ("Tower", "class_zero_forces_restricted_pairs", [
            "weight_eq_good", "weight_at_minimal", "restricted_distant",
            "restricted_far", "tower_and_sextic_of_restricted"]),
    ]
    for suffix, stop, names in pieces:
        src = (HERE / f"SignedPrimePair{suffix}.lean").read_text(encoding="utf8")
        start = src.index("namespace FieldTarget.PrimePairs")
        end = src.index("\ntheorem " + stop, start)
        body.append(src[start:end] + "\nend\nend FieldTarget.PrimePairs")
        for name in names:
            check = "#print axioms FieldTarget.PrimePairs." + name
            green.require(check in src.splitlines(), f"Missing audit: {name}")
            body.append(check)
    out.mkdir(parents=True)
    path = out / "HostedSharedPairs.lean"
    path.write_text("\n".join(body) + "\n", encoding="utf8")
    return path


def suffix_source(folder):
    """Replay the two exact field lemmas that use no external Riesz objects."""
    src = (HERE.parent / "liu-step5/LiuStepFive.lean").read_text(encoding="utf8")
    parts = ["import DedekindCenteredPrimeArea",
             src[src.index("namespace FieldTarget.LiuStepFive"):src.index("/-- A difference")],
             src[src.index("universe u"):src.index("/-- The upper and lower costs")],
             src[src.index("def splitCellSuffixCount"):src.index("#print axioms")]]
    for name in ["relative_cell_eq_suffix_counts", "relative_cell_le_of_suffix_counts"]:
        check = "#print axioms FieldTarget.LiuStepFive." + name
        green.require(check in src.splitlines(), f"Missing audit: {name}")
        parts.append(check)
    path = folder / "HostedLiuSuffix.lean"
    path.write_text("\n".join(parts) + "\n", encoding="utf8")
    return path


def hosted(folder, stem, old, new):
    """Change only an import to its audited subset. Keep the full theorem text."""
    src = (HERE / ("SignedPrimePair" + stem + ".lean")).read_text(encoding="utf8")
    before, after = f"import {old}\n", f"import {new}\n"
    green.require(src.count(before) == 1, f"Unexpected import in {stem}")
    path = folder / ("HostedPair" + stem + ".lean")
    path.write_text(src.replace(before, after), encoding="utf8")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("packet", "packages", "out", "lean"):
        parser.add_argument("--" + flag, required=True, type=Path)
    parser.add_argument("--lane", choices=("arithmetic", "tower", "all"), default="all")
    args = parser.parse_args()
    out = args.out.resolve()
    green.require(not out.exists(), "Choose a new output directory")
    shared = shared_source(out.parent / (out.name + "-sources"))
    sources = {HERE / f"SignedPrimePair{k}.lean": n for k, n in
               [("Cells", 6), ("Area", 5), ("Distance", 4), ("Energy", 3), ("Peaks", 7), ("Count", 5), ("SmallShell", 3), ("Support", 5), ("Motion", 7)]}
    sources[suffix_source(shared.parent)] = 2
    sources[hosted(shared.parent, "Witness", "LiuStepFive", "HostedLiuSuffix")] = 4
    for src, n in green.REPLAY_SOURCES.items():
        if src.stem.startswith("MinimalCompositum") or src.stem == "Step5CharacterFilter":
            sources[src] = n
        if src.stem == "MinimalCompositumFiniteCells":
            break
    sources[shared] = 8
    sources[hosted(shared.parent, "Strip", "SignedPrimePairTower", "HostedSharedPairs")] = 2
    sources[HERE.parent / "liu-step5/CommutatorSplitPushforward.lean"] = 3
    sources[hosted(shared.parent, "Projection", "SignedPrimePairERH", "HostedSharedPairs")] = 13
    common = {"SignedPrimePairCells", "SignedPrimePairArea", "SignedPrimePairDistance"}
    arithmetic = {"SignedPrimePairMotion", "SignedPrimePairEnergy", "SignedPrimePairPeaks", "SignedPrimePairCount",
                  "SignedPrimePairSmallShell", "SignedPrimePairSupport", "HostedLiuSuffix", "HostedPairWitness"}
    if args.lane != "all":
        sources = {src: n for src, n in sources.items()
                   if src.stem in common or (src.stem in arithmetic) == (args.lane == "arithmetic")}
    packet, manifest, verified = green.verify_packet(args.packet.resolve(strict=True))
    packages = green.package_roots(args.packages.resolve(strict=True), manifest["externalPackagePins"])
    lean = str(args.lean.resolve(strict=True))
    logs, objects = out / "logs", out / "objects"
    logs.mkdir(parents=True)
    objects.mkdir()
    for generated in sources:
        if generated.parent == shared.parent:
            (out / generated.name).write_bytes(generated.read_bytes())
    env = os.environ.copy()
    for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "ERH_BATCH_MODULE", "ERH_BATCH_OLEAN", "GH_TOKEN"):
        env.pop(key, None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, packet / "objects", *packages]))
    version = green.run([lean, "--version"], env, logs / "version.log")
    green.require(version == manifest["compiler"], version)
    receipt = {"lane": args.lane, "compiler": version, "verifiedPacketMembers": verified,
               "manifest": green.PACKET_MANIFEST, "modules": {}}
    command = [lean, "-j1", "-M10000", "--tstack=65536", "-DwarningAsError=true"]
    print(f"Verified {verified} supplier files. {version}", flush=True)
    independent_failures = []
    for src, count in sources.items():
        name = src.stem
        obj = objects / (name + ".olean")
        green.require(not (packet / "objects" / obj.name).exists(), f"Precompiled root {name}")
        build = logs / (name + ".build.log")
        print("Compiling", name, flush=True)
        flags = ["-DautoImplicit=false", "-DmaxHeartbeats=4000000"] if src.parent in (shared.parent, HERE) else []
        try:
            green.run([*command, *flags, f"--root={src.parent}", "-o", str(obj), str(src)], env, build)
            audit = green.run([sys.executable, "-X", "utf8", str(green.HERE / "verify_axioms.py"),
                               str(src), str(build)], env, logs / (name + ".axioms.log"))
            green.require(audit == f"AXIOM_ALLOWLIST_PASS {count}", audit)
            replay_env = dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj))
            result = green.run([*command, str(green.REPLAY)], replay_env, logs / (name + ".replay.log"))
            green.require(result == f"KERNEL_REPLAY {name}", result)
            print(f"{audit}\n{result}", flush=True)
            receipt["modules"][name] = {"sourceSha256": green.sha256(src),
                                        "objectSha256": green.sha256(obj), "audited": count}
            (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf8")
        except RuntimeError as exc:
            if name not in {"SignedPrimePairMotion", "SignedPrimePairEnergy", "SignedPrimePairPeaks", "SignedPrimePairCount",
                            "HostedLiuSuffix", "HostedPairWitness", "SignedPrimePairSmallShell", "SignedPrimePairSupport"}:
                raise
            print(f"Independent check failed for {name}: {exc}", file=sys.stderr, flush=True)
            independent_failures.append(name)
    green.require(not independent_failures, f"Unverified modules: {independent_failures}")


if __name__ == "__main__":
    main()
