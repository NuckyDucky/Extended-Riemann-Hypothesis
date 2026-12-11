"""Compile and replay the green trajectory and minimal compositum with pinned Windows suppliers."""

import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
REPLAY = REPO / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
ROOTS = {"CylinderGreenTrajectoryRankBound": 1, "CylinderGreenTrajectory": 11}
COMPOSITUM = HERE / "minimal-compositum"
PAINT = REPO / "verification/cylinder-painting-research"
REPLAY_SOURCES = {
    **{HERE / f"{name}.lean": count for name, count in ROOTS.items()},
    COMPOSITUM / "MinimalCompositumFields.lean": 7,
    COMPOSITUM / "MinimalCompositumSplitting.lean": 3,
    COMPOSITUM / "MinimalCompositumScore.lean": 10,
    REPO / "verification/formal-target-integration/local/liu-step5/Step5CharacterFilter.lean": 2,
    COMPOSITUM / "MinimalCompositumCharacters.lean": 3,
    COMPOSITUM / "MinimalCompositumFiniteCells.lean": 3,
    COMPOSITUM / "MinimalCompositumUnboundedPrimes.lean": 3,
    COMPOSITUM / "MinimalCompositumClosedWindows.lean": 3,
    COMPOSITUM / "MinimalCompositumOccupation.lean": 5,
    COMPOSITUM / "MinimalCompositumCofinalBound.lean": 3,
    COMPOSITUM / "MinimalCompositumPrimeEvents.lean": 3,
    COMPOSITUM / "MinimalCompositumExponentBound.lean": 4,
    COMPOSITUM / "MinimalCompositumWindowTransfer.lean": 5,
    PAINT / "CylinderPlanimeter.lean": 15,
    PAINT / "CylinderWheelCountArea.lean": 4,
    COMPOSITUM / "MinimalCompositumShortGaps.lean": 5,
    COMPOSITUM / "MinimalCompositumPlanimeter.lean": 9,
    COMPOSITUM / "MinimalCompositumWheelArea.lean": 3,
    COMPOSITUM / "MinimalCompositumRieszNet.lean": 2,
    COMPOSITUM / "MinimalCompositumGreenCriterion.lean": 4,
    COMPOSITUM / "MinimalCompositumGapMoment.lean": 4,
    REPO / "verification/stable-cylinder-readouts/source/PrimeHornPhaseCylinders.lean": 18,
    REPO / "validation/dottie-score/dedekind-mixed-theta/PrimeHornFlipData.lean": 2,
    REPO / "verification/stable-prime-cylinder-finite/source/PrimeHornFlip829.lean": 4,
    PAINT / "CylinderCubeProbe.lean": 10,
    PAINT / "CylinderSquareProbe.lean": 9,
    PAINT / "CylinderCornerInteraction.lean": 5,
    PAINT / "CylinderTripletFrames.lean": 7,
    PAINT / "CylinderWeilTrace.lean": 14,
    PAINT / "CylinderCubicCorrection.lean": 11,
    PAINT / "SexticPointDifferences.lean": 4,
    PAINT / "CylinderCenteredCornerDisk.lean": 17,
    PAINT / "CylinderUnitCornerPaint.lean": 9,
    PAINT / "CylinderDualPlanimeter.lean": 5,
    PAINT / "CylinderCounterexampleLines.lean": 22,
    PAINT / "CylinderPaintedPrimeWindows.lean": 8,
    HERE / "OrientedSexticPlanimeter.lean": 8,
    HERE / "OrientedDisplayPlaces.lean": 3,
}
PACKET_MANIFEST = "b5681a094430c2a4fd78e823787a68576d0fe6d54788b3baab9f22113d8b3d92"
FILE_MANIFEST = "e08906e0f0ad02bf23eb3c519d1ae5a187bab20524cf600926187896a6f33b81"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def verify_packet(packet):
    if not (packet / "supplier-manifest.json").is_file():
        packet = packet / "supplier-packet"
    supplier_file = packet / "supplier-manifest.json"
    member_file = packet / "files.sha256.json"
    require(sha256(supplier_file) == PACKET_MANIFEST, "Supplier manifest SHA-256 mismatch")
    require(sha256(member_file) == FILE_MANIFEST, "File manifest SHA-256 mismatch")
    manifest = read_json(supplier_file)
    members = read_json(member_file)
    present = {p.relative_to(packet).as_posix() for p in packet.rglob("*") if p.is_file()}
    require(present == set(members) | {member_file.name}, "Extra or missing supplier packet members")
    for name, expected in members.items():
        relative = PurePosixPath(name)
        require(not relative.is_absolute() and ".." not in relative.parts, f"Invalid member path: {name}")
        require(sha256(packet / name) == expected, f"Packet digest mismatch: {name}")
    for name in ROOTS:
        expected = manifest["sourceRootsToCompile"][name]
        require(sha256(HERE / f"{name}.lean") == expected, f"Canonical source digest mismatch: {name}")
    for source in REPLAY_SOURCES:
        require(f"objects/{source.stem}.olean" not in members,
                f"Packet contains a precompiled replay root: {source.stem}")
    return packet, manifest, len(members)


def package_roots(packages, pins):
    repo_pins = {row["name"]: row["rev"] for row in read_json(REPO / "lake-manifest.json")["packages"]}
    roots = []
    for name, expected in pins.items():
        require(repo_pins.get(name) == expected, f"Repository Lake pin changed for {name}")
        package = packages / name
        result = subprocess.run(
            ["git", "--no-optional-locks", "-C", str(package), "rev-parse", "HEAD"],
            check=True, capture_output=True, encoding="utf-8",
        )
        actual = result.stdout.strip()
        require(actual == expected, f"Installed package revision mismatch for {name}: {actual}")
        library = package / ".lake/build/lib/lean"
        if name == "Cli" and not library.exists():
            continue  # This pinned package has no imported modules in this packet.
        roots.append(library.resolve(strict=True))
    return roots


def run(command, env, log):
    result = subprocess.run(command, cwd=REPO, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(result.stdout)
    output = result.stdout.decode("utf-8", errors="replace").strip()
    if result.returncode:
        print(output, file=sys.stderr)
        raise RuntimeError(f"Command failed ({result.returncode}); see {log}")
    return output


def replay(args):
    out = args.out.resolve()
    require(not out.exists(), f"Output directory must be new: {out}")
    packet, manifest, member_count = verify_packet(args.packet.resolve(strict=True))
    packages = package_roots(args.packages.resolve(strict=True), manifest["externalPackagePins"])
    lean = str(args.lean.resolve(strict=True))
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ERH_BATCH_MODULE", "ERH_BATCH_OLEAN"):
        env.pop(key, None)
    version = subprocess.run([lean, "--version"], env=env, check=True, capture_output=True, encoding="utf-8").stdout.strip()
    require(version == manifest["compiler"], f"Wrong Lean compiler: {version}")

    objects = out / "objects"
    logs = out / "logs"
    out.mkdir(parents=True)
    objects.mkdir()
    logs.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, packet / "objects", *packages]))
    records = {}
    print(f"Verified {member_count} packet files and {len(manifest['externalPackagePins'])} package pins.", flush=True)

    for source, count in REPLAY_SOURCES.items():
        name = source.stem
        obj = objects / f"{name}.olean"
        build = logs / f"{name}.build.log"
        axiom = logs / f"{name}.axioms.log"
        kernel = logs / f"{name}.replay.log"
        run([lean, "-j1", "-DwarningAsError=true", f"--root={source.parent}", "-o", str(obj), str(source)], env, build)
        audit = run([sys.executable, "-X", "utf8", str(HERE / "verify_axioms.py"), str(source), str(build)], env, axiom)
        require(audit == f"AXIOM_ALLOWLIST_PASS {count}", f"Unexpected axiom report count for {name}")
        replay_env = {**env, "ERH_BATCH_MODULE": name, "ERH_BATCH_OLEAN": str(obj)}
        replay_output = run([lean, "-j1", "-DwarningAsError=true", str(REPLAY)], replay_env, kernel)
        require(replay_output == f"KERNEL_REPLAY {name}", f"Unexpected kernel replay report for {name}")
        print(f"{audit}\n{replay_output}", flush=True)
        records[name] = {
            "sourcePath": source.relative_to(REPO).as_posix(),
            "sourceSha256": sha256(source),
            "objectFiles": {p.name: sha256(p) for p in sorted(objects.glob(f"{name}.*")) if p.is_file()},
            "logFiles": {p.name: sha256(p) for p in (build, axiom, kernel)},
        }

    receipt = {
        "compiler": version,
        "supplierManifestSha256": PACKET_MANIFEST,
        "memberManifestSha256": FILE_MANIFEST,
        "verifiedPacketMembers": member_count,
        "externalPackagePins": manifest["externalPackagePins"],
        "modules": records,
    }
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", required=True, type=Path, help="extracted supplier packet directory")
    parser.add_argument("--out", required=True, type=Path, help="new directory for objects and evidence")
    parser.add_argument("--lean", required=True, type=Path, help="native Lean 4.35 Windows executable")
    parser.add_argument("--packages", required=True, type=Path, help="Lake packages directory with matching built packages")
    try:
        replay(parser.parse_args())
    except (OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Cylinder replay failed: {exc}\n")


if __name__ == "__main__":
    main()
