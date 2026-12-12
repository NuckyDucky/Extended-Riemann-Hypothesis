"""Full local replay for the ERH-Local Windows checkpoint. No git or network actions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime
from time import monotonic
from native_paths import merge_new

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
CHECKER = REPO / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
AUDIT = REPO / "verification/ordered-mass-cylinder/verify_axioms.py"
LEAN_SHA = "ec7a472d1c12a09b0c0c718f7427c2be527b3f5f07810fdbe076c2507c7a91ea"
MODULES = {"LiuTauCetiCeiling": 4, **{"SignedPrimePair" + k: n for k, n in [
    ("Cells", 6), ("Area", 5), ("Distance", 4), ("Energy", 3),
    ("Peaks", 7), ("Count", 5), ("ERH", 4), ("Readings", 6), ("Endgame", 5),
    ("Tower", 6), ("Strip", 2), ("SmallShell", 3), ("Support", 5), ("Witness", 4), ("Linked", 3),
    ("Motion", 7), ("Riesz", 10), ("Blocks", 5), ("Variation", 5), ("BlockERH", 5),
    ("Grounding", 6), ("Selection", 5),
    ("Projection", 13), ("Lifts", 4), ("TwistPaint", 12), ("PaintPackets", 5),
    ("Fourth", 10), ("Spire", 12), ("LiftPaint", 17), ("Moon", 6)]},
    "CylinderOrientation": 6, "CylinderTriplePaint": 12,
    "CylinderIntegerPlanes": 3, "CylinderComplexReadout": 7,
    "CylinderOrderedPaint": 20, "SignedPrimePairFixedWindow": 9,
    "SignedPrimePairSexticCorrection": 8, "SignedPrimePairRatio": 5, "SignedPrimePairCluster": 7}


def require(test, message):
    if not test:
        raise RuntimeError(message)


def digest(file):
    with file.open("rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def plan():
    done = set()
    for name, expected in MODULES.items():
        src = (HERE / (name + ".lean")).read_text(encoding="utf-8-sig")
        declarations = re.findall(r"^#print axioms (\S+)", src, re.M)
        require(len(declarations) == len(set(declarations)) == expected, name + " audit list")
        for module in re.findall(r"^import (\S+)", src, re.M):
            require(module not in MODULES or module in done, f"{name} needs {module} first")
        require(not re.search(r"^\s*(?:axiom|sorry|admit)\b", src, re.M), name + " placeholder")
        done.add(name)
    print(f"PLAN {len(done)} modules, {sum(MODULES.values())} named checks", flush=True)


def checkpoint_paths(root, spec):
    results = root / "RESULTS"
    cut = results / "step4-relative-cutoff-20261210"
    hist = results / "eleventh-pass-historical-20261208-151501"
    old = root / "source-388230f992d2b49255e26b648716bc497be9a781"
    fourth = hist / "authenticated-evidence/fourth-pass-windows-20261208-111248"
    paths = [
        cut / "namespaces", cut / "verified-checkpoint/windows/tenth-pass",
        hist / "namespace-imports", results / "step5-quaternion-triplet-frames-20261210",
        results / "step5-oriented-sextic-planimeter-20261210/objects",
        results / "step5-liu-split-rewrite-20261210/integrated-final/objects",
        results / "step5-cylinder-trajectory-20261210/supplier-packet/objects",
        results / "liu-step5-port-20261210/fresh/objects", cut / "objects",
        cut / "step3-replay/evidence/objects", cut / "ci-suppliers",
        old / ".lake/build/lib/lean", hist / "objects",
        old / ".lake/packages/GRH/grh-compact/.lake/build/lib/lean",
        results / "hu-dottie-actual-20261208-111248/hu-inputs",
        cut / "verified-checkpoint/windows/scoped-grid",
        fourth / "retry/objects", fourth / "previous/objects",
        root / "axiom-provider-inputs/objects",
        results / "step5-minimal-compositum-finite-cells-20261210/planimeter-final/objects",
        root / "scratch-erh-bridge-20261211",
        *sorted((hist / "authenticated-evidence").glob("*/objects")),
    ]
    extra = spec["leanPath"]
    if isinstance(extra, str):
        extra = extra.split(os.pathsep)
    paths.extend(Path(p) for p in extra if p)
    return list(dict.fromkeys(str(p) for p in paths if p.is_dir()))


def execute(args):
    require(os.name == "nt", "The saved supplier objects are Windows native")
    require(1 <= args.threads <= 12 and 1024 <= args.memory <= 16384, "Invalid resource setting")
    root = args.root.resolve(strict=True)
    data = root / "RESULTS/liu-native-recovery-20261210-011435/environment.json"
    spec = json.loads(data.read_text(encoding="utf-8-sig"))
    lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe"
    require(digest(lean) == LEAN_SHA == spec["compilerSHA256"].lower(), "Compiler SHA-256 mismatch")
    run = root / "RESULTS" / datetime.now().strftime("prime-pairs-full-%Y%m%d-%H%M%S-%f")
    objects, logs = run / "objects", run / "logs"
    objects.mkdir(parents=True)
    logs.mkdir()
    print("EVIDENCE", run, flush=True)
    env = os.environ.copy()
    for k in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "ERH_BATCH_MODULE", "ERH_BATCH_OLEAN", "PYTHONOPTIMIZE"):
        env.pop(k, None)
    # Lean resolves the first directory for a namespace. The Liu and GRH
    # checkpoints each own a distinct subset of New. Keep both in view.
    ns = run / "namespaces"
    entries = merge_new(root, ns)
    (run / "namespace-sha256.json").write_text(json.dumps(entries, indent=2) + "\n", encoding="utf8")
    paths = [str(objects), str(ns), *checkpoint_paths(root, spec)]
    env.update(PYTHONUTF8="1", LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS=str(args.threads))
    (run / "import-roots.txt").write_text("\n".join(paths) + "\n", encoding="utf8")
    def call(command, logfile, extra=None):
        p = subprocess.run(command, cwd=REPO, env={**env, **(extra or {})},
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (logs / logfile).write_bytes(p.stdout)
        output = p.stdout.decode("utf8", errors="replace").strip()
        if p.returncode:
            print(output[:6000], file=sys.stderr, flush=True)
            raise RuntimeError(f"Exit {p.returncode} in {logfile}")
        return output
    version = call([lean, "--version"], "version.log")
    require("version 4.35.0" in version, version)
    if args.check_paths:
        print("CHECKPOINT_LAYOUT_PASS", len(paths), "roots. No proof has been replayed.", flush=True)
        return
    result = {"compiler": version, "memoryMiB": args.memory, "threads": args.threads,
              "namespaceManifest": digest(run / "namespace-sha256.json"),
              "checker": digest(CHECKER), "environment": digest(data), "modules": {}, "complete": False}
    failed = set()
    for name, expected in MODULES.items():
        start = monotonic()
        src = HERE / (name + ".lean")
        ole = objects / (name + ".olean")
        record = {"sha256": digest(src), "state": "pending"}
        result["modules"][name] = record
        try:
            imports = set(re.findall(r"^import (\S+)", src.read_text(encoding="utf8"), re.M))
            require(not failed.intersection(imports), "Blocked by " + str(sorted(failed & imports)))
            print("BUILD", name, flush=True)
            options = [lean, f"-j{args.threads}", f"-M{args.memory}", "--tstack=65536",
                       "-DwarningAsError=true", "-DautoImplicit=false", "-DmaxHeartbeats=4000000"]
            build = name + ".build.log"
            call([*options, f"--root={HERE}", "-o", ole, src], build)
            audit = call([sys.executable, "-X", "utf8", AUDIT, src, logs / build], name + ".axioms.log")
            require(audit == f"AXIOM_ALLOWLIST_PASS {expected}", audit)
            print(audit, flush=True)
            replay = call([lean, "-j1", f"-M{args.memory}", "--tstack=65536", CHECKER],
                          name + ".replay.log", {"ERH_BATCH_OLEAN": str(ole), "ERH_BATCH_MODULE": name})
            require(replay == f"KERNEL_REPLAY {name}", replay)
            require(record["sha256"] == digest(src), "Source changed during replay")
            record.update(state="replayed", objectSha256=digest(ole), count=expected)
            print(replay, flush=True)
        except (RuntimeError, OSError) as exc:
            failed.add(name)
            record.update(state="failed", error=str(exc))
            print(name, exc, file=sys.stderr, flush=True)
        record["seconds"] = round(monotonic()-start, 3)
        result["complete"] = not failed and len(result["modules"]) == len(MODULES)
        (run / "receipt.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    require(not failed, f"Unverified modules: {sorted(failed)}")
    print("FULL_LOCAL_REPLAY_PASS", sum(MODULES.values()), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=REPO.parent)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--memory", type=int, default=16384, help="Lean memory threshold in MiB")
    parser.add_argument("--check-plan", action="store_true", help="Static source check only")
    parser.add_argument("--check-paths", action="store_true", help="Check native paths and compiler without replay")
    options = parser.parse_args()
    plan()
    if not options.check_plan:
        execute(options)
