"""Package the native retry and independently rebuild its successful source closures on another host."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

from recovery import EVIDENCE, FRONTIERS, module_path, ordered_closure, read, require, sha, verified, write_json
from replay import CHECKER, COMPILER, MATHLIB, REPO, run
from retry_repairs import native_package_pins


def copy(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)


def group(name, provider):
    if provider == "liu":
        return "liu"
    if name.startswith(("TauCeti.Algebra.", "TauCeti.LinearAlgebra.", "TauCeti.Analysis.", "TauCeti.Topology.")):
        return "tau-algebra"
    return "tau-arithmetic"


def pack(args):
    baseline, retry, out = (path.resolve() for path in (args.recovery, args.retry, args.out))
    out.mkdir(parents=True, exist_ok=False)
    thin, delta = out / "portable", out / "native"
    intake = read(EVIDENCE / "intake.json")
    for name, key in [("graph", "graphSHA256"), ("progress", "progressSHA256"), ("environment", "environmentSHA256")]:
        verified(baseline / (name + ".json"), intake[key])
    graph = read(baseline / "graph.json")["modules"]
    environment = read(baseline / "environment.json")
    native_pins = native_package_pins(environment)
    parents = read(baseline / "progress.json")["records"]
    summary = read(retry / "summary.json")
    attempts = summary["records"]
    require(summary["parentArchiveSHA256"] == intake["archiveSHA256"], "different parent")
    admitted = sorted(n for n, r in attempts.items() if r["status"] == "compiled-and-replayed")
    require(len(admitted) == summary["newlyCompiledAndReplayed"], "incomplete native summary")
    for filename in ("summary.json", "retry_repairs.py"):
        copy(retry / filename, delta / filename)
    rows = {}
    closure = ordered_closure(graph, admitted)
    for name in closure:
        rel = module_path(name).with_suffix(".lean")
        new = name in attempts
        require((not new and parents[name]["status"] == "compiled") or name in admitted, "open import " + name)
        source = (retry if new else baseline) / "source" / rel
        src_sha = attempts[name]["sourceSHA256"] if new else parents[name]["sourceSHA256"]
        verified(source, src_sha)
        copy(source, thin / "source" / rel)
        rows[name] = {"deps": graph[name]["deps"], "provider": graph[name]["provider"],
                      "gitBlob": graph[name].get("gitBlob"), "sourceSHA256": src_sha,
                      "frozenSourceSHA256": graph[name]["sourceSHA256"],
                      "retryGroup": group(name, graph[name]["provider"]) if new else None}
    for name, record in attempts.items():
        rel = module_path(name)
        source = rel.with_suffix(".lean")
        verified(baseline / "source" / source, record["parentSourceSHA256"])
        verified(retry / "source" / source, record["sourceSHA256"])
        copy(retry / "source" / source, delta / "source" / source)
        patch = retry / "repairs" / (name + ".diff")
        if patch.exists():
            copy(patch, delta / "repairs" / patch.name)
            copy(baseline / "source" / source, delta / "before" / source)
        for kind, key in [("build", "buildLogSHA256"), ("replay", "replayLogSHA256")]:
            if key in record:
                log = retry / "logs" / f"{name}.{kind}.log"
                verified(log, record[key])
                copy(log, delta / "logs" / log.name)
        if name in admitted:
            obj = retry / "objects" / rel.with_suffix(".olean")
            verified(obj, record["oleanSHA256"])
            for filename in (obj.name, obj.name + ".private", obj.name + ".server", rel.name + ".ir", rel.name + ".ir.sig"):
                binary = obj.with_name(filename)
                if binary.is_file():
                    copy(binary, delta / "objects" / rel.parent / filename)
    states = {name: r["status"] for name, r in parents.items()}
    for name, record in attempts.items():
        states[name] = "compiled" if name in admitted else record["status"]
    frontiers = {}
    for root in FRONTIERS:
        deps = ordered_closure(graph, [root])
        failed = [n for n in deps if states[n] in ("compile-failed", "replay-failed")]
        frontiers[root] = {"status": states[root], "failedInClosure": len(failed)}
        if len(failed) <= 12:
            frontiers[root]["failures"] = failed
    metadata = {"parentArchiveSHA256": intake["archiveSHA256"], "compilerCommit": COMPILER, "mathlib": MATHLIB,
                "nativePackagePins": native_pins, "liuOptions": environment["liuOptions"], "groups": {},
                "attempts": len(attempts), "nativeReplays": len(admitted), "closureSize": len(rows),
                "frontiers": frontiers, "modules": rows}
    for label in ("liu", "tau-algebra", "tau-arithmetic"):
        metadata["groups"][label] = sum(row["retryGroup"] == label for row in rows.values())
    write_json(thin / "manifest.json", metadata)
    for folder in (thin, delta):
        copy(REPO / "verification/liu-pr12-assimilation/upstream/LICENSE", folder / "LICENSE")
    write_json(delta / "members.json", {f.relative_to(delta).as_posix(): sha(f) for f in sorted(delta.rglob("*")) if f.is_file()})
    print({k: v for k,v in metadata.items() if k in ("attempts","nativeReplays","closureSize","groups","frontiers")})


def rebuild(args):
    packet, out = args.packet.resolve(), args.out.resolve()
    verified(packet / "manifest.json", args.manifest_sha256)
    meta = read(packet / "manifest.json")
    require(meta["compilerCommit"] == COMPILER and meta["mathlib"] == MATHLIB, "wrong integration pins")
    actual_pin = subprocess.check_output(["git", "-C", REPO / ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
    require(actual_pin == MATHLIB, "installed Mathlib differs")
    out.mkdir(parents=True, exist_ok=False)
    logs, objects = out / "logs", out / "objects"
    logs.mkdir()
    objects.mkdir()
    paths = [str(objects), os.environ.get("LEAN_PATH", "")]
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONUTF8="1", LEAN_PATH=os.pathsep.join(filter(None, paths)))
    version = run([args.lean, "--version"], env, logs / "compiler.log").strip()
    require("4.35.0," in version and COMPILER in version, "wrong Lean release")
    rows = meta["modules"]
    targets = [n for n, row in rows.items() if row["retryGroup"] == args.group]
    require(len(targets) == meta["groups"][args.group] and targets, "target group mismatch")
    records = {}
    for name in ordered_closure(rows, targets):
        row, rel = rows[name], module_path(name)
        source = packet / "source" / rel.with_suffix(".lean")
        verified(source, row["sourceSHA256"])
        obj = objects / rel.with_suffix(".olean")
        require(not obj.exists(), "existing replay target")
        obj.parent.mkdir(parents=True, exist_ok=True)
        # The frozen Tau Ceti build used Lean's default implicit universes. Only
        # newly ported Tau Ceti modules used the stricter native retry options.
        opts = meta["liuOptions"] if row["provider"] == "liu" else []
        if row["provider"] == "tau-ceti" and row["retryGroup"] is not None:
            opts = ["-DautoImplicit=false", "-DmaxHeartbeats=4000000"]
        build, kernel = logs / (name + ".build.log"), logs / (name + ".replay.log")
        message = run([args.lean, "-j1", "-M10000", "--tstack=65536", *opts, "--root=" + str(packet / "source"),
                       "-o", obj, source], env, build)
        require("declaration uses `sorry`" not in message and "declaration uses 'sorry'" not in message, name)
        check_env = dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj))
        message = run([args.lean, "-j1", "-M10000", "--tstack=65536", CHECKER], check_env, kernel)
        require(message.strip() == "KERNEL_REPLAY " + name, "incomplete replay " + name)
        records[name] = {"sourceSHA256": sha(source), "oleanSHA256": sha(obj), "buildLogSHA256": sha(build),
                         "kernelReplayLogSHA256": sha(kernel)}
        write_json(out / "receipt.json", {"lean": version, "mathlib": actual_pin, "group": args.group,
                   "manifestSHA256": args.manifest_sha256, "targets": targets, "modules": records})
        print("KERNEL_REPLAY", name, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    make = commands.add_parser("pack")
    for arg in ("recovery", "retry", "out"):
        make.add_argument(arg, type=Path)
    check = commands.add_parser("rebuild")
    check.add_argument("packet", type=Path)
    check.add_argument("out", type=Path)
    check.add_argument("group", choices=["liu", "tau-algebra", "tau-arithmetic"])
    check.add_argument("manifest_sha256")
    check.add_argument("--lean", default="lean")
    args = parser.parse_args()
    (pack if args.command == "pack" else rebuild)(args)
