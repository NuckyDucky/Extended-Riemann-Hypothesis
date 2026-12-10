"""Index the frozen Liu recovery, or materialize any compiled import closure by SHA-256."""
import argparse
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parents[1] / "evidence/liu-step5-20261210"
PORT_ROOTS = [
    "New.Analytic.Defs",
    "TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt",
    "TauCeti.NumberTheory.Chebotarev.Crossing.CrossingConstant",
]
FRONTIERS = [
    "TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.NormCoeff",
    "New.Analytic.FarCutoff", "New.Analytic.Endgame", "New.Reduction.SplitPrimeCount",
    "New.Reduction.MainInequality", "New.Reduction.OneSidedBound",
]
RELEASE = "liu-native-recovery-20261210-011435-20261210-033403"
ARCHIVE_SHA = "3bec6edbf9e66e6a8b0d2b9b0edecc6a05bdba980fd60a64526d922f853377d6"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verified(path, digest):
    require(sha(path) == digest, f"hash mismatch: {path}")


def module_path(name):
    return Path(*name.split("."))


def ordered_closure(graph, targets):
    ordered, active, done = [], set(), set()

    def visit(name):
        if name in done:
            return
        require(name not in active, f"import cycle: {name}")
        active.add(name)
        for child in sorted(graph[name]["deps"]):
            visit(child)
        active.remove(name)
        done.add(name)
        ordered.append(name)

    for name in targets:
        visit(name)
    return ordered


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")


def index(recovery, destination):
    graph = read(recovery / "graph.json")["modules"]
    records = read(recovery / "progress.json")["records"]
    summary = read(recovery / "summary.json")
    audits = read(recovery / "root-audits.json")
    require(graph.keys() == records.keys(), "incomplete progress")
    counts = Counter(v["status"] for v in records.values())
    require(counts == summary["counts"] and sum(counts.values()) == summary["sourceModuleCount"],
            "summary and records disagree")
    rows, selected_replays = [], 0
    for name, rec in sorted(records.items()):
        if rec["status"] != "compiled":
            continue
        node, rel = graph[name], module_path(name)
        source = recovery / "source" / rel.with_suffix(".lean")
        verified(source, rec["sourceSHA256"])
        require(rec["sourceSHA256"] == node["sourceSHA256"], f"graph/source mismatch: {name}")
        require(rec["environment"] == summary["environmentFingerprint"], f"different environment: {name}")
        base = recovery / "objects" / rel.parent
        for part, digest in rec["objects"].items():
            verified(base / part, digest)
        olean = rel.name + ".olean"
        require(olean in rec["objects"], f"missing main object: {name}")
        patch_sha = ""
        if rec.get("repairedSource"):
            patch = recovery / "repairs" / rel.with_suffix(".json")
            repair = read(patch)
            require(repair["originalSHA256"] == node["originalSourceSHA256"]
                    and repair["candidateSHA256"] == rec["sourceSHA256"]
                    and repair["originalGitBlob"] == node["gitBlob"], f"repair provenance: {name}")
            log = recovery / rec["repairReplayLog"].replace("\\", "/")
            verified(log, rec["repairReplayLogSHA256"])
            require(rec["repairKernelReplay"] and log.read_text(encoding="utf-8").strip() == "KERNEL_REPLAY " + name,
                    f"repair replay: {name}")
            selected_replays += 1
            patch_sha = sha(recovery / "repairs" / rel.with_suffix(".diff"))
        rows.append([name, node["provider"], node["path"], node.get("gitBlob") or "", node["originalSourceSHA256"],
                     rec["sourceSHA256"], patch_sha, " ".join(sorted(node["deps"])), rec["objects"][olean]])
    require(selected_replays == summary["repairedKernelReplayed"] == summary["repairedCompiled"],
            "repair census mismatch")
    for name, audit in audits.items():
        if audit["namedAxiomAuditPassed"] or audit["independentReplayPassed"]:
            require(audit["namedAxiomAuditPassed"] and audit["independentReplayPassed"], name)
            slug = name.replace(".", "_")
            for suffix, key in [("-axioms.log", "axiomLogSHA256"), (".ndjson", "exportSHA256"),
                                ("-replay.log", "replayLogSHA256")]:
                verified(recovery / "audits" / (slug + suffix), audit[key])
            require(set(audit["actualAxioms"]) == set(audit["names"]) and
                    all(set(ax) <= {"propext", "Classical.choice", "Quot.sound"}
                        for ax in audit["actualAxioms"].values()), name)
    destination.mkdir(parents=True, exist_ok=True)
    columns = ["module", "provider", "upstream_path", "upstream_git_blob", "original_source_sha256",
               "effective_source_sha256", "replayed_repair_diff_sha256", "imports", "windows_olean_sha256"]
    with (destination / "compiled.tsv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(columns)
        writer.writerows(rows)
    selected = ordered_closure(graph, PORT_ROOTS)
    require(all(records[x]["status"] == "compiled" for x in selected), "blocked selected import")
    frontiers = {}
    for name in FRONTIERS:
        closure = ordered_closure(graph, [name])
        failed = [x for x in closure if records[x]["status"] == "compile-failed"]
        frontiers[name] = {"modules": len(closure), "observedCompileFailures": len(failed)}
        if len(failed) < 10:
            frontiers[name]["failedModules"] = failed
    write_json(destination / "intake.json", {
        "releaseTag": RELEASE, "archiveSHA256": ARCHIVE_SHA, "upstreamPin": summary["upstreamPin"],
        "tauCetiPin": summary["tauCetiPin"], "integrationPin": summary["integrationPin"],
        "environmentSHA256": sha(recovery / "environment.json"),
        "graphSHA256": sha(recovery / "graph.json"), "progressSHA256": sha(recovery / "progress.json"),
        "counts": dict(sorted(counts.items())), "providers": summary["providers"],
        "repairedCompiledAndReplayed": selected_replays, "batchAccepted": summary["accepted"],
        "rootAudits": audits, "frontiers": frontiers, "selectedSources": [
            {"module": x, "sourceSHA256": graph[x]["sourceSHA256"],
             "bytes": (recovery / "source" / module_path(x).with_suffix(".lean")).stat().st_size}
            for x in selected],
    })
    print(f"Verified {len(rows)} source and object sets, {selected_replays} repair replays, "
          f"{len(selected)} selected sources.")


def extract(recovery, targets, destination):
    with (EVIDENCE / "compiled.tsv").open(encoding="utf-8", newline="") as stream:
        rows = {r["module"]: r for r in csv.DictReader(stream, delimiter="\t")}
    graph = {k: {"deps": r["imports"].split()} for k, r in rows.items()}
    require(all(x in graph for x in targets), "requested root was not compiled in the native intake")
    ordered = ordered_closure(graph, targets)
    for name in ordered:
        src = module_path(name).with_suffix(".lean")
        p = recovery / "source" / src
        verified(p, rows[name]["effective_source_sha256"])
        out = destination / src
        if out.exists():
            verified(out, rows[name]["effective_source_sha256"])
        else:
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(p.read_bytes())
    print("\n".join(ordered))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    command = parser.add_subparsers(dest="command", required=True)
    scan = command.add_parser("index")
    scan.add_argument("recovery", type=Path)
    scan.add_argument("destination", type=Path)
    materialize = command.add_parser("extract")
    materialize.add_argument("recovery", type=Path)
    materialize.add_argument("destination", type=Path)
    materialize.add_argument("modules", nargs="+")
    args = parser.parse_args()
    if args.command == "index":
        index(args.recovery, args.destination)
    else:
        extract(args.recovery, args.modules, args.destination)
