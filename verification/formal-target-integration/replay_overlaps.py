"""Independently replay the exact objects from the completed overlap wave.

The original source and diagnostic artifact remain immutable. Reuse the
existing dense declaration auditor and ReplayOne.lean rather than inventing
a different proof checker. This is cache-backed, scoped overlap evidence;
it does not accept ERH, the 41 conjectures, or the full source campaign.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import traceback
import zipfile

import overlap_diagnostics as controls

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
SOURCE = "c73b7f8d2520c4b281b611db372820cf2081ca73"
RUN = 47994617119
ARTIFACT = 16139695214
ARTIFACT_SIZE = 5481249
ARTIFACT_SHA = "69bf0769561eec0d90a08204e882981c434bba12b26a071376fc04a5db329a65"
SHARDS = 4
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])

def member_name(name):
    p = PurePosixPath(name)
    need(bool(name) and p.as_posix() == name and not p.is_absolute() and
         ".." not in p.parts and "\\" not in name and "\x00" not in name,
         "Unsafe archive member: " + repr(name))
    return name

def inventory(z):
    files = {}
    for i in z.infolist():
        name = member_name(i.filename.rstrip("/") if i.is_dir() else i.filename)
        kind = stat.S_IFMT(i.external_attr >> 16)
        need(kind in ((0, stat.S_IFDIR) if i.is_dir() else (0, stat.S_IFREG)),
             "Nonregular archive member: " + name)
        if not i.is_dir():
            need(name not in files, "Duplicate member: " + name)
            files[name] = i
    return files

def verify_archive(zip_path, metadata, out):
    matches = [a for a in json.loads(metadata.read_text())["artifacts"] if a["id"] == ARTIFACT]
    need(len(matches) == 1, "Missing original overlap artifact")
    a = matches[0]
    need(a["name"] == "formal-target-overlaps-" + SOURCE + "-1"
         and a["size_in_bytes"] == ARTIFACT_SIZE and not a["expired"]
         and a["digest"] == "sha256:" + ARTIFACT_SHA
         and a["workflow_run"]["id"] == RUN and a["workflow_run"]["head_sha"] == SOURCE,
         "Original overlap archive metadata differs")
    need(zip_path.stat().st_size == ARTIFACT_SIZE and digest(zip_path) == ARTIFACT_SHA,
         "Original overlap archive bytes differ")
    with zipfile.ZipFile(zip_path) as z:
        names = inventory(z)
        context = json.loads(z.read("context.json"))
        summary = json.loads(z.read("summary.json"))
        edges = json.loads(z.read("overlap-edges.json"))
        pending = json.loads(z.read("second-pass-overlaps.json"))
        need(context["commit"] == SOURCE and context["proofAcceptanceIssued"] is False
             and summary["proofAcceptanceIssued"] is False and summary["independentReplayPerformed"] is False
             and summary["targetRoots"] == summary["targetElaborated"] == 41
             and summary["targetClauses"] == 110 and summary["supplementaryTargets"] == 1
             and summary["resourceGateStoppedAt"] is None and summary["notAttempted"] == 0
             and len(edges) == summary["candidateEdges"] == 262
             and len({e["id"] for e in edges}) == 262
             and all(e["proofAccepted"] is False for e in edges)
             and sum(e["status"] == "elaborated_diagnostic" for e in edges)
                 == summary["diagnosticEdgeSuccesses"] == 161
             and pending["proofAcceptanceIssued"] is False and pending["mustRepeatAfterEveryWave"] is True,
             "Original overlap diagnostic scope changed")
        fingerprints, _ = controls.verify()
        need(fingerprints == context["sourcePins"], "Formal target fingerprints differ")
        need(subprocess.check_output(["lean", "--version"], cwd=REPO, text=True).strip() == context["lean"]
             and git("-C", str(REPO / ".lake/packages/mathlib"), "rev-parse", "HEAD").decode().strip()
                 == context["mathlib"] == controls.MATHLIB, "Compiler or Mathlib revision differs")
        results = summary["results"]
        good = [r for r in results if r["status"] == "elaborated_diagnostic"]
        need(len(good) == 92 and len(results) == 117 and
             len({r["module"] for r in good}) == 92, "Diagnostic object coverage differs")
        roots = {}
        family = {}
        for rec in results:
            need(rec["proofAccepted"] is False, "Diagnostic record claims acceptance")
            path = member_name(rec["source"])
            log = member_name(rec["log"])
            need(sha(z.read(log)) == rec["logSha256"], "Original diagnostic log differs: " + log)
            if path.startswith("generated/"):
                data = z.read(path)
            else:
                data = (REPO / path).read_bytes()
                need(data == git("show", SOURCE + ":" + path),
                     "Tracked diagnostic source changed since original wave: " + path)
            need(sha(data) == rec["sourceSha256"], "Source hash differs: " + path)
            if rec["status"] != "elaborated_diagnostic":
                continue
            module = rec["module"]
            need(MODULE.fullmatch(module) is not None and rec["exitCode"] == 0
                 and rec["failureClass"] is None, "Malformed successful record")
            stem = "objects/" + module.replace(".", "/")
            main = stem + ".olean"
            need(sha(z.read(main)) == rec["objectSha256"], "Original proof object differs: " + module)
            roots[module] = {"source": path, "sourceSha256": rec["sourceSha256"],
                             "diagnosticLog": log, "diagnosticLogSha256": rec["logSha256"],
                             "object": main, "objectSha256": rec["objectSha256"]}
            for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
                name = stem + suffix
                if name not in names:
                    continue
                need(name not in family, "Duplicate owner for object member: " + name)
                data = z.read(name)
                family[name] = {"module": module, "bytes": len(data), "sha256": sha(data)}
        need(set(family) == {n for n in names if n.startswith("objects/")},
             "Extra or missing original diagnostic object members")
        for name in sorted(family):
            target = out / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(z.read(name))
        for name in ("context.json", "summary.json", "overlap-edges.json", "second-pass-overlaps.json"):
            (out / name).write_bytes(z.read(name))
        for name in sorted(n for n in names if n.startswith("generated/")):
            target = out / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(z.read(name))
        return roots, family, context

def execute(args, env, log, cwd=REPO, timeout=900):
    with log.open("wb") as stream:
        try:
            process = subprocess.run([str(a) for a in args], cwd=cwd, env=env,
                                     stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
            rc = process.returncode
        except subprocess.TimeoutExpired:
            stream.write(b"\nINDEPENDENT_REPLAY_TIMEOUT\n")
            rc = 124
    result = {"exitCode": rc, "log": log.name, "logSha256": digest(log)}
    print(log.name, "exit", rc, flush=True)
    return result

def verify_family(out, family, module=None):
    for p, rec in family.items():
        if module is not None and rec["module"] != module:
            continue
        f = out / p
        need(f.is_file() and not f.is_symlink() and f.stat().st_size == rec["bytes"]
             and digest(f) == rec["sha256"], "Original object changed: " + p)

def run(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    status = {"schema": "erh-overlap-independent-replay-v1",
              "sourceCommit": SOURCE, "controlCommit": git("rev-parse", "HEAD").decode().strip(),
              "originalRun": RUN, "originalArtifact": ARTIFACT, "originalArtifactSha256": ARTIFACT_SHA,
              "shard": args.shard, "shards": SHARDS, "replays": {},
              "scope": "Exact prior overlap objects; pinned Mathlib diagnostic cache; not whole-project acceptance",
              "proofAcceptanceIssued": False, "allSelectedObjectsReplayed": False,
              "denseDeclarationAuditPassed": False, "fullERHAccepted": False}
    try:
        roots, family, context = verify_archive(args.artifact, args.metadata, out)
        selected = sorted(roots)[args.shard::SHARDS]
        need(len(selected) == 23, "Unexpected shard coverage")
        status["selectedModules"] = selected
        status["rootInventory"] = {m: roots[m] for m in selected}
        status["objectFamilies"] = {p: v for p, v in family.items() if v["module"] in selected}
        save(out / "status.json", status)
        search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                         cwd=REPO, text=True).strip()
        env = dict(os.environ, LEAN_PATH=str(out / "objects") + os.pathsep + str(out) + os.pathsep + search,
                   LEAN_NUM_THREADS="1")
        auditor = REPO / "verification/full-rebuild/FullRebuildAudit.lean"
        replay = REPO / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
        # Use the exact unchanged, previously exercised independent controls.
        need(auditor.is_file() and replay.is_file(), "Missing original replay/audit controls")
        status["auditorSourceSha256"] = digest(auditor)
        status["replaySourceSha256"] = digest(replay)
        def flags():
            snap = controls.resource_snapshot(out)
            need(snap["leanBudgetMiB"] >= controls.MIN_LEAN_MIB and snap["freeDiskMiB"] >= 2048,
                 "Measured resource gate closed")
            return ["lean", "-j1", "-M" + str(min(12000, snap["leanBudgetMiB"])), "--tstack=65536"]
        # Independent replay must use each actual object, never an import-only aggregate.
        for i, module in enumerate(selected):
            verify_family(out, family, module)
            rec = execute([*flags(), replay], dict(env, ERH_BATCH_MODULE=module,
                           ERH_BATCH_OLEAN=str(out / roots[module]["object"])), out / f"replay-{i:02d}.log")
            rec["exactMarker"] = (out / rec["log"]).read_text(errors="replace").splitlines().count(
                    f"KERNEL_REPLAY {module}") == 1
            rec["passed"] = rec["exitCode"] == 0 and rec["exactMarker"]
            verify_family(out, family, module)
            status["replays"][module] = rec
            save(out / "status.json", status)
        status["allSelectedObjectsReplayed"] = set(status["replays"]) == set(selected) and all(
                    r["passed"] for r in status["replays"].values())
        # Audit every declaration owned by the selected actual modules,
        # including unused private declarations, and their transitive bodies.
        audit_compile = execute([*flags(), "--root=" + str(auditor.parent),
                          "-o", out / "FullRebuildAudit.olean", auditor], env, out / "auditor-build.log")
        status["auditorCompilation"] = audit_compile
        if audit_compile["exitCode"] == 0:
            rootfile = out / "root-modules.txt"
            rootfile.write_text("\n".join(selected) + "\n")
            report = out / "declaration-audit.json"
            caller = out / "AuditExactOverlapObjects.lean"
            caller.write_text("\n".join("import " + n for n in selected) +
                              "\nimport FullRebuildAudit\n\n#full_rebuild_audit " +
                              json.dumps(str(report)) + "\n")
            rec = execute([*flags(), caller], dict(env, ERH_ROOT_MODULES_FILE=str(rootfile)),
                          out / "declaration-audit.log", timeout=1200)
            status["declarationAuditExecution"] = rec
            if report.is_file():
                audit = json.loads(report.read_text())
                status["declarationAuditSha256"] = digest(report)
                status["denseDeclarationAuditPassed"] = (
                    rec["exitCode"] == 0 and audit["accepted"] is True
                    and audit["rootModules"] == selected
                    and audit["allTransitivePrivateBodiesLoaded"] is True
                    and set(audit["actualAxioms"]) <= ALLOWED
                    and audit["additionalAxioms"] == []
                    and bool(audit["rootDeclarations"]))
        verify_family(out, family)
        status["allOriginalObjectBytesUnchanged"] = True
        status["scopedReplayAndAuditPassed"] = (status["allSelectedObjectsReplayed"]
                                                 and status["denseDeclarationAuditPassed"])
    except BaseException:
        (out / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
    finally:
        save(out / "status.json", status)
    need(status["scopedReplayAndAuditPassed"], "At least one exact replay or dense audit failed")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--artifact", type=Path, required=True)
    p.add_argument("--metadata", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--shard", type=int, choices=range(SHARDS), required=True)
    run(p.parse_args())
