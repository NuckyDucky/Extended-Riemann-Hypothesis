"""Exact-source elaboration and candidate overlap exploration, never acceptance."""
from __future__ import annotations
import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil
import signal
import time

import census
import intake

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PINS = json.loads((HERE / "module-pins.json").read_text())
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LEAN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def verify():
    inputs = json.loads((HERE / "inputs.json").read_text())
    inventory = (HERE / "target_inventory.md").read_bytes()
    require(digest(inventory) == inputs["inventory"]["sha256"], "Exact inventory changed")
    require(PINS["sourceArchiveSha256"] == inputs["sourceArchive"]["sha256"], "Original archive pin changed")
    require(PINS["step1PackageSha256"] == inputs["step1Package"]["sha256"], "Package pin changed")
    targets = census.read_targets(inventory.decode("utf-8"))
    files = PINS["modules"]
    require(len(files) == 41 and set(files) == {row["root"] for row in targets}, "Missing exact target")
    require({p.stem for p in (HERE / "FormalTargets").glob("*.lean")} == set(files), "Unexpected source module set")
    result = {}
    for name, pin in files.items():
        path = HERE / "FormalTargets" / (name + ".lean")
        data = path.read_bytes()
        require(blob(data) == pin, "Target source identity differs: " + name)
        require(not intake.PLACEHOLDER.search(data), "Supplied placeholder present: " + name)
        result[name] = {"gitBlob": pin, "sha256": digest(data), "bytes": len(data)}
    field = PINS["fieldTarget"]
    require(blob((REPO / field["path"]).read_bytes()) == field["gitBlob"], "FieldTarget source owner changed")
    return result, targets

# Full Mathlib imports consume substantial memory. Measure the actual machine
# and its cgroup before *each* invocation. Never run two such processes on
# one runner; independent jobs may run on different machines.
MIN_LEAN_MIB = 8192
MIN_RESERVE_MIB = 2048
CANARIES = ("ExtendedRiemannHypothesis", "SharpMordellConjecture")
TIMEOUT_SECONDS = 600

def memory_budget(available_mib):
    reserve = max(MIN_RESERVE_MIB, available_mib // 5)
    return max(0, available_mib - reserve)

def cgroup_paths():
    base = Path("/sys/fs/cgroup")
    try:
        entries = Path("/proc/self/cgroup").read_text().splitlines()
        rel = next((line.split(":", 2)[2] for line in entries if line.startswith("0::")), "/")
        leaf = base / rel.lstrip("/")
        paths = [leaf, *leaf.parents]
        return [p for p in paths if p == base or p.is_relative_to(base)]
    except OSError:
        return [base]

def resource_snapshot(out):
    mem = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, value = line.split(":", 1)
        if key in {"MemTotal", "MemAvailable"}:
            mem[key] = int(value.split()[0]) // 1024
    available = mem["MemAvailable"]
    constraints = []
    oom_kills = {}
    for path in cgroup_paths():
        try:
            cap = (path / "memory.max").read_text().strip()
            current = int((path / "memory.current").read_text().strip())
            if cap != "max":
                remaining = max(0, (int(cap) - current) // (1024 * 1024))
                available = min(available, remaining)
                constraints.append({"path":str(path), "remainingMiB":remaining})
            events = dict(line.split() for line in (path / "memory.events").read_text().splitlines())
            oom_kills[str(path)] = int(events.get("oom_kill", 0))
        except (OSError, ValueError):
            continue
    # Also honor the common cgroup v1 limit when present.
    v1 = Path("/sys/fs/cgroup/memory")
    try:
        cap = int((v1 / "memory.limit_in_bytes").read_text().strip())
        current = int((v1 / "memory.usage_in_bytes").read_text().strip())
        remaining = max(0, (cap - current) // (1024 * 1024))
        available = min(available, remaining)
        constraints.append({"path":str(v1), "remainingMiB":remaining})
    except (OSError, ValueError):
        pass
    return {"hostTotalMiB":mem["MemTotal"], "hostAvailableMiB":mem["MemAvailable"],
            "cgroupConstraints":constraints, "effectiveAvailableMiB":available,
            "leanBudgetMiB":memory_budget(available),
            "oomKills":oom_kills, "cpuCount":os.cpu_count(),
            "freeDiskMiB":shutil.disk_usage(out).free // (1024 * 1024)}

def classify_failure(rc, log, emitted, warnings, before, after):
    if any(n > before.get("oomKills", {}).get(path, n)
           for path, n in after.get("oomKills", {}).items()):
        return "resource_oom"
    if re.search(rb"lean::memory_exception|excessive memory consumption|out of memory|std::bad_alloc|cannot allocate memory", log, re.I):
        return "resource_memory"
    if rc in (-9, 137):
        return "compiler_killed"
    if rc == 124:
        return "timeout"
    if rc is not None and (rc < 0 or rc >= 128):
        return "compiler_crash"
    if rc != 0:
        return "lean_error"
    if not emitted:
        return "missing_object"
    if warnings:
        return "untrusted_declaration"
    return None

class ResourceGate:
    def __init__(self):
        self.blocked = None

    def block(self, label, reason):
        if self.blocked is None:
            self.blocked = {"id":label, "reason":reason}

    def observe(self, label, failure, canary=False):
        # Source/type errors are independent. Resource failures or crashes
        # invalidate the machine configuration for all subsequent attempts.
        if failure in {"resource_memory","resource_oom","compiler_killed","compiler_crash"} or (canary and failure == "timeout"):
            self.block(label, failure)

def run(out):
    fingerprints, targets = verify()
    out.mkdir(parents=True, exist_ok=False)
    objects = out / "objects"
    objects.mkdir()
    logs = out / "logs"
    logs.mkdir()
    generated = out / "generated"
    generated.mkdir()
    version = subprocess.check_output(["lean", "--version"], cwd=REPO, text=True).strip()
    require("version 4.35.0," in version and LEAN in version, "Compiler identity mismatch")
    mathlib = subprocess.check_output(["git", "-C", str(REPO / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True).strip()
    require(mathlib == MATHLIB, "Mathlib identity mismatch")
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=REPO, text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(objects) + os.pathsep + search)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()
    gate = ResourceGate()
    initial_resources = resource_snapshot(out)
    save(out / "context.json", {"commit":commit, "lean":version, "mathlib":mathlib, "sourcePins":fingerprints,
         "dependencyCache":"Mathlib cache; diagnostic only", "proofAcceptanceIssued":False,
         "resourcePolicy":{"oneLeanProcessPerRunner":True,"minimumLeanMiB":MIN_LEAN_MIB,
                           "reserveMiB":MIN_RESERVE_MIB,"timeoutSeconds":TIMEOUT_SECONDS,
                           "canaryOrder":list(CANARIES),"initial":initial_resources}})
    print("RESOURCE PREFLIGHT",json.dumps(initial_resources),flush=True)
    def compile_source(label, path, root, module, canary=False):
        dest = objects / Path(*module.split(".")).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (label + ".log")
        timing = logs / (label + ".resources.txt")
        before = resource_snapshot(out)
        if gate.blocked is None and before["leanBudgetMiB"] < MIN_LEAN_MIB:
            gate.block(label, "insufficient_measured_memory")
        if gate.blocked is None and before["freeDiskMiB"] < 2048:
            gate.block(label, "insufficient_disk_space")
        rc = None
        peak_rss_kib = None
        elapsed = None
        if gate.blocked is not None:
            log.write_text("NOT ATTEMPTED: resource gate closed by " + json.dumps(gate.blocked) + "\n", encoding="utf-8")
            failure = "blocked_by_resource_gate"
            after = before
        else:
            budget = before["leanBudgetMiB"]
            cmd = ["/usr/bin/time", "-v", "-o", str(timing), "lean", "-j1",
                   "-M" + str(budget), "--root=" + str(root), "-o", str(dest), str(path)]
            print(label, "starting", "Lean memory MiB", budget, "available MiB", before["effectiveAvailableMiB"], flush=True)
            started = time.monotonic()
            with log.open("wb") as stream:
                try:
                    with subprocess.Popen(cmd, cwd=REPO, env=env, stdout=stream,
                                          stderr=subprocess.STDOUT, start_new_session=True) as proc:
                        try:
                            rc = proc.wait(timeout=TIMEOUT_SECONDS)
                        except subprocess.TimeoutExpired:
                            try:
                                os.killpg(proc.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            proc.wait()
                            stream.write(b"\nDIAGNOSTIC TIMEOUT; process group terminated\n")
                            rc = 124
                except OSError as error:
                    stream.write(("\nCOMPILER LAUNCH ERROR: " + str(error) + "\n").encode())
                    rc = 126
            elapsed = round(time.monotonic()-started, 3)
            after = resource_snapshot(out)
            if timing.is_file():
                match = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", timing.read_text(errors="replace"))
                if match:
                    peak_rss_kib = int(match.group(1))
            logdata = log.read_bytes()
            warnings = bool(re.search(rb"(?i)declaration uses .?sorry|sorryAx",logdata))
            failure = classify_failure(rc, logdata, dest.is_file(), warnings, before, after)
            if rc == 126:
                failure = "compiler_crash"
            gate.observe(label, failure, canary)
        logdata = log.read_bytes()
        emitted = dest.is_file()
        record = {"id":label, "module":module, "source":str(path.relative_to(REPO)) if path.is_relative_to(REPO) else str(path.relative_to(out)),
                  "sourceSha256":digest(path.read_bytes()), "exitCode":rc, "log":str(log.relative_to(out)),
                  "logSha256":digest(logdata), "objectSha256":digest(dest.read_bytes()) if emitted else None,
                  "status":"elaborated_diagnostic" if failure is None and emitted and rc == 0 else "unresolved",
                  "failureClass":failure, "attempted":rc is not None, "canary":canary,
                  "resourceBefore":before, "resourceAfter":after, "peakRSSKiB":peak_rss_kib,
                  "elapsedSeconds":elapsed, "resourceLog":str(timing.relative_to(out)) if timing.is_file() else None,
                  "resourceGate":gate.blocked, "proofAccepted":False}
        if record["status"] != "elaborated_diagnostic" and emitted:
            # Retain, but remove failed object from subsequent Lean imports.
            quarantine = out / "quarantine" / dest.relative_to(objects)
            quarantine.parent.mkdir(parents=True, exist_ok=True)
            for member in dest.parent.glob(dest.name + "*"):
                member.rename(quarantine.parent / member.name)
        save(logs / (label + ".json"), record)
        print(label, record["status"], "failure", failure, "peak RSS KiB", peak_rss_kib, flush=True)
        if failure is not None and failure != "blocked_by_resource_gate":
            print(logdata.decode("utf-8", errors="replace")[:4000], flush=True)
        if gate.blocked:
            save(out / "resource-stop.json", gate.blocked)
        return record
    def compile_target(name):
        return compile_source("target-" + name, HERE / "FormalTargets" / (name + ".lean"), HERE, "FormalTargets." + name,
                              canary=name in CANARIES)
    order = list(CANARIES) + sorted(set(fingerprints)-set(CANARIES))
    results = [compile_target(name) for name in order]
    by_root = {r["module"].split(".")[-1]:r for r in results}
    field = PINS["fieldTarget"]
    field_path = REPO / field["path"]
    results.append(compile_source("existing-FieldTarget", field_path, field_path.parent, "FieldTarget"))
    # A lexical qualified-name suffix is discovery only. Test exact equality
    # with rfl on each repeated definition family, using a canonical anchor.
    families = defaultdict(list)
    for root in sorted(fingerprints):
        path = HERE / "FormalTargets" / (root + ".lean")
        _, decls = census.lexical(path.read_text(encoding="utf-8"))
        for d in decls:
            name = d["lexicalQualifiedHint"]
            if d["kind"] not in {"def","abbrev"} or not name.startswith(root + "."):
                continue
            suffix = name[len(root)+1:]
            if suffix == "Statement" or not re.fullmatch(r"[\w.']+", name):
                continue
            families[(d["kind"],suffix)].append({"root":root,"name":name,"line":d["line"],"gitBlob":fingerprints[root]["gitBlob"]})
    edges = []
    groups = defaultdict(list)
    for key, members in sorted(families.items()):
        members = sorted(members,key=lambda x:(x["root"],x["name"],x["line"]))
        if len({m["root"] for m in members}) < 2:
            continue
        # Duplicate names within a module are not safe qualified-name hints.
        counts = {m["name"]:sum(n["name"] == m["name"] for n in members) for m in members}
        anchor = members[0]
        for other in members[1:]:
            if anchor["root"] == other["root"]:
                continue
            ident = "overlap_" + digest((anchor["name"]+"\0"+other["name"]).encode())[:20]
            edge = {"id":ident,"kind":"definitional_equality_probe","left":anchor,"right":other,
                    "status":"unresolved","proofAccepted":False}
            edges.append(edge)
            if counts[anchor["name"]] != 1 or counts[other["name"]] != 1:
                edge["reason"] = "ambiguous lexical qualified name"
            elif any(by_root[r]["status"] != "elaborated_diagnostic" for r in (anchor["root"],other["root"])):
                edge["reason"] = "target elaboration dependency unresolved"
            else:
                groups[(anchor["root"],other["root"])].append(edge)
    # Keep independent edge commands, even when other edges in the same
    # generated file fail. A failed aggregate cannot issue proof acceptance.
    def axiom_report(log, name):
        rows = [l for l in log.splitlines()
                if l.startswith("'FormalTargetResearch."+name+"'")]
        if len(rows) != 1:
            return False, rows
        line = rows[0]
        if line.endswith("does not depend on any axioms"):
            return True, rows
        match = re.search(r"depends on axioms: \[(.*)\]$", line)
        return bool(match and set(match.group(1).split(", ")) <=
                    {"propext","Classical.choice","Quot.sound"}), rows

    def run_group(item):
        (a,b), rows = item
        base_label = "overlaps-" + a + "-" + b
        def attempt(selected, suffix):
            label = base_label + suffix
            path = generated / (label.replace("-","_") + ".lean")
            lines = ["import FormalTargets."+a,"import FormalTargets."+b,
                     "set_option autoImplicit false","set_option maxHeartbeats 400000","namespace FormalTargetResearch"]
            for e in selected:
                e["sourceLine"] = len(lines)+1
                lines.append("theorem "+e["id"]+" : @"+e["left"]["name"]+" = @"+e["right"]["name"]+" := by rfl")
                lines.append("#print axioms "+e["id"])
            lines.append("end FormalTargetResearch")
            path.write_text("\n".join(lines)+"\n",encoding="utf-8")
            rec = compile_source(label,path,generated,path.stem)
            log = (out / rec["log"]).read_text(errors="replace")
            errors = {int(x) for x in re.findall(r"\.lean:(\d+):\d+: error:",log)}
            clean_candidates = []
            for e in selected:
                axiom_ok, reports = axiom_report(log,e["id"])
                line = e["sourceLine"]
                no_local_error = not ({line,line+1} & errors)
                e.setdefault("attemptHistory",[]).append({"source":rec["source"],
                   "sourceSha256":rec["sourceSha256"],"line":line,"diagnostic":rec["log"],
                   "logSha256":rec["logSha256"],"groupStatus":rec["status"],
                   "axiomOutput":reports,"declarationLineError":not no_local_error})
                e.update(diagnostic=rec["log"],generatedSource=rec["source"],
                    generatedSourceSha256=rec["sourceSha256"],axiomOutput=reports,
                    status="elaborated_diagnostic" if rec["status"]=="elaborated_diagnostic" and axiom_ok else "unresolved")
                if e["status"]=="elaborated_diagnostic":
                    e.pop("reason",None)
                elif rec["failureClass"]=="lean_error" and axiom_ok and no_local_error and errors and min(errors)>5:
                    e["reason"]="clean individual report in failed group; isolated recheck required"
                    clean_candidates.append(e)
                else:
                    e["reason"]="inspect exact declaration diagnostics; no mathematical rejection inferred"
            return rec,clean_candidates
        rec, candidates = attempt(rows,"")
        if candidates and gate.blocked is None:
            retry,_ = attempt(candidates,"-isolated")
            isolated_results.append(retry)
        return rec
    isolated_results = []
    results.extend(run_group(item) for item in sorted(groups.items()))
    results.extend(isolated_results)
    explicit = [
        ("MordellOverlap",["EffectiveMordell"]),
        ("SkolemOverlap",["SkolemProblem","SkolemPositivity"]),
        ("ERHFieldOverlap",["ExtendedRiemannHypothesis","FieldTarget"]),
    ]
    explicit += [["Tower_AbcInequalityRationals",["AbcInequalityFields","AbcInequalityRationals"]],["Tower_ClassGroupsAndFields",["AbcInequalityFields","ClassGroupsAndFields"]],["Tower_ErdosSzemeredi",["AbcInequalityFields","ErdosSzemeredi"]],["Tower_SkolemProblem",["AbcInequalityFields","SkolemProblem"]],["Tower_SzpiroConjecture",["AbcInequalityFields","SzpiroConjecture"]],["Tower_SzpiroConjectureSharp",["AbcInequalityFields","SzpiroConjectureSharp"]],["Tower_VojtaConjecture",["AbcInequalityFields","VojtaConjecture"]],["Curve_EffectiveMordell",["BogomolovMiyaokaYau","EffectiveMordell"]],["Curve_EffectiveShafarevich",["BogomolovMiyaokaYau","EffectiveShafarevich"]],["Curve_SharpMordellConjecture",["BogomolovMiyaokaYau","SharpMordellConjecture"]],["Curve_UniformMordellCount",["BogomolovMiyaokaYau","UniformMordellCount"]],["Curve_UniformMordellCountSharp",["BogomolovMiyaokaYau","UniformMordellCountSharp"]],["UniformMordellTransfer",["UniformMordellCount","UniformMordellCountSharp"]],["AbelianHeightTransfer",["HeightConjecture","LangSilvermanConjecture"]],["FaltingsAbelianTransfer",["EffectiveFaltings","EffectiveFaltingsCosets"]],["ProjectiveVarietyTransfer",["BombieriLangConjecture","BombieriLangHypersurface"]],["ShimuraDatumTransfer",["ZilberPinkConjecture","ZilberPinkHeights"]],["KodairaTransfer",["SzpiroConjecture","SzpiroConjectureSharp"]]]
    for module,deps in explicit:
        path=HERE/"Exploratory"/(module+".lean")
        dependencies=[by_root[d] if d!="FieldTarget" else next(r for r in results if r["id"]=="existing-FieldTarget") for d in deps]
        edge={"id":"explicit:"+module,"kind":"conditional_implication_or_equivalence","dependencies":deps,
              "source":str(path.relative_to(REPO)),"sourceSha256":digest(path.read_bytes()),"proofAccepted":False}
        if all(d["status"]=="elaborated_diagnostic" for d in dependencies):
            rec=compile_source("explicit-"+module,path,HERE,"Exploratory."+module)
            results.append(rec)
            edge.update(status=rec["status"],diagnostic=rec["log"])
        else:
            edge.update(status="unresolved",reason="required module did not elaborate")
        edges.append(edge)
    pending=[{"id":"target:"+t["targetId"],"targetId":t["targetId"],"status":"open",
              "source":fingerprints[t["root"]],"elaboration":by_root[t["root"]]["status"],
              "diagnostic":by_root[t["root"]]["log"],"failureClass":by_root[t["root"]]["failureClass"],
              "attempted":by_root[t["root"]]["attempted"],"reason":"exact target proof not accepted","proofAccepted":False} for t in targets]
    pending.extend(e for e in edges if e["status"]=="unresolved")
    pending.append({"id":"cross-target:second-pass","status":"open","reason":"repeat overlap and reverse-dependency review after every migration/proof wave","proofAccepted":False})
    save(out/"overlap-edges.json",edges)
    save(out/"second-pass-overlaps.json",{"entries":pending,"proofAcceptanceIssued":False,"mustRepeatAfterEveryWave":True})
    save(out/"summary.json",{"targetRoots":41,"targetClauses":110,"supplementaryTargets":1,
      "targetElaborated":sum(r["status"]=="elaborated_diagnostic" for r in by_root.values()),
      "candidateEdges":len(edges),"diagnosticEdgeSuccesses":sum(e["status"]=="elaborated_diagnostic" for e in edges),
      "results":results,"resourceGateStoppedAt":gate.blocked,
      "notAttempted":sum(not r["attempted"] for r in results),
      "proofAcceptanceIssued":False,"independentReplayPerformed":False})
    require(gate.blocked is None, "Resource gate stopped the wave; see resource-stop.json and raw diagnostics")
    require(all(r["status"]=="elaborated_diagnostic" for r in by_root.values()),"One or more exact specifications failed to elaborate; see retained logs")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify-only",action="store_true")
    p.add_argument("--out",type=Path)
    args=p.parse_args()
    if args.verify_only:
        verify()
        print("EXACT_SOURCE_MODULES_VERIFIED 41; no proof acceptance")
    else:
        require(args.out is not None,"--out required")
        run(args.out.resolve())
