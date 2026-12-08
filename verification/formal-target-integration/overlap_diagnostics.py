"""Exact-source elaboration and candidate overlap exploration, never acceptance."""
from __future__ import annotations
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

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
    save(out / "context.json", {"commit":commit, "lean":version, "mathlib":mathlib, "sourcePins":fingerprints,
         "dependencyCache":"Mathlib cache; diagnostic only", "proofAcceptanceIssued":False})
    def compile_source(label, path, root, module):
        dest = objects / Path(*module.split(".")).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-j1", "-M5000", "--root=" + str(root), "-o", str(dest), str(path)]
        log = logs / (label + ".log")
        with log.open("wb") as stream:
            try:
                rc = subprocess.run(cmd, cwd=REPO, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=240).returncode
            except subprocess.TimeoutExpired:
                stream.write(b"\nDIAGNOSTIC TIMEOUT\n")
                rc = 124
        logdata = log.read_bytes()
        warnings = bool(re.search(rb"(?i)declaration uses .?sorry|sorryAx",logdata))
        emitted = dest.is_file()
        record = {"id":label, "module":module, "source":str(path.relative_to(REPO)) if path.is_relative_to(REPO) else str(path.relative_to(out)),
                  "sourceSha256":digest(path.read_bytes()), "exitCode":rc, "log":str(log.relative_to(out)),
                  "logSha256":digest(logdata), "objectSha256":digest(dest.read_bytes()) if emitted else None,
                  "status":"elaborated_diagnostic" if rc == 0 and emitted and not warnings else "unresolved",
                  "proofAccepted":False}
        if record["status"] != "elaborated_diagnostic" and emitted:
            # Retain, but remove failed object from subsequent Lean imports.
            quarantine = out / "quarantine" / dest.relative_to(objects)
            quarantine.parent.mkdir(parents=True, exist_ok=True)
            for member in dest.parent.glob(dest.name + "*"):
                member.rename(quarantine.parent / member.name)
        save(logs / (label + ".json"), record)
        print(label, record["status"], flush=True)
        return record
    def compile_target(name):
        return compile_source("target-" + name, HERE / "FormalTargets" / (name + ".lean"), HERE, "FormalTargets." + name)
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(compile_target, sorted(fingerprints)))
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
    def run_group(item):
        (a,b), rows = item
        label = "overlaps-" + a + "-" + b
        path = generated / (label.replace("-","_") + ".lean")
        lines = ["import FormalTargets."+a,"import FormalTargets."+b,
                 "set_option autoImplicit false","set_option maxHeartbeats 400000","namespace FormalTargetResearch"]
        for e in rows:
            e["sourceLine"] = len(lines)+1
            lines.append("theorem "+e["id"]+" : @"+e["left"]["name"]+" = @"+e["right"]["name"]+" := by rfl")
            lines.append("#print axioms "+e["id"])
        lines.append("end FormalTargetResearch")
        path.write_text("\n".join(lines)+"\n",encoding="utf-8")
        rec = compile_source(label,path,generated,path.stem)
        log = (out / rec["log"]).read_text(errors="replace")
        for e in rows:
            e["diagnostic"] = rec["log"]
            e["generatedSource"] = rec["source"]
            e["generatedSourceSha256"] = rec["sourceSha256"]
            e["status"] = "elaborated_diagnostic" if rec["status"] == "elaborated_diagnostic" else "unresolved"
            e["axiomOutput"] = [l for l in log.splitlines() if e["id"] in l and ("axioms" in l or "depends" in l)]
            if e["status"] == "unresolved":
                e["reason"] = "inspect exact compiler log and generated line; aggregate failure does not prove individual edge false"
        return rec
    with ThreadPoolExecutor(max_workers=2) as pool:
        results.extend(pool.map(run_group, sorted(groups.items())))
    explicit = [
        ("MordellOverlap",["EffectiveMordell"]),
        ("SkolemOverlap",["SkolemProblem","SkolemPositivity"]),
        ("ERHFieldOverlap",["ExtendedRiemannHypothesis","FieldTarget"]),
    ]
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
              "diagnostic":by_root[t["root"]]["log"],"reason":"exact target proof not accepted","proofAccepted":False} for t in targets]
    pending.extend(e for e in edges if e["status"]=="unresolved")
    pending.append({"id":"cross-target:second-pass","status":"open","reason":"repeat overlap and reverse-dependency review after every migration/proof wave","proofAccepted":False})
    save(out/"overlap-edges.json",edges)
    save(out/"second-pass-overlaps.json",{"entries":pending,"proofAcceptanceIssued":False,"mustRepeatAfterEveryWave":True})
    save(out/"summary.json",{"targetRoots":41,"targetClauses":110,"supplementaryTargets":1,
      "targetElaborated":sum(r["status"]=="elaborated_diagnostic" for r in by_root.values()),
      "candidateEdges":len(edges),"diagnosticEdgeSuccesses":sum(e["status"]=="elaborated_diagnostic" for e in edges),
      "results":results,"proofAcceptanceIssued":False,"independentReplayPerformed":False})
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
