#!/usr/bin/env python3
"""Full tracked-source census; lexical candidates are NOT Lean proof certificates."""
import argparse
import hashlib
import json
import pathlib
import re
import subprocess

p = argparse.ArgumentParser()
p.add_argument("--out", type=pathlib.Path, required=True)
args = p.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=True)
paths = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")
paths = [pathlib.Path(x) for x in paths if x]
head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
decl = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*(theorem|lemma|def|abbrev|structure|class|instance|axiom|opaque)\s+([^\s({:[=]+)")
audit = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
replay = re.compile(r"(?m)^.*?\bKERNEL_REPLAY\s+([A-Za-z0-9_.]+)\s*$")
groups = {
    "anchor": r"AllFieldGaussianAreaBudget|supplied_erh_of_all_field_gaussian_areas|ExtendedRiemannHypothesis\.Statement",
    "finite_window": r"GaussianAreaBudget|windowPositiveArea|Gaussian.*[Ww]indow|[Cc]ofinal.*[Aa]rea",
    "centered_prefix": r"allFieldGaussianCoeff|centeredDedekindPrimeScore|signedPrefix|centeredSplitPrimeCellScore|fieldGreenRank",
    "field_arithmetic": r"numberFieldMangoldt|residueDegreeMass|rationalPrimeSplitsCompletely|[Ff]robenius|[Gg]alois",
    "historical_routes": r"[Rr]ank[Ww]ait|ranksCaughtUp|[Oo]verlap|[Tt]elescope|[Rr]iesz|[Cc]orner|[Pp]aint|[Ii]nner[Mm]otion|[Dd]yadic|[Ss]igned[Mm]ass",
}
rx = {k: re.compile(v) for k, v in groups.items()}
allow = {"propext", "Classical.choice", "Quot.sound"}
counts = dict(lean_files=0, declaration_candidates=0, matching_declarations=0, text_evidence_files=0, axiom_records=0, replay_records=0)
with (out/"source-census.jsonl").open("w") as f, (out/"declarations.jsonl").open("w") as d, (out/"route-candidates.jsonl").open("w") as c, (out/"historical-receipts.jsonl").open("w") as e:
    for path in paths:
        if path.suffix == ".lean":
            raw = path.read_bytes()
            s = raw.decode("utf-8", errors="replace")
            lines = s.splitlines()
            sha = hashlib.sha256(raw).hexdigest()
            starts = [(i,m) for i,line in enumerate(lines) if (m:=decl.match(line))]
            file_groups = [k for k,v in rx.items() if v.search(s)]
            f.write(json.dumps({"path":str(path),"sha256":sha,"lines":len(lines),"lexical_declarations":len(starts),"groups":file_groups},ensure_ascii=False)+"\n")
            counts["lean_files"] += 1
            for j,(i,m) in enumerate(starts):
                end = starts[j+1][0] if j+1<len(starts) else len(lines)
                # Signature/preamble and complete span are retained as references.
                span = "\n".join(lines[i:end])
                signature = span.split(":= by",1)[0].split(":=\n",1)[0][:5000]
                tags = [k for k,v in rx.items() if v.search(signature)]
                record = {"path":str(path),"sha256":sha,"line":i+1,"end_line":end,"kind":m[1],"name":m[2],"signature_hint":signature,"groups":tags,"status":"lexical_candidate_not_certified"}
                d.write(json.dumps(record,ensure_ascii=False)+"\n")
                counts["declaration_candidates"] += 1
                if tags:
                    c.write(json.dumps(record,ensure_ascii=False)+"\n")
                    counts["matching_declarations"] += 1
        elif path.suffix.lower() in {".log",".txt",".md",".json",".jsonl"}:
            raw=path.read_bytes()
            s=raw.decode("utf-8",errors="replace")
            ars=list(audit.finditer(s))
            rs=list(replay.finditer(s))
            if ars or rs:
                counts["text_evidence_files"] += 1
                sha=hashlib.sha256(raw).hexdigest()
                for a in ars:
                    axioms=[x.strip() for x in a[2].split(",") if x.strip()]
                    e.write(json.dumps({"path":str(path),"sha256":sha,"name":a[1],"axioms":axioms,"allowlisted":set(axioms)<=allow,"status":"receipt_text_requires_source_and_replay_binding"})+"\n")
                    counts["axiom_records"] += 1
                for a in rs:
                    e.write(json.dumps({"path":str(path),"sha256":sha,"module":a[1],"status":"replay_marker_requires_source_binding"})+"\n")
                    counts["replay_records"] += 1
summary={"commit":head,"tracked_paths":len(paths),**counts,"scope":"All tracked Lean sources and tracked log/txt/md/json/jsonl evidence; lexical inventory, not semantic verification; remote Actions artifacts and local archives require separate authenticated ingestion."}
(out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary,indent=2))
