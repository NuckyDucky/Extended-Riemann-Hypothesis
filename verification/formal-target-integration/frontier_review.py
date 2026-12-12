"""Periodic frontier review, using the existing immutable source census.

Discovery only: match declaration names and contents across all pinned
revisions, including archives. Preserve all locations and line references.
Do not silently substitute proof status based on matching words.
"""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re

from census import load_blobs

KEY = re.compile(
    r"cofinal|green.?rank|green.?block|green.?rotation|longAndJoin|shortGap|"
    r"excursion|rank.?wait|rank.?deadline|rank.?arrival|"
    r"prime.?pair|pair.?budget|joinCost|marker.?quadrature|"
    r"split.?prime|centered.?prime|two.?cutoff|"
    r"cubic.?gcd|norm.?deadline|prefix.?envelope|"
    r"relative.?area|ramp.?area|partner.?budget|"
    r"prime.?horn|sextic.?count|sextic.?group|sextic.?volume",
    re.I,
)
TEXT = {".lean", ".md", ".txt", ".log", ".py", ".json", ".html", ".ps1"}
MAX_OTHER_BYTES = 2 * 1024 * 1024


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--census", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    a = ap.parse_args()
    out = a.out
    out.mkdir(parents=True, exist_ok=False)
    candidates = collections.defaultdict(list)
    for line in (a.census / "source-versions.jsonl").open(encoding="utf-8"):
        row = json.loads(line)
        path = row["path"]
        suffix = Path(path).suffix.lower()
        if suffix not in TEXT:
            continue
        # Every Lean declaration and project prose file is searched, including
        # historical variants. Other text evidence is selected by frontier path.
        if suffix not in {".lean", ".md"} and not KEY.search(path):
            continue
        for v in row["versions"]:
            if v["kind"] == "blob" and v["mode"] in {"100644", "100755"}:
                candidates[v["object"]].append({"path":path,"pins":v["pins"]})
    counts = collections.Counter()
    with (out / "frontier-leads.jsonl").open("w", encoding="utf-8") as f:
        for blob, data in load_blobs(a.repo, candidates):
            loc = candidates[blob]
            counts["blobsExamined"] += 1
            if len(data) > MAX_OTHER_BYTES and not any(
                x["path"].endswith((".lean", ".md")) for x in loc):
                counts["oversizedEvidenceNotContentScanned"] += 1
                f.write(json.dumps({"blob":blob,"locations":loc,
                    "status":"oversized_evidence_retained_for_manual_review","bytes":len(data)})+"\n")
                continue
            lines = data.decode("utf-8-sig", errors="replace").splitlines()
            matches = [{"line":i,"text":line[:350]} for i,line in enumerate(lines,1) if KEY.search(line)]
            path_match = any(KEY.search(x["path"]) for x in loc)
            if matches or path_match:
                counts["matchedBlobs"] += 1
                counts["matchedLines"] += len(matches)
                f.write(json.dumps({"blob":blob,"sha256":hashlib.sha256(data).hexdigest(),
                    "locations":loc,"matchCount":len(matches),"sampleMatches":matches[:24],
                    "status":"lexical_discovery_only","proofAccepted":False},
                    ensure_ascii=True)+"\n")
    (out / "summary.json").write_text(json.dumps({
        "schema":"erh-frontier-history-review-v1",
        "counts":dict(counts),"scope":"all pinned Lean/prose source versions and selected text evidence",
        "completeSemanticReview":False,"proofAcceptanceIssued":False,
        "next":"Reconcile leads against exact current frontier and retained replay receipts; preserve negative attempts."
    },indent=2)+"\n",encoding="utf-8")
    print("ERH_FRONTIER_HISTORY_CENSUS_COMPLETE", dict(counts), flush=True)


if __name__ == "__main__":
    main()
