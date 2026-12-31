from pathlib import Path
import hashlib, json

base = Path(__file__).resolve().parent
root = base / "orb-lean30"

def check(ok, why):
    if not ok:
        raise ValueError(why)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

manifest = (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
for line in manifest:
    digest, name = line.split("  ", 1)
    path = (base / name).resolve()
    check(base in path.parents and sha(path) == digest, name)

evidence = root / "Evidence"
local = evidence / "LocalChecks.json"
rows = read(local)["checked"]
direct = read(evidence / "DirectImports.json")
check(sha(local) == direct["inputs_sha256"], "direct import input hash")
selected = (root / "CheckedFiles.txt").read_text(encoding="utf-8-sig").splitlines()
check(selected == [r["source"] for r in rows], "file selection")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for r in rows:
    source = root / r["source"]
    check(sha(source) == r["source_sha256"], source)
    check(sha(root / r["log"]) == r["log_sha256"], r["log"])
    receipt = base / "receipts" / (r["source"] + ".json")
    check(sha(receipt) == r["receipt_sha256"], receipt)
    item = read(receipt)
    check(item["sha256"] == sha(source) and item["module"] == r["module"]
          and item["parts"] == r["parts"] and item["libraries"] == r["libraries"], receipt)
    check(r["reports"] == len(r["declarations"]), source)
    for name, axioms in r["declarations"]:
        check(set(axioms) <= allowed, name)
unselected = sorted(p.relative_to(root).as_posix() for p in root.rglob("*.lean")
                    if p.relative_to(root).as_posix() not in selected)
check(unselected == (base / "Unclassified.txt").read_text(encoding="utf-8").splitlines(), "unclassified")
print(f"{len(manifest)} hashes, {len(rows)} source/log/receipt matches, "
      f"{len(unselected)} sources outside the checked list, {len(direct['direct'])} recorded direct imports.")
print("Archive integrity only. No Lean compiler or external dependency audit was run.")
