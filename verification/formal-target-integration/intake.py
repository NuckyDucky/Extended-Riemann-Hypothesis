"""Authenticate the complete Step 1 package; never import supplied placeholder proofs."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import zipfile

HERE = Path(__file__).resolve().parent
PLACEHOLDER = re.compile(rb"(?m)^[ \t]*theorem[ \t]+statement[ \t]*:[ \t]*Statement[ \t]*:=[ \t]*sorry\b")
def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def target_ids(text):
    return re.findall(r"(?m)^#### ([A-Za-z0-9]+\.\d{2})\s*$", text)

def verify_package(package, inputs, inventory):
    data = Path(package).read_bytes()
    pin = inputs["step1Package"]
    require(len(data) == pin["bytes"] and sha(data) == pin["sha256"],
            "SECOND PASS: Step 1 package identity mismatch")
    require(sha(inventory) == inputs["inventory"]["sha256"], "Inventory changed")
    expected_ids = target_ids(inventory.decode("utf-8"))
    with zipfile.ZipFile(package) as z:
        members = z.namelist()
        require(len(members) == len(set(members)) == 45,
                "Unexpected member count or duplicate member")
        require(all(not PurePosixPath(n).is_absolute() and
                    ".." not in PurePosixPath(n).parts and "\\" not in n
                    for n in members), "Unsafe package member")
        payload = {n: z.read(n) for n in members}
    for key, filename in (("registry", "target_registry.json"), ("targetTable", "targets.tsv"),
                          ("inventory", "target_inventory.md")):
        require(sha(payload[filename]) == inputs[key]["sha256"], "Package " + key + " changed")
    require(payload["target_inventory.md"] == inventory, "Different readable inventory")
    registry = json.loads(payload["target_registry.json"])
    require(registry["schema"] == "erh-formal-target-source-inventory-v1", "Unexpected registry schema")
    require(registry["source_archive"]["sha256"] == inputs["sourceArchive"]["sha256"],
            "Registry references another original source archive")
    files = registry["files"]
    require(len(files) == 41 and len({r["namespace"] for r in files}) == 41,
            "Target module inventory differs")
    require(sum(len(r["outermost_clauses"]) for r in files) == len(expected_ids) == 110,
            "Target clause inventory differs")
    expected = {"target_registry.json", "targets.tsv", "target_inventory.md", "README.md"}
    for record in files:
        path = record["sanitized_module"]
        require(path == "FormalTargets/" + record["namespace"] + ".lean", "Unexpected target path")
        expected.add(path)
        require(sha(payload[path]) == record["sanitized_sha256"], "Target source changed: " + path)
        require(not PLACEHOLDER.search(payload[path]), "Supplied placeholder proof present: " + path)
    require(set(payload) == expected, "Unknown or missing package member")
    return payload

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("package", type=Path)
    p.add_argument("--destination", type=Path, required=True)
    args = p.parse_args()
    require(not args.destination.exists(), "Destination must be absent")
    inputs = json.loads((HERE / "inputs.json").read_text())
    payload = verify_package(args.package, inputs, (HERE / "target_inventory.md").read_bytes())
    args.destination.mkdir(parents=True)
    for name, data in payload.items():
        path = args.destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    print("SOURCE_PACKAGE_AUTHENTICATED 41 modules 110 clauses; no proof acceptance")
if __name__ == "__main__":
    main()
