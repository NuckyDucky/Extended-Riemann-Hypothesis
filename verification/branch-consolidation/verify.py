#!/usr/bin/env python3
"""Check the precise consolidation merge, preserving proof acceptance boundaries."""
import ast
import json
import re
import subprocess
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
PLAN = json.loads(Path(__file__).with_name("manifest.json").read_text(encoding="utf-8"))

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])

def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def paths(revision):
    result = {}
    for line in git("ls-tree", "-rz", revision).split(b"\0"):
        if line:
            entry, path = line.split(b"\t", 1)
            result[path] = entry.split()[-1]
    return result


def verify_union():
    record = json.loads(Path(__file__).with_name("december-13.json").read_text(encoding="utf-8"))
    merge, tips = record["merge"], record["branchTips"]
    check(len(tips) == 24 and record["schema"] == 1, "Incomplete branch inventory")
    parents = [tips[record[name]] for name in ("integration", "pilot")]
    check(git("show", "-s", "--format=%P", merge).decode().split() == parents, "Pilot parents changed")
    check(git("rev-parse", merge + "^{tree}") == git("rev-parse", parents[0] + "^{tree}"),
          "Pilot merge must keep the expanded integration tree")
    check(git("merge-base", merge, "HEAD").decode().strip() == merge, "Missing pilot merge")
    port = ":verification/public-comparison/port435.json"
    pilot = json.loads(git("show", parents[1] + port))
    full = json.loads(git("show", merge + port))
    check(len(pilot) == 6 and all(full.get(k) == v for k, v in pilot.items()),
          "Original port entries differ from the integration recipe")
    current = paths(merge)
    archived = {oid for path, oid in current.items() if path.startswith((
        b"verification/formal-target-integration/retired-branch-snapshots/",
        b"verification/formal-target-integration/revision-snapshots/"))}
    absent, versions = set(), set()
    for name, tip in tips.items():
        check(git("merge-base", tip, merge).decode().strip() == tip, "Missing history for " + name)
        for path, oid in paths(tip).items():
            if path in current:
                continue
            check(path.startswith(b".github/workflows/") and oid in archived,
                  "No matching inactive workflow for " + repr(path))
            absent.add(path)
            versions.add(oid)
    check((len(absent), len(versions)) == (13, 15), "Retired workflow counts changed")
    return {"merge": merge, "branches": len(tips), "retiredWorkflowPaths": len(absent),
            "archivedWorkflowBlobs": len(versions), "retainedPilotEntries": len(pilot)}

def main():
    union = verify_union()
    for item in PLAN["branchTips"]:
        check(subprocess.run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor",
                             item["commit"], "HEAD"]).returncode == 0,
              "Branch tip is not an ancestor: " + item["branch"])
    # Audit the immutable consolidation snapshot, not later edits to research files.
    # A regular merge into main places the integration commits on its second parent.
    candidates = git("rev-list", "--merges", union["merge"]).decode().splitlines()
    merge = None
    for commit in candidates:
        parents = git("show", "-s", "--format=%P", commit).decode().split()
        if parents[1:] == PLAN["mergeParents"]:
            merge = commit
            break
    check(merge is not None, "Expected consolidation merge not found")
    for path, tree in PLAN["sourceTrees"].items():
        check(git("rev-parse", f"{merge}:{path}").decode().strip() == tree,
              "Source subtree differs: " + path)
    for path in PLAN["protectedConfig"]:
        check(git("show", f"{merge}:{path}") == git("show", f"{PLAN['preConsolidation']}:{path}"),
              "Protected config changed: " + path)
    for row in PLAN["incomingWorkflows"]:
        old = git("cat-file", "blob", row["originalGitBlob"])
        new = git("show", f"{merge}:{row['path']}")
        if row["retarget"]:
            pat = rb"(?m)^    branches: \[([^\r\n\]]+)\]$"
            new_expected, count = re.subn(pat,
                lambda m: m[0][:-1] + b", " + PLAN["targetBranch"].encode() + b"]",
                old, count=1)
            check(count == 1 and new == new_expected,
                  "Unexpected workflow edit: " + row["path"])
        else:
            check(new == old, "Historical workflow changed: " + row["path"])
    changes = git("diff", "--name-status", "--no-renames", PLAN["preConsolidation"], merge).decode().splitlines()
    check(all(row.startswith("A\t") for row in changes), "Consolidation modified or removed existing files")
    checked = {"python": 0, "json": 0, "shell": 0}
    for row in changes:
        path = row.split("\t", 1)[1]
        source = git("show", f"{merge}:{path}")
        if path.endswith(".py"):
            ast.parse(source, filename=path)
            checked["python"] += 1
        elif path.endswith(".json"):
            json.loads(source)
            checked["json"] += 1
        elif path.endswith(".sh"):
            subprocess.run(["bash", "-n"], input=source, check=True)
            checked["shell"] += 1
    report = {"december13": union, "merge": merge, "branchTipsPreserved": len(PLAN["branchTips"]),
              "exactSourceTrees": len(PLAN["sourceTrees"]), "additions": len(changes),
              "existingFilesModified": 0, "existingFilesDeleted": 0,
              "workflowPreservationChecked": len(PLAN["incomingWorkflows"]),
              "syntaxChecks": checked, "proofAcceptance": False}
    print(json.dumps(report, indent=2))
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
if __name__ == "__main__":
    main()
