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

def main():
    for item in PLAN["branchTips"]:
        check(subprocess.run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor",
                             item["commit"], "HEAD"]).returncode == 0,
              "Branch tip is not an ancestor: " + item["branch"])
    # Audit the immutable consolidation snapshot, not later edits to research files.
    candidates = git("rev-list", "--first-parent", "--merges", "HEAD").decode().splitlines()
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
    report = {"merge": merge, "branchTipsPreserved": len(PLAN["branchTips"]),
              "exactSourceTrees": len(PLAN["sourceTrees"]), "additions": len(changes),
              "existingFilesModified": 0, "existingFilesDeleted": 0,
              "workflowPreservationChecked": len(PLAN["incomingWorkflows"]),
              "syntaxChecks": checked, "proofAcceptance": False}
    print(json.dumps(report, indent=2))
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
if __name__ == "__main__":
    main()
