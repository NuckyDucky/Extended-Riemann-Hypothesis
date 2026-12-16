"""Select affected closures on push or a single explicitly requested milestone."""
import json
import os
import re
import subprocess

from check import ROOT, SCOPES, VENDOR_SCOPES, plan


def select(before, message, manual):
    audits = re.findall(r"\[audit ([a-z0-9-]+)\]", message)
    if manual and manual != "none":
        audits.append(manual)
    if audits:
        if len(audits) != 1 or audits[0] not in SCOPES:
            raise ValueError("Choose one registered milestone scope")
        return audits, True
    if not re.fullmatch(r"[0-9a-f]{40}", before) or subprocess.run(
            ["git", "cat-file", "-e", f"{before}^{{commit}}"], cwd=ROOT,
            stderr=subprocess.DEVNULL).returncode:
        return list(SCOPES), False
    changed = set(subprocess.check_output(
        ["git", "diff", "--name-only", "-z", before, "HEAD"], cwd=ROOT, text=True).split("\0"))
    shared = {"lean-toolchain", "lake-manifest.json", "lakefile.toml",
              "verification/liu-cylinder/ReplayLiu.lean", ".github/workflows/lean-437.yml"}
    if shared & changed or any(p.startswith("verification/lean437/") and p.endswith(".py")
                              for p in changed):
        return list(SCOPES), False
    affected = []
    for scope, roots in SCOPES.items():
        sources = plan(roots, vendor=scope in VENDOR_SCOPES)
        if (f"verification/lean437/scopes/{scope}.json" in changed or
                any(path.as_posix() in changed for path, _ in sources.values())):
            affected.append(scope)
    return affected, False


if __name__ == "__main__":
    scopes, audit = select(os.getenv("BEFORE", ""), os.getenv("MESSAGE", ""), os.getenv("MANUAL", ""))
    print("Selected scopes", scopes, "milestone", audit)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as file:
        print("scopes=" + json.dumps(scopes), file=file)
        print("audit=" + json.dumps(audit), file=file)
