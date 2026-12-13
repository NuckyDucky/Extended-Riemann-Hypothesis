"""Verify first-pass source staging against exact branch/tree identities.

These are source transfer checks only, not compilation or proof acceptance.
"""
from pathlib import Path
import json
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def tree(commit):
    raw = subprocess.check_output(["git","-C",str(REPO),"ls-tree","-r","-z","--full-tree",commit])
    result = {}
    for item in raw.split(b"\0"):
        if item:
            meta, path = item.split(b"\t",1)
            mode, kind, sha = meta.decode("ascii").split()
            result[path.decode("utf-8","surrogateescape")] = (mode,kind,sha)
    return result


def verify_revision_snapshots(plan, current, trees):
    manifest_path = HERE / "revision-snapshots.json"
    if not manifest_path.is_file():
        return
    manifest = json.loads(manifest_path.read_text())
    require(manifest["schema"] == "erh-revision-preservation-v1", "Bad revision manifest")
    require(manifest["workflowActivation"] is False and manifest["proofAcceptanceIssued"] is False,
            "Preservation cannot activate workflows or accept proofs")
    expected = {row["path"]:row for row in plan["secondPass"]}
    require(len(manifest["rows"]) == len(expected) == 74, "Revision preservation coverage differs")
    require({row["path"] for row in manifest["rows"]} == set(expected), "Missing or extra deferred path")
    snapshots = set()
    for row in manifest["rows"]:
        original = expected[row["path"]]
        require(row["category"] == original["category"], "Category changed: "+row["path"])
        require([{k:v[k] for k in ("mode","type","sha","sources")} for v in row["versions"]] ==
                original["versions"], "Origin registry changed: "+row["path"])
        for version in row["versions"]:
            identity = (version["mode"], version["type"], version["sha"])
            active = original["main"] is not None and all(original["main"][k] == version[k] for k in ("mode","type","sha"))
            wanted = row["path"] if active else "verification/formal-target-integration/revision-snapshots/"+version["sha"]+"/"+row["path"]
            if not active and row["path"].endswith(".md"):
                wanted += ".snapshot"
            require(version["storagePath"] == wanted and version["activeOriginal"] is active, "Unexpected storage route")
            require(current.get(wanted) == identity, "Snapshot identity changed: "+wanted)
            for source in version["sources"]:
                require(trees[source["commit"]].get(row["path"]) == identity, "Pinned origin differs: "+row["path"])
            if not active:
                require(wanted not in snapshots,"Duplicate snapshot "+wanted)
                snapshots.add(wanted)
    actual = {p for p in current if p.startswith("verification/formal-target-integration/revision-snapshots/")}
    require(actual == snapshots, "Snapshot tree contains missing or unregistered paths")
    require(len(snapshots) == manifest["newSnapshotPaths"] and
            sum(len(r["versions"]) for r in manifest["rows"]) == manifest["versions"], "Version count changed")
    print("DEFERRED_REVISION_SNAPSHOTS_VERIFIED",len(expected),"PATHS",manifest["versions"],"VERSIONS",len(snapshots),"NEW_SNAPSHOTS")


def verify_context_activation(current):
    """Authenticate explicit whole-source migrations, then reconstruct the
    original staging projection for the unchanged first-pass checks."""
    path = HERE / "source-context-activation.json"
    if not path.is_file():
        return current
    ledger = json.loads(path.read_text())
    require(ledger["schema"] == "erh-source-context-activation-v1" and
            ledger["proofAcceptanceIssued"] is False, "Invalid source-context activation")
    before = tree(ledger["priorIntegrationCommit"])
    origin = tree(ledger["sourceCommit"])
    prefixes = ledger["prefixes"]
    expected = {p for p, v in origin.items()
                if any(p.startswith(prefix) for prefix in prefixes) and before.get(p) != v}
    rows = ledger["entries"]
    require(len(rows) == len(expected) and {r["path"] for r in rows} == expected,
            "Source-context transfer is incomplete")
    projection = dict(current)
    backups = set()
    for row in rows:
        p = row["path"]
        require(not p.startswith(".github/"), "Activation may not replace workflows")
        new = tuple(row["current"][k] for k in ("mode","type","sha"))
        prior = row["previous"]
        old = None if prior is None else tuple(prior[k] for k in ("mode","type","sha"))
        require(before.get(p) == old and origin.get(p) == new and current.get(p) == new,
                "Activated source identity mismatch: " + p)
        if old is None:
            require(row["backupPath"] is None, "New source unexpectedly has backup")
            projection.pop(p)
        else:
            backup = ("verification/formal-target-integration/migration-history/" +
                      old[2] + "/" + p + (".snapshot" if p.endswith(".md") else ""))
            require(row["backupPath"] == backup and current.get(backup) == old,
                    "Prior source identity was not preserved: " + p)
            backups.add(backup)
            projection[p] = old
    require({p for p in current if p.startswith(
            "verification/formal-target-integration/migration-history/")} == backups,
            "Unregistered superseded source")
    print("EXACT_SOURCE_CONTEXT_ACTIVATION_VERIFIED", len(rows),
          "SOURCES", len(backups), "PRIOR_VERSIONS")
    return projection



# This is the last first-pass activation. All three publications were still
# byte-identical to main there. Their live versions have since been edited.
ACTIVATION = "bc42086784075ae3578271d49b893c1dab0d828a"
PUBLICATIONS = ("README.md", "docs/proofs/cylinder-corner-interactions.md",
                "docs/proofs/mellin-root-peeling.md")


def publication_projection(base, activated, live):
    """Only the three named articles can use their original staged identities."""
    projection = dict(live)
    for path in PUBLICATIONS:
        original = base.get(path)
        require(original is not None and original[:2] == ("100644", "blob")
                and activated.get(path) == original, "Publication origin differs: " + path)
        require(path in live and live[path][:2] == original[:2],
                "Missing or replaced publication: " + path)
        projection[path] = original
    return projection


def main():
    plan = json.loads((HERE/"first-pass-migration.json").read_text())
    base = tree(plan["mainBase"])
    require(subprocess.check_output(["git", "-C", str(REPO), "merge-base", ACTIVATION, "HEAD"])
            .decode().strip() == ACTIVATION, "First-pass activation missing from history")
    activated = verify_context_activation(tree(ACTIVATION))
    live = verify_context_activation(tree("HEAD"))
    trees = {pin["commit"]:tree(pin["commit"]) for pin in plan["pins"]}
    verify_stage(plan, base, activated, trees)
    verify_stage(plan, base, publication_projection(base, activated, live), trees)
    print("ACTIVE_PUBLICATIONS_WITH_EXACT_ORIGINS", *PUBLICATIONS)


def verify_stage(plan, base, current, trees):
    staged = plan["stage"]
    deferred = plan["secondPass"]
    require(len(staged)==62 and len(deferred)==74,"Initial migration plan coverage changed")
    require(len({r["path"] for r in staged+deferred})==len(staged)+len(deferred),"Duplicate migration path")
    for row in staged:
        path = row["path"]
        identity = (row["mode"],row["type"],row["sha"])
        require(path not in base and not path.startswith(".github/workflows/"),
                "Non-additive or active workflow path: "+path)
        require(current.get(path)==identity,"Staged blob changed: "+path)
        require(bool(row["origins"]),"Missing origin: "+path)
        for origin in row["origins"]:
            require(trees[origin["commit"]].get(path)==identity,"Origin mismatch: "+path)
        for t in trees.values():
            require(path not in t or t[path]==identity,"Another pinned revision differs: "+path)
    for row in deferred:
        path=row["path"]
        require(current.get(path)==base.get(path),"Deferred path was silently changed: "+path)
    require(all(current.get(path)==value for path,value in base.items()),
            "An existing main file was modified in the first-pass additive stage")
    verify_revision_snapshots(plan, current, trees)
    print("EXACT_ADDITIVE_MIGRATION_VERIFIED",len(staged),"DEFERRED_SECOND_PASS",len(deferred))
    print("SOURCE_STAGING_ONLY_NO_LEAN_PROOF_ACCEPTANCE")
if __name__=="__main__":
    main()
