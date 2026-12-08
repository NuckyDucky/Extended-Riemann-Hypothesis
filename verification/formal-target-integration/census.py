"""Step 2: immutable branch/source census and lexical leads for the exact target set.

This is a discovery tool, not a Lean parser or a proof verifier. Every source
revision remains identifiable; no lexical match confers mathematical status.
"""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
DECL = re.compile(r"^[ \t]*(?:(?:private|protected|public|noncomputable|unsafe|partial|local|scoped|meta|mutual)\s+)*(theorem|lemma|def|abbrev|opaque|axiom|structure|class|inductive|instance)\s+([^\s({\[:=]+)")
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(.+)")
ID = re.compile(r"(?m)^#### ([A-Za-z0-9]+\.\d{2})[ \t]*$")
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_']{3,}")
NS = re.compile(r"^[ \t]*namespace\s+([^\s]+)")
END = re.compile(r"^[ \t]*end(?:\s+([^\s]+))?[ \t]*$")
SECTION = re.compile(r"^[ \t]*(?:noncomputable\s+)?section(?:\s+([^\s]+))?[ \t]*$")
COMMON = set("theorem lemma def abbrev opaque axiom structure class inductive instance Type Prop Field NumberField forall Differentiable DifferentiableOn Finset Fintype Set Real Complex Nat Int Rat let fun open import namespace Statement statement where True False Nonempty Nontrivial Algebra Module LinearMap FiniteDimensional".split())

def require(ok, message):
    if not ok:
        raise ValueError(message)

def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def read_targets(inventory):
    # Every section carries the exact original text; shared binders remain here.
    matches = list(ID.finditer(inventory))
    require(len(matches) == 110 and len({m.group(1) for m in matches}) == 110,
            "The exact 110 target IDs changed")
    roots = set()
    result = []
    for m in matches:
        tail = inventory[m.end():]
        end = re.search(r"(?m)^#{2,4} ", tail)
        body = tail[:end.start()] if end else tail
        name = m.group(1)
        roots.add(name.split(".")[0])
        result.append({"targetId": name, "root": name.split(".")[0],
                       "exactInventoryBlock": body.strip(),
                       "firstPass": "lexical_discovery_only", "proofAccepted": False})
    require(len(roots) == 41, "Root statement coverage changed")
    joint = re.search(r"(?ms)^#### Additional explicitly named proposition.*?(?=^### |\Z)", inventory)
    require(joint and "EffectiveMordell.JointStatement" in joint.group(),
            "Supplementary shared-witness proposition absent")
    result.append({"targetId":"EffectiveMordell.JointStatement", "root":"EffectiveMordell",
                   "exactInventoryBlock":joint.group().strip(),
                   "firstPass":"lexical_discovery_only", "proofAccepted":False})
    return result

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def list_tree(repo, commit):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "Bad commit pin")
    require(git(repo, "rev-parse", commit + "^{commit}").decode().strip() == commit,
            "Pinned commit missing")
    for row in git(repo, "ls-tree", "-r", "-z", "--full-tree", commit).split(b"\0"):
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        mode, kind, blob = meta.decode("ascii").split()
        yield path.decode("utf-8", "surrogateescape"), mode, kind, blob

def strip_comments(source):
    # Preserve newlines/columns. Nested Lean comments and line comments are
    # masked; strings remain visible so this is expressly lexical discovery.
    out = []
    i = depth = 0
    in_string = False
    while i < len(source):
        pair = source[i:i+2]
        c = source[i]
        if depth:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif in_string:
            out.append(c)
            i += 1
            if c == "\\" and i < len(source):
                out.append(source[i]); i += 1
            elif c == '"':
                in_string = False
        elif pair == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            if end == -1: end = len(source)
            out.append(" " * (end - i)); i = end
        else:
            if c == '"': in_string = True
            out.append(c); i += 1
    return "".join(out)

def lexical(source):
    scope = []
    imports = []
    declarations = []
    for n, line in enumerate(strip_comments(source).splitlines(), 1):
        m = NS.match(line)
        if m:
            scope.append(("namespace", m.group(1)))
            continue
        m = SECTION.match(line)
        if m:
            scope.append(("section", m.group(1)))
            continue
        m = END.match(line)
        if m:
            if scope and (m.group(1) is None or m.group(1) == scope[-1][1]):
                scope.pop()
            continue
        m = IMPORT.match(line)
        if m:
            imports.extend({"module": token, "line":n} for token in m.group(1).split())
        # Remove simple same-line attribute blocks without interpreting them.
        line = re.sub(r"^[ \t]*@\[[^\]]*\][ \t]*", "", line)
        m = DECL.match(line)
        if m:
            namespaces = [value for kind, value in scope if kind == "namespace"]
            name = m.group(2)
            declarations.append({"line":n, "kind":m.group(1), "name":name,
                                 "lexicalQualifiedHint":".".join(namespaces+[name])})
    return imports, declarations

def load_blobs(repo, blobs):
    # One Git process; source bytes authenticated by the exact object ID.
    with subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for blob in sorted(blobs):
            proc.stdin.write(blob.encode("ascii") + b"\n"); proc.stdin.flush()
            header = proc.stdout.readline().decode("ascii").split()
            require(len(header) == 3 and header[:2] == [blob, "blob"],
                    "Git object missing: " + blob)
            size = int(header[2])
            data = proc.stdout.read(size)
            require(len(data) == size and proc.stdout.read(1) == b"\n",
                    "Incomplete Git object: " + blob)
            require(hashlib.sha1(("blob %d\0" % size).encode() + data).hexdigest() == blob,
                    "Git blob bytes changed: " + blob)
            yield blob, data
        proc.stdin.close()
        require(proc.wait() == 0, "Git object reader failed")


def revision_diffs(repo, out):
    manifest_path = HERE / "revision-snapshots.json"
    if not manifest_path.exists():
        return []
    manifest = json.loads(manifest_path.read_text())
    reviews = []
    patches = out / "revision-diffs"
    patches.mkdir()
    for row in manifest["rows"]:
        versions = row["versions"]
        anchor = next((v for v in versions if v["activeOriginal"]), versions[0])
        review = {"id":"revision:"+hashlib.sha256(row["path"].encode()).hexdigest()[:24],
                  "path":row["path"],"category":row["category"],
                  "status":"preserved_pending_canonical_review","anchor":anchor["sha"],
                  "versions":versions,"comparisons":[],"proofAccepted":False}
        for version in versions:
            if version["sha"] == anchor["sha"]:
                continue
            data = git(repo,"diff","--no-ext-diff","--no-color",anchor["sha"],version["sha"])
            name = review["id"].split(":")[1]+"-"+version["sha"]+".patch"
            (patches/name).write_bytes(data)
            review["comparisons"].append({"baseBlob":anchor["sha"],"otherBlob":version["sha"],
                "patch":"revision-diffs/"+name,"patchSha256":hashlib.sha256(data).hexdigest(),
                "bytes":len(data),"scope":"exact source diff only; canonical selection and Lean review still required"})
        reviews.append(review)
    write(out/"revision-reviews.json",reviews)
    return reviews

def run(repo, inputs, inventory, out):
    require(hashlib.sha256(inventory).hexdigest() == inputs["inventory"]["sha256"],
            "The Step 1 inventory bytes changed")
    targets = read_targets(inventory.decode("utf-8"))
    out.mkdir(parents=True, exist_ok=False)
    integration_commit = git(repo, "rev-parse", "HEAD").decode().strip()
    pins = inputs["branchPins"] + inputs["historicalPins"] + [
        {"name": "current-integration-revision", "sha": integration_commit}]

    path_versions = collections.defaultdict(dict)
    lean_sources = collections.defaultdict(list)
    summaries = []
    for pin in pins:
        count = collections.Counter()
        for path, mode, kind, blob in list_tree(repo, pin["sha"]):
            count["trackedEntries"] += 1
            row = path_versions[path].setdefault((mode, kind, blob), [])
            row.append(pin["name"])
            if kind == "blob" and mode in ("100644", "100755"):
                suffix = Path(path).suffix
                if suffix in (".lean", ".py", ".sh", ".ps1", ".cmd", ".bat", ".yml", ".yaml"):
                    count[suffix] += 1
                if path.endswith(".lean"):
                    lean_sources[blob].append({"path":path,"pin":pin["name"],"commit":pin["sha"]})
        summaries.append({**pin, "counts":dict(count)})
    with (out / "source-versions.jsonl").open("w", encoding="utf-8") as stream:
        for path, versions in sorted(path_versions.items()):
            stream.write(json.dumps({"path":path, "versions":[{"mode":mode,"kind":kind,"object":blob,"pins":names}
                              for (mode,kind,blob),names in sorted(versions.items())]}, ensure_ascii=True)+"\n")
    # Full cross-reference: each unique Lean blob indexed once, with all paths/refs.
    token_targets = collections.defaultdict(set)
    edges = collections.defaultdict(list)
    for t in targets:
        for token in set(TOKEN.findall(t["exactInventoryBlock"])) - COMMON:
            token_targets[token].add(t["targetId"])
    counts = collections.Counter()
    with (out / "lean-lexical-index.jsonl").open("w",encoding="utf-8") as stream:
        for blob, data in load_blobs(repo, lean_sources):
            locations = lean_sources[blob]
            imports, declarations = lexical(data.decode("utf-8-sig", errors="replace"))
            row = {"blob":blob,"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data),
                   "locations":locations,"imports":imports,"declarations":declarations}
            stream.write(json.dumps(row,ensure_ascii=False)+"\n")
            counts["leanBlobsScanned"] += 1
            counts["lexicalDeclarations"] += len(declarations)
            counts["lexicalImports"] += len(imports)
            for decl in declarations:
                names = {decl["name"], decl["name"].split(".")[-1]} - COMMON
                for name in names:
                    for target in token_targets.get(name, ()):
                        edges[target].append({"blob":blob,"line":decl["line"],"name":decl["name"],
                                              "matchedIdentifier":name,"scope":"lexical_candidate_only"})
    second = []
    for t in targets:
        t["candidateDeclarationCount"] = len(edges[t["targetId"]])
        t["candidateDeclarations"] = edges[t["targetId"]]
        second.append({"id":"target:"+t["targetId"],"category":"unelaborated_target",
                       "targetId":t["targetId"],"status":"open",
                       "reason":"Lean exact-type and dependency review required",
                       "candidateDeclarationCount":len(edges[t["targetId"]]),
                       "proofAccepted":False})
    for path, versions in sorted(path_versions.items()):
        if len(versions) > 1:
            second.append({"id":"revision:"+hashlib.sha256(path.encode("utf-8","surrogateescape")).hexdigest()[:24],
                           "category":"source_revision_review","status":"open","path":path,
                           "versions":[{"object":blob,"mode":mode,"kind":kind,"pins":names}
                                       for (mode,kind,blob),names in sorted(versions.items())],
                           "reason":"Review exact differing revisions before consolidation"})
    migration_plan = HERE / "first-pass-migration.json"
    if migration_plan.is_file():
        migration = json.loads(migration_plan.read_text())
        revisions = {row["path"]: row for row in second if "path" in row}
        for row in migration["secondPass"]:
            path = row["path"]
            if path in revisions:
                revisions[path]["migrationReview"] = row
            else:
                second.append({"id":"revision:"+hashlib.sha256(path.encode()).hexdigest()[:24],
                               "path":path,"category":row["category"],"status":"open",
                               "migrationReview":row,"proofAccepted":False})
    reviews = revision_diffs(repo, out)
    by_path = {r["path"]:r for r in reviews}
    for row in second:
        if row.get("path") in by_path:
            row["revisionPreservation"] = by_path[row["path"]]
    second.append({"id":"input:full-step1-package","category":"source_transport","status":"open",
                   "reason":"Full source-only package and registry must pass authenticated intake"})
    second.append({"id":"cross-target:second-pass","category":"mandatory_revisit","status":"open",
                   "reason":"Recompute reverse dependencies and check cross-target implications in Lean after every migration wave"})
    write(out / "target-cross-reference.json",targets)
    write(out / "second-pass.json",{"schema":"erh-second-pass-v1","entries":second,
          "mustRepeatAfterEveryWave":True,"proofAcceptanceIssued":False})
    summary={"schema":"erh-step2-first-pass-census-v1","pins":summaries,
             "distinctPaths":len(path_versions),"uniqueLeanBlobs":len(lean_sources),
             "pathsWithMultipleVersions":sum(len(v)>1 for v in path_versions.values()),
             "targetRoots":41,"outerClauses":110,"supplementaryTargets":1,
             "targetsWithLexicalLeads":sum(bool(edges[t["targetId"]]) for t in targets),
             "candidateEdges":sum(map(len,edges.values())),
             "secondPassEntries":len(second),"preservedRevisionPaths":len(reviews),**counts,"leanElaborationPerformed":False,
             "proofAcceptanceIssued":False}
    require(counts["leanBlobsScanned"]==len(lean_sources), "Source census incomplete")
    write(out / "summary.json",summary)
    print(json.dumps({k:v for k,v in summary.items() if k!="pins"},indent=2))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=HERE.parents[1])
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    run(args.repo.resolve(),json.loads((HERE/"inputs.json").read_text()),
        (HERE/"target_inventory.md").read_bytes(),args.out)
if __name__=="__main__":
    main()
