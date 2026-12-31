"""Read-only check of captured inputs, outputs, identities and Lean axiom reports."""
import hashlib, json, re
from pathlib import Path
if not __debug__:
    raise SystemExit("Use ordinary Python with assertions enabled")
root = Path(__file__).resolve().parent
def load(p):
    return json.loads(Path(p).read_text(encoding="utf-8-sig"))
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
cases = [
    ("Deletion", "Deletion31", "Check3.log", [], 9),
    ("Mask", "FreeMask31", "Mask3.log", [load(root / "DeletionLink.json")["artifact_path"]], 5),
]
if (root / "SignedWorkflow.json").is_file():
    cases.append(("Signed", "SignedDeletion31", "Signed2.log", load(root/"SignedLibs.json"), 4))
out = {}
for tag, module, log, libs, count in cases:
    src = root / (module+".lean")
    wf = load(root / (tag+"Workflow.json"))
    link = load(root / (tag+"Link.json"))
    receipt = Path(wf["evidence"]["capture"])
    cap = load(receipt)
    manifest = Path(link["manifest"])
    assert sha(manifest) == link["sha256"]
    mf = load(manifest)
    assert mf["revision"] == link["revision"]
    assert mf["toolchain"] == "4.37.0"
    assert wf["project"] == mf["project"] == "delete-3da11ff5a7"
    assert wf["receipt"]["state"] == "matched"
    assert Path(cap["source"]).samefile(src)
    assert cap["libraries"] == libs and all(Path(lib).is_dir() for lib in libs)
    assert wf["receipt"]["sha256"] == mf["evidence_files"][module+"/0-receipt.json"] == sha(receipt)
    assert wf["source_sha256"] == mf["source"][src.name] == cap["sha256"] == sha(src)
    for file, expected in cap["parts"].items():
        obj = Path(link["artifact_path"]) / file
        pool = manifest.parent.parent / "objects437" / expected[:2] / expected
        assert sha(obj) == sha(pool) == sha(receipt.parent/file) == mf["artifacts"][file] == expected
        assert obj.samefile(pool)
    lines = (root / log).read_text(encoding="utf-8-sig")
    assert "8ace68f13a4e75a6379035dc8cb6366221ca8c1d" in lines
    assert "error" not in lines and "sorryAx" not in lines
    names = re.findall(r"^'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]", lines, re.M)
    assert len(names) == count
    out[module] = dict(source=sha(src), captured=sha(receipt), artifacts=cap["parts"],
        pin=link["revision"], log=sha(root/log), reports=names, libraries=libs)
print(json.dumps(out, indent=2))

