"""Read-only source, object, receipt and report verification."""
from pathlib import Path
from hashlib import sha256
import json,re
if not __debug__: raise RuntimeError("Assertions required.")
d=Path(__file__).resolve().parent
def read(p):return json.loads(Path(p).read_text(encoding="utf-8-sig"))
def digest(p):return sha256(Path(p).read_bytes()).hexdigest()
pin="577c574abac61953b13a5803ba9a900ae2e68f151ae54e59755e73409ea6aacd"
report={}
for m,log,ns in [("CubeBase31","Base2","E31.CubeData"),("Cube31","Full2","E31"),("Mixture31","Mix1","E31.CubeData")]:
    w=read(d/(m+"-State.json"))
    l=read(d/(m+"-Link.json"))
    src=d/(m+".lean")
    assert l['project']==w['project']=="cube-6695fc77ca" and w['module']==m
    assert l['toolchain']=="4.37.0" and l["evidence"]=="build_receipt"
    assert w['receipt']['pin']==pin==l['revision'] and w['receipt']['state']=='matched'
    manifest=Path(l['manifest'])
    assert digest(manifest)==l["sha256"]=="6faec85c567fba6ca775a7a448b7427f3e0f4c1e11e5f8205a06c70f4e2fae5a"
    a=read(manifest)
    assert a["source"][src.name]==digest(src)==w["source_sha256"]==w["receipt"]["source_sha256"]
    c=Path(w['evidence']['capture'])
    assert digest(c)==a['evidence_files'][m+'/0-receipt.json']==w['receipt']['sha256']
    b=read(c)
    assert Path(b["source"]).samefile(src) and b["sha256"]==digest(src)
    libs=read(d/'Libs.json')
    assert b['libraries']=={"CubeBase31":[],"Cube31":libs,"Mixture31":libs[:1]}[m]
    assert all(Path(p).is_dir() for p in b['libraries'])
    for part,h in b['parts'].items():
        obj=Path(l['artifact_path'])/part
        pool=manifest.parent.parent/'objects437'/h[:2]/h
        assert digest(c.parent/part)==digest(obj)==h==digest(pool)==a['artifacts'][part]
        assert pool.samefile(obj) and pool.stat().st_nlink>=2
    rows=(d/(log+".log")).read_text(encoding="utf-8-sig").splitlines()
    text=src.read_text(encoding="utf-8-sig")
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text)
    names=re.findall(r'^#print axioms ([\w.]+)',text,re.M)
    assert rows[0].startswith('Lean (version 4.37.0,') and rows[1].startswith('Verified 9 revisions')
    assert rows[2:]==[f"'{ns}.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
    report[m]=dict(source_sha256=digest(src),log_sha256=digest(d/(log+".log")),parts=b["parts"],reports=names,
                   libraries=b['libraries'],receipt=digest(c),capture=str(c))
print(json.dumps(dict(pin=pin,results=report,status='PASS',scope='Receipt and identity, no declaration graph audit'),indent=2))
