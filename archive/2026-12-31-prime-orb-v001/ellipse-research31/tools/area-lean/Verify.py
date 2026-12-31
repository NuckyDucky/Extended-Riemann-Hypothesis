from pathlib import Path
from hashlib import sha256

import json,re
if not __debug__: raise ValueError("Assertions must be enabled")
root=Path(__file__).resolve().parent
def load(path):return json.loads(Path(path).read_text("utf-8-sig"))
def digest(path):return sha256(Path(path).read_bytes()).hexdigest()
link=load(root/"Links.json")
man=Path(link["manifest"])
assert digest(man)==link["sha256"]
mf=load(man)
assert mf["revision"]==link["revision"] and mf["toolchain"]=="4.37.0"
reports={}
for name,i,count in [("PairedArea31",2,17),("DivisorPair31",3,13),("TiltRead31",2,14)]:
    wf=name+"-State.json"
    log=name+"-"+str(i)+".log"
    libs=name+"-Libs.json"
    file=root/(name+".lean")
    w=load(root/wf)
    cap=Path(w["evidence"]["capture"])
    r=load(cap)
    assert digest(file)==r["sha256"]==w["source_sha256"]==mf["source"][file.name]
    assert [str(cap.parent)]+r["libraries"]==load(root/libs)
    assert digest(cap)==w["receipt"]["sha256"]==mf["evidence_files"][name+"/0-receipt.json"]
    for part,h in r["parts"].items():
        obj=Path(link["artifact_path"])/part
        pool=man.parent.parent/"objects437"/h[:2]/h
        assert digest(cap.parent/part)==digest(obj)==digest(pool)==h==mf["artifacts"][part]
        assert obj.samefile(pool)
    text=(root/log).read_text("utf-8-sig")
    assert "error" not in text and "sorryAx" not in text
    ax=re.findall(r"^'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",text,re.M)
    assert len(ax)==count
    reports[name]={"source":digest(file),"receipt":digest(cap),"object":r["parts"],"log":digest(root/log),"reports":ax}
print(json.dumps(dict(pin=link["revision"],modules=reports),indent=2))
