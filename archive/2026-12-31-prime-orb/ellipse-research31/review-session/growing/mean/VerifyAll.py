from pathlib import Path
import sys,re,json
from hashlib import sha256
assert __debug__
base=Path(__file__).resolve().parent
work=base.parents[3]
grid=work/'hex-final31/grid'
def read(p):return json.loads(p.read_text('utf-8-sig'))
def digest(p):return sha256(p.read_bytes()).hexdigest()
pin=read(grid/'GridPin.json')
assert digest(Path(pin['manifest']))==pin['sha256']
manifest=read(Path(pin['manifest']))
assert manifest['revision']==pin['revision'] and manifest['toolchain']=='4.37.0'
assert digest(grid/'UnitGrid31.lean')==manifest['source']['UnitGrid31.lean']
for name,h in manifest['lib'].items():
    assert digest(Path(pin['project_lib'])/name)==h, name
checked=work/'lean-research-engine/.data/projects/checked'
ev=dict(import_revision=pin['revision'],hashes_checked=len(manifest['lib']))
def check(folder,mod,logfile,libs,total):
    src=folder/(mod+".lean")
    h=digest(src)
    cap,=checked.glob("*/"+h+"/receipt.json")
    rec=read(cap)
    assert rec["module"]==mod and rec["libraries"]==libs and rec["sha256"]==h and Path(rec["source"])==src
    for name,d in rec["parts"].items():assert digest(cap.parent/name)==d
    log=folder/logfile
    text=log.read_text("utf-8-sig")
    assert "error" not in text and "sorryAx" not in text
    names=re.findall(r"^'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",text,re.M)
    assert len(names)==total
    ev[mod]=dict(source_sha=h,receipt=str(cap),receipt_sha=digest(cap),parts=rec['parts'],log=log.name,log_sha=digest(log),checked=names,libs=libs)
    return str(cap.parent)
libs=pin["project_libs"]
disk=check(base,"DiskSeries31","Check1.log",libs,7)
ann=check(base,"Annulus31","Ann1.log",[disk]+libs,4)
circle=check(base.parent/"circle","CircleMean31","Check3.log",[],7)
assert read(base.parent/"circle/CircleMean31-Libs.json")==[circle]
libs=[ann,circle,disk]+libs
cum=check(base,"Cumulative31",sys.argv[1],libs,5)
libs=[cum]+libs
assert read(base/"ConsumerLibs.json")==libs
obs=check(base,"Observed31","Obs1.log",libs,4)
ev["consumer_libs"]=[obs]+libs
print(json.dumps(ev,indent=2))

