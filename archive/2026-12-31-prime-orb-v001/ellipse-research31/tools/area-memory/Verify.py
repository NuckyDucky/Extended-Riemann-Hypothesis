from pathlib import Path
from hashlib import sha256
import json,re
root=Path(__file__).resolve().parent
area=root.parent/'area-lean'
checked=root.parents[2]/'lean-research-engine/.data/projects/checked'
def load(p):return json.loads(p.read_text('utf-8-sig'))
def sha(p):return sha256(p.read_bytes()).hexdigest()
assert __debug__
pin=load(area/'Links.json')
assert sha(Path(pin['manifest']))==pin['sha256']
manifest=load(Path(pin['manifest']))
libs=load(area/'TiltRead31-Libs.json')
for lib,mod in zip(libs,['TiltRead31','DivisorPair31','PairedArea31']):
    assert sha(area/(mod+'.lean'))==manifest['source'][mod+'.lean']
    assert sha(Path(lib)/(mod+'.olean'))==manifest['artifacts'][mod+'.olean']
evidence={'import_pin':pin['revision']}
for mod,log,count in [('AreaMemory31','Check1.log',11),('AreaTags31','Tags1.log',2),('AreaCube31','Cube1.log',2)]:
    h=sha(root/(mod+'.lean'))
    cap,=checked.glob('*/'+h+'/receipt.json')
    rec=load(cap)
    assert rec['libraries']==libs and rec['sha256']==h and rec['module']==mod
    for part,d in rec['parts'].items():assert sha(cap.parent/part)==d
    text=(root/log).read_text('utf-8-sig')
    assert 'error' not in text and 'sorryAx' not in text
    names=re.findall(r"^'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",text,re.M)
    assert len(names)==count
    evidence[mod]={'receipt':str(cap),'receipt_sha':sha(cap),'source_sha':h,'parts':rec['parts'],'log_sha':sha(root/log),'libs':libs,'checked':names}
    libs=[str(cap.parent)]+libs
evidence["consumer_libs"]=libs
print(json.dumps(evidence,indent=2))

