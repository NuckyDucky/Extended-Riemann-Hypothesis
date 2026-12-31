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
mean=base.parent/'mean'
libs=read(mean/'ObservedLibs.json')
evidence=read(mean/'VerifiedAll.json')
assert libs==evidence['consumer_libs'] and libs[-2:]==pin['project_libs']
for lib,mod in zip(libs,['Observed31','Cumulative31','Annulus31','CircleMean31','DiskSeries31']):
    assert digest(Path(lib)/'receipt.json')==evidence[mod]['receipt_sha']
    assert digest(Path(lib)/(mod+'.olean'))==evidence[mod]['parts'][mod+'.olean']
prior=read(base/'Verified.json')
assert prior['source_sha']==digest(base/'Unified31.lean')
assert prior['receipt_sha']==digest(Path(prior['receipt']))
assert prior['parts']['Unified31.olean']==digest(Path(prior['consumer_libs'][0])/'Unified31.olean')
assert prior['consumer_libs'][1:]==libs
libs=prior['consumer_libs']
src=base/'UnitDisk31.lean'
h=digest(src)
cap,=(work/'lean-research-engine/.data/projects/checked').glob('*/'+h+'/receipt.json')
rec=read(cap)
assert rec['libraries']==libs and rec['sha256']==h and Path(rec['source'])==src
for name,d in rec['parts'].items():assert digest(cap.parent/name)==d
log=base/sys.argv[1]
text=log.read_text('utf-8-sig')
assert 'error' not in text and 'sorryAx' not in text
names=re.findall(r"^'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]",text,re.M)
assert len(names)==src.read_text('utf-8-sig').count('#print axioms')>0
out=dict(import_pin=pin['revision'],library_hashes_checked=len(manifest['lib']),receipt=str(cap),receipt_sha=digest(cap),source_sha=h,parts=rec['parts'],log=log.name,log_sha=digest(log),checked=names,consumer_libs=[str(cap.parent)]+rec['libraries'])
print(json.dumps(out,indent=2))

