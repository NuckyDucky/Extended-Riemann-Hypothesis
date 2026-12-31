"""Keep inputs and original receipts intact. Recheck exact declarations in a single module."""
from pathlib import Path
from hashlib import sha256
import re,sys
here=Path(__file__).resolve().parent
base=here.parent
sets={'Ring529':{
 'RamifiedRing31/RamifiedRing31.lean':'9befce90c63c856752a6804cef20c0bac0d39b6d9ed8f6b1930b9a61c70e9bf6',
 'Residues529/Residues529.lean':'dd1fdadfe3c47cce7bda73e66dc97f15813a3edf1bd0ab147859117901c3c5ad',
 'Compare31/Ring529.lean.in':None},
 'Lift31':{
 'RamifiedRing31/RamifiedRing31.lean':'9befce90c63c856752a6804cef20c0bac0d39b6d9ed8f6b1930b9a61c70e9bf6',
 'Compare31/Cardano31.lean':'50557cee8e1f09c59a3837d7a9f210787d42f4878f17b94df938e075040b3cda',
 'Compare31/Lift.lean.in':None},
 'LocalAction31':{
 'Inertia31/Orbit23.lean':'175401fed93c591675a4b89128b33cf1b8e0967a1f9c249fa885e82e7fe5071e',
 'SignedPlane31/SignedPlane31.lean':'ce4108498fa224332c59d66f3fe7d5322a26b44d91de502d352f2606a4a67518',
 'Projection31/Projection31.lean':'9d6b14af4d25576703e3200e88cc1fdcac3d245d9aa26eabaa5adae71d2bce32',
 'Compare31/LocalAction.lean.in':None}}
def build(name):
    imports={}
    blocks=[]
    for path,expected in sets[name].items():
        raw=(base/path).read_bytes()
        if expected and sha256(raw).hexdigest()!=expected: raise ValueError(path)
        src=raw.decode('utf-8-sig').replace('\r\n','\n').strip()
        for dep in re.findall(r'^import .+$',src,re.M):
            imports[dep.strip()]=None
        src=re.sub('^import .+$','',src,flags=re.M).strip()
        if path in ['SignedPlane31/SignedPlane31.lean','Projection31/Projection31.lean']:
            src='section\nattribute [local instance 3000] instDecidableEqFin Matrix.decidableEq\n'+src+'\nend'
        if path=='Residues529/Residues529.lean':
            src='section\nattribute [local instance 3000] ZMod.decidableEq\n'+src+'\nend'
        blocks.append('/- '+path+' -/\n'+src)
    data=('\n'.join(imports)+'\n\n'+'\n\n'.join(blocks)+'\n').encode()
    target=here/(name+'.lean')
    if '--write' in sys.argv:
        if target.exists() and target.stat().st_nlink!=1: raise ValueError(target)
        target.write_bytes(data)
    assert data==target.read_bytes()
    print(target.name,sha256(data).hexdigest())
if __name__=='__main__':
    build(sys.argv[1])
