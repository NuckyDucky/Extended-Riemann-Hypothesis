"""Independent source, log and captured-library comparison. No Lean invocation."""
import json,re
from hashlib import sha256
from pathlib import Path
if not __debug__: raise RuntimeError('assertions required')
root=Path(__file__).resolve().parent.parent
proj=root.parent/'lean-research-engine/.data/projects'
def txt(p):return p.read_text('utf-8-sig')
def load(p):return json.loads(txt(p))
def digest(p):return sha256(p.read_bytes()).hexdigest()
def bindings(lib,mod):
    hits=[(i+1,Path(p)/(mod+'.olean')) for i,p in enumerate(lib) if (Path(p)/(mod+'.olean')).is_file()]
    assert hits,mod
    hashes={digest(p) for _,p in hits}
    assert len(hashes)==1,(mod,hits,hashes)
    return dict(indices=[i for i,_ in hits],sha256=hashes.pop(),one_file=all(p.samefile(hits[0][1]) for _,p in hits))
spec={
 'Joint31':('joint','Check1','State'),
 'Sharp31':('core','Check2','Workflow'),
 'CubeBase31':('cube','Base2','CubeBase31-State'),
 'Cube31':('cube','Full2','Cube31-State'),
 'Mixture31':('cube','Mix1','Mixture31-State'),
 'Mass31':('mass','Check2','Receipt'),
 'Eps31':('eps','Check3','Receipt'),
 'Box31':('harmonic','Check-3','Workflow'),
 'Deletion31':('delete','Check3','DeletionWorkflow'),
 'FreeMask31':('delete','Mask3','MaskWorkflow'),
 'SignedDeletion31':('delete','Signed2','SignedWorkflow')}
libs=load(root/'joint/Libs.json')
assert len(libs)==15
assert libs[6:11]==load(root.parent/'ellipse-inverse30/Libs.json')
assert [Path(x).name for x in libs[:6]]==[
 'd61f456043b18598c67ec4aa762a6145dfdd9451137280f9ea671bd4212ef4ab',
 '265cc2ba7fd844a6f034dd8c06d99361a0e8d430be26b2cec6213deb976c64d4',
 'cebee5c06f6bf123174a48910e12262a70d6daa2926739519cfb4ca5933b7785',
 '748f1b59bcb6af06886967ec8f062757efb49673cbee24d2f86758f805c7a603',
 '50a36233080de01fa586aeb9de52b5e2a5122a192ea9fe498b8ec9321a0650d6',
 'b7a48cdca70517a7c136c059678826b70eca0524af4d87cb30da3f30486ef587']
mods={}
for m,(folder,logname,meta) in spec.items():
    base=root/folder
    src=base/(m+'.lean')
    log=base/(logname+'.log')
    w=load(base/(meta+'.json'))
    h=digest(src)
    t=txt(src)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',t),m
    imports=[v for v in re.findall('^import (\\S+)',t,re.M) if not v.startswith('Mathlib.')]
    rec=proj/'checked'/sha256(str(src).lower().encode()).hexdigest()/h/'receipt.json'
    c=load(rec)
    assert c['sha256']==h and c['module']==m and Path(c['source']).samefile(src)
    ol=m+'.olean'
    obj=rec.parent/ol
    oh=digest(obj)
    assert c['parts']=={ol:oh}
    pool=proj/'objects437'/oh[:2]/oh
    if pool.exists():assert digest(pool)==oh
    pin=None
    if meta=='Receipt':
        assert c==w
        pin={'Mass31':'22ea2a5ca1b26b65c1fa53644f4a60ed46812efbb5e3d65393f91b8867484ea5',
             'Eps31':'e518f4027704d904d87c23f360417176e9b19c2f157910649666999a8b19b3c7'}[m]
    elif meta=='State':
        pin=w['projects'][0]['receipt_revision']
        assert pin=='64a74ee34e25c49a5593367da32838994669be96ef249fc783310f0e2d5bb611'
        assert w['projects'][0]['module']['source_sha256']==h=='7e4addf85259fff47b3f0480a022a3bea0c4b892446c619ab08f39f4875a8536'
        assert c['libraries']==libs
        assert imports==['Sharp31','Mass31','Cube31','Mixture31','SignedDeletion31']
    else:
        pin=w['receipt']['pin']
        assert w['receipt']['state']=='matched' and w['source_sha256']==h
        assert w['receipt']['sha256']==digest(rec) and Path(w['evidence']['capture']).samefile(rec)
    merged={'cube':'577c574abac61953b13a5803ba9a900ae2e68f151ae54e59755e73409ea6aacd',
            'delete':'0f7a11b81cf5e37b976c43612bbd1d7799e8122764f8bd08d32086e491208723'}.get(folder,pin)
    for rev in {pin,merged}:
        mf=load(proj/'manifests'/(rev+'.json'))
        assert mf['revision']==rev and mf['toolchain']=='4.37.0'
        assert mf['manifest_pin']=='f021e02126275669b93ee8913ba5cc762c94c248d0e52f3886fa2e9caf5c6e20'
        assert mf['store_pin']=='be0ef4d58e665037d1ab815ab6dc2279a183e3dabf18ed403ea6749d213024c3'
        assert mf['source'][src.name]==h and mf['artifacts'][ol]==oh and pool.is_file()
        assert mf['evidence_files'][m+'/0-receipt.json']==digest(rec)
        assert digest(proj/'evidence'/digest(rec)[:2]/digest(rec))==digest(rec)
    lg=txt(log)
    assert 'Lean (version 4.37.0' in lg and 'error:' not in lg
    reps=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",lg,re.M)
    names=re.findall(r'^#print axioms (\S+)',t,re.M)
    assert len(names)==len(reps)>0,m
    for name,(q,axs) in zip(names,reps):
        assert (q==name or q.endswith('.'+name)) and set(axs.split(', '))<={'propext','Classical.choice','Quot.sound'},(m,name,q,axs)
    if folder=='cube':
        ce=load(base/'Evidence.json')['results'][m]
        assert ce['log_sha256']==digest(log) and ce['source_sha256']==h and ce['receipt']==digest(rec)
    if folder=='delete':
        de=load(base/'Verified.json')[m]
        assert de['log']==digest(log) and de['source']==h and de['captured']==digest(rec)
    direct={}
    for i in imports:
        own=bindings(c['libraries'],i)
        upstream=bindings(libs,i)
        assert own['sha256']==upstream['sha256']
        direct[i]=own
    hits=None if m=='Joint31' else bindings(libs,m)
    if hits:
        assert hits['sha256']==oh
        hits['first_samefile_pool']=pool.exists() and (Path(libs[hits['indices'][0]-1])/ol).samefile(pool)
    mods[m]=dict(source=h,log_sha256=digest(log),reports=names,receipt=digest(rec),pin=pin,object=oh,
        merged_pin=merged,pooled=pool.exists(),raw_samefile_pool=pool.exists() and obj.samefile(pool),
        libraries=c['libraries'],imports=direct,in_joint=hits)
out=dict(checker=digest(Path(__file__)),matched_reports=sum(len(v['reports']) for v in mods.values()),
         modules=mods,legacy={m:bindings(libs,m) for m in ['EllipseLattice','EllipseCycle','EllipseCRT30','EllipseInverse']})
print(json.dumps(out,indent=2))

