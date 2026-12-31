"""Read-only independent assembly and capture checks, no Lean invocation."""
from hashlib import sha256
from pathlib import Path
import json,re
from collections import Counter
if not __debug__:
    raise RuntimeError("no -O")
root=Path(__file__).resolve().parent.parent
core=root/'core'
def txt(p):return p.read_text('utf-8-sig')
def load(p):return json.loads(txt(p))
def hashfile(p):return sha256(p.read_bytes()).hexdigest()
src=core/'Sharp31.lean'
sha='d778809cd7f911bdb6f7a0e802fe7a6f56ecd15826abb751a583c0df7d4120d9'
assert hashfile(src)==sha
s=txt(src)
manifest=load(core/'Inputs.json')
assert len(manifest)==7
segments=[]
headers=[]
seen={}
for n,expected in manifest.items():
    path=root/(n+'.lean')
    assert hashfile(path)==expected,(n,hashfile(path),expected)
    lines=[]
    skip=False
    for ln in txt(path).splitlines():
        if ln.startswith('import '):
            if ln not in headers:headers.append(ln)
            continue
        if n.startswith('finite/') and ln.startswith('theorem row_identity '):
            skip=True
        if ln=='namespace Short':
            skip=False
        if skip:continue
        if any(ln.startswith('def '+k+' ') for k in 'normRow row mean len shift hi lo'.split()):
            key=ln.split()[1]
            norm=''.join(ln.split())
            if key in seen:
                assert seen[key]==norm
                lines.append('')
                continue
            seen[key]=norm
        lines.append(ln)
    segments.append('/- From '+n+'.lean -/'+'\n'+'\n'.join(lines).strip()+'\nend\n')
rebuilt='\n'.join(headers)+'\n\n'+'\n'.join(segments)+'\n'+txt(core/'Conclusion.txt')
assert rebuilt==s
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',s)
log=txt(core/'Check2.log')
assert 'error:' not in log and 'Lean (version 4.37.0' in log
reports=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M)
names=re.findall(r'^#print axioms (\S+)',s,re.M)
assert len(names)==len(reports)
for n,(q,axioms) in zip(names,reports):
    assert q.endswith('.'+n) and set(axioms.split(', '))<={'propext','Classical.choice','Quot.sound'}
assert 'E31.residue_l1' in dict(reports)
w=load(core/'Workflow.json')
assert w['receipt']['state']=='matched' and w['source_sha256']==sha
cap=Path(w['evidence']['capture'])
assert hashfile(cap)==w['receipt']['sha256']
r=load(cap)
assert r['sha256']==sha and Path(r['source']).samefile(src)
assert r['libraries']==load(core/'Libs.json')==load(root/'crt/Links.json')['project_libs']+load(root.parent/'ellipse-inverse30/Libs.json')
manifestpath=Path(w['evidence']['build_receipt_manifest'])
mf=load(manifestpath)
assert mf['source']=={'Sharp31.lean':sha} and mf['artifacts']==r['parts']
assert mf['revision']==w['receipt']['pin'] and mf['toolchain']=='4.37.0'
h=r['parts']['Sharp31.olean']
ol=cap.parent/'Sharp31.olean'
pool=manifestpath.parent.parent/'objects437'/h[:2]/h
assert hashfile(ol)==h==hashfile(pool)
binding={}
for name in ('EllipseCycle','EllipseLattice','EllipseCRT30'):
    hits=[Path(p)/(name+'.olean') for p in r['libraries'] if (Path(p)/(name+'.olean')).exists()]
    assert hits
    binding[name]=[dict(path=str(p),sha256=hashfile(p)) for p in hits]
out=dict(source=sha,receipt=hashfile(cap),pin=mf['revision'],manifest=hashfile(manifestpath),object=h,source_matches_assembly=True,
    pool_sha_matched=True,raw_capture_samefile_pool=ol.samefile(pool),pool_hardlinks=pool.stat().st_nlink,
    input_shas=manifest,conclusion=hashfile(core/'Conclusion.txt'),log=hashfile(core/'Check2.log'),
    checked_reports=len(reports),report_distribution=dict(Counter(v for k,v in reports)),
    import_bindings=binding,workflow_state=w['state'],safe_to_start_audit=w['safe_to_start_audit'])
print(json.dumps(out,indent=2))

