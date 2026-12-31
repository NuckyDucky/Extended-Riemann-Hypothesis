"""Recheck the four local Lean sources, logs, libraries and captured objects. Read only."""
import json, re
from pathlib import Path
from hashlib import sha256

if not __debug__:
    raise RuntimeError('Do not use -O')
root=Path(__file__).resolve().parent

def read(p):
    return json.loads(Path(p).read_text('utf-8-sig'))

def hashfile(p):
    return sha256(Path(p).read_bytes()).hexdigest()

records={}
for mod, flow, log, libs, report_count in [
    ('Exclusive31','Flow1.json','Check2.log','../double/ConsumerLibs.json',17),
    ('Start31','StartWorkflow.json','A4.log',None,8),
    ('Geometry31','GeoWorkflow.json','Geo2.log','GeoLibs.json',4),
    ('Steps31','Flow1.json','Check1.log','Libs.json',10)]:
    base=root if mod=='Exclusive31' else root/'steps'
    f=base/(mod+'.lean')
    w=read(base/flow)
    assert w['module']==mod and w['receipt']['state']=='matched'
    cap=Path(w['evidence']['capture'])
    r=read(cap)
    assert r['module']==mod and Path(r['source']).samefile(f)
    assert hashfile(f)==r['sha256']==w['receipt']['source_sha256']
    assert hashfile(cap)==w['receipt']['sha256']
    links=read(base/'Links.json')
    mf=Path(links['manifest'])
    m=read(mf)
    assert links['sha256']==hashfile(mf)
    assert m['revision']==links['revision']
    assert m['source'][f.name]==hashfile(f)
    assert m['evidence_files'][mod+'/0-receipt.json']==hashfile(cap)
    assert r['libraries']==(read(base/libs) if libs else [])
    assert all(Path(x).is_dir() for x in r['libraries'])
    obj=mod+'.olean'
    digest=r['parts'][obj]
    assert m['artifacts'][obj]==digest
    path=Path(links['artifact_path'])/obj
    pool=mf.parent.parent/'objects437'/digest[:2]/digest
    assert path.samefile(pool) and pool.stat().st_nlink>=2
    assert hashfile(path)==hashfile(cap.parent/obj)==digest
    report=(base/log).read_text('utf-8-sig').splitlines()
    assert report[0].startswith('Lean (version 4.37.0,') and report[1].startswith('Verified 9 revisions')
    assert len(report)==report_count+2
    assert all(t.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') for t in report[2:])
    src=f.read_text('utf-8-sig')
    labels=re.findall(r'^#print axioms (.+)$',src,re.M)
    assert len(labels)==report_count
    assert all(row.startswith("'E31.Exclusive.") and ('.'+name+"' depends on") in row for name,row in zip(labels,report[2:]))
    assert not re.search(r'\b(?:axiom|native_decide|sorry|admit)\b',src)
    records[mod]=dict(source=hashfile(f),receipt_sha=hashfile(cap),receipt_pin=links['revision'],
        artifact=digest,hardlinks=pool.stat().st_nlink,library_count=len(r['libraries']),
        log=hashfile(base/log),axioms=labels)
assert read(root/'Result.json')['script']==hashfile(root/'Verify.py')
audits={}
for base, mods, checks in [
    (root/'steps',('Steps31','Geometry31','Start31','Exclusive31'),
     ('stage_exact','stage_sharp','stage_upper','stage_lower')),
    (root,('Exclusive31',),('boolean_product','boolean_extract','unique_quotient'))]:
    l=read(base/'Loaded.json')
    assert l['toolchain']=='4.37.0' and hashfile(l['manifest'])==l['sha256']
    for mod in mods:
        obj=Path(l['project_lib'])/(mod+'.olean')
        assert hashfile(obj)==records[mod]['artifact']
    w=read(base/('GraphReady.json' if (base/'GraphReady.json').exists() else 'Flow4.json'))
    assert w['loaded']['revision']==l['revision']
    if w['state']!='complete':
        assert base==root
        audits['Exclusive31']='pending'
        continue
    assert w['graph']['revision']==l['revision']
    assert hashfile(w['evidence']['graph'])==w['graph']['sha256']
    for target in checks:
        a=read(base/(target+'.json'))
        assert a['name']=='E31.Exclusive.'+target and a['revision']==l['revision']
        assert a['graph_sha256']==w['graph']['sha256']
        assert a['graph_complete'] and a['scope']=='full' and a['missing_count']==0
        assert a['graph_source']=='frozen_direct_full' and not a['truncated']
        assert a['required_status']=='found' and a['forbidden_status']=='absent_in_graph'
        assert a['graph_axiom_policy']=='pass'
        assert set(a['graph_axioms'])=={'Classical.choice','propext','Quot.sound'}
        audits[target]=dict(revision=l['revision'],reached=a['reached'],sha256=a['graph_sha256'])
print(json.dumps({'status':'verified','checks':records,
                  'audits':audits,'scope':'Sources, logs, objects and listed pinned graphs. No clean replay.'},indent=2))
