"""Recheck pins, exact source, capture, loaded object identity and full-audit reports."""
from pathlib import Path
from hashlib import sha256
import re,json
if not __debug__: raise RuntimeError("Run without -O")
base=Path(__file__).resolve().parent
def H(p): return sha256(Path(p).read_bytes()).hexdigest()
def J(p): return json.loads(Path(p).read_text('utf-8-sig'))
def verify(folder,name,digest,workflow,log,n):
    root=base/folder
    w=J(root/workflow)
    s=root/(name+'.lean')
    l=J(root/'LoadedLinks.json')
    b=J(root/'Links.json')
    assert w['project']==l['project']==b['project'] and w['module']==name
    e=w['evidence']
    assert H(s)==digest==w['source_sha256']==w['receipt']['source_sha256'] and s.samefile(e['source'])
    assert w['state']=='complete' and w['graph']['state']=='ready' and w['receipt']['state']=='matched'
    assert w['loaded']['matched'] and w['loaded']['revision']==l['revision']==w['graph']['revision']
    assert w['receipt']['pin']==b['revision']
    assert H(e['capture'])==H(e['receipt'])==w['receipt']['sha256']
    c=J(e['capture'])
    assert c['libraries']==J(root/'Libs.json') and c['module']==name and c['sha256']==digest
    assert b['evidence']=='build_receipt' and l['evidence']=='loaded' and b['toolchain']==l['toolchain']=='4.37.0'
    for link in (l,b):
        assert H(link['manifest'])==link['sha256']
        m=J(link['manifest'])
        assert m['source']=={s.name:digest} and m['revision']==link['revision']
    f=name+'.olean'
    obj=Path(l['project_lib'])/f
    h=H(obj)
    assert h==c['parts'][f]==H(Path(e['capture']).parent/f)
    assert obj.samefile(Path(b['artifact_path'])/f)
    assert obj.samefile(Path(l['manifest']).parent.parent/'objects437'/h[:2]/h)
    text=(root/log).read_text('utf-8-sig')
    assert not re.search(r'sorryAx|error|warning:',text)
    reports=re.findall(r"^'E31\.(?:DirectForcing|Forced)\.(\w+)' depends on axioms: \[propext(?:, Classical.choice, Quot.sound)?\]$",text,re.M)
    assert len(reports)==n
    audits={}
    for p in root.glob('*-audit.json'):
        a=J(p)
        assert a['graph_complete'] and a['graph_sha256']==w['graph']['sha256'] and a['revision']==l['revision']
        assert a['missing_count']==a['boundary_count']==0 and not a['truncated']
        assert a['required_status']=='found' and a['forbidden_status']=='absent_in_graph'
        assert a['graph_axiom_policy']==a['axiom_policy']=='pass'
        targets=a['target_paths']['targets']
        assert all(targets[t]['forbidden'] and not targets[t]['reachable'] for t in (
            'PhaseTargets29.ArithmeticBound','PhaseSigned29.WindowBound','PhaseSigned29.StrictSigned',
            'AggregateReceiver.AggregateNoExcess','sorryAx'))
        assert all(not t['circular_count'] for t in targets.values())
        audits[a['name']]=a['reached']
    assert len(audits)==3
    return dict(project=l['project'],source=digest,receipt=b['revision'],revision=l['revision'],object=h,link_count=obj.stat().st_nlink,
                axiom_reports=reports,audits=audits,replayed=l['replayed'])

def capture(folder,name,digest,log,n):
    root=base/folder
    w=J(root/'Workflow.json')
    e=w['evidence']
    assert w['module']==name and H(root/(name+'.lean'))==digest==w['source_sha256']==w['receipt']['source_sha256']
    assert H(e['capture'])==H(e['receipt'])==w['receipt']['sha256']
    c=J(e['capture'])
    assert c['libraries']==J(root/'Libs.json') and c['module']==name and c['sha256']==digest
    f=name+'.olean'
    assert H(Path(e['capture']).parent/f)==c['parts'][f]
    text=(root/log).read_text('utf-8-sig')
    assert not re.search(r'sorryAx|error|warning:',text)
    assert len(re.findall(r"^'E31\.Forced\.(\w+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]$",text,re.M))==n
    return dict(name=name,source=digest,capture=w['receipt']['sha256'],workflow=w['state'],reports=n)
print(json.dumps([
    capture('.','Forced31','d7a9ff4b050980b87f63f35ef689cf5be8d600c404aedb22405a714e92419223','Check2.log',7),
    capture('primitive','Primitive31','26d0097e0b814f3f026372fd586d7bc5ed7a4874d2bea51d82da541063b18857','Check1.log',6),
    verify('direct','DirectDescent31','bbdbf4a352cfeb6609c04c4ba6e9a9fc80d7b3691653329dac976ff1ef3a4846','Workflow.json','Check2.log',10),
    verify('three','PrimeRule31','b9c17d19c9067b5f80db790979c25efafe70d3fff2ba90479b66004f3cc934eb','Workflow.json','Check1.log',6),
    verify('narrow','NarrowFork31','5802a8ba0f7c1a70c7281b300a088242497d0648cf8a3889bc83edbbdbcd08e1','Workflow.json','Check1.log',8)
],indent=2))
