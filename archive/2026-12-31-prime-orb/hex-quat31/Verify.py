"""Validate frozen evidence. Optional argument is a separate output of Run.ps1."""
from pathlib import Path
import re, sys, hashlib, json
if not __debug__: raise RuntimeError("Enable assertions")
B=Path(__file__).resolve().parent
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p): return json.loads(Path(p).read_text(encoding='utf-8-sig'))
def text(p): return Path(p).read_text(encoding='utf-8-sig').splitlines()
def pin(p):
    v=load(p)
    assert sha(v['manifest'])==v['sha256']
    m=load(v['manifest'])
    assert m['revision']==v['revision'] and v['toolchain']=='4.37.0'
    return v,m
tools=[]
for p,mods in [('GridLink',['UnitGrid31','RawHankel31']),('PiPaint',['PiPaint']),('TwinPaint',['TwinPaint'])]:
    v,m=pin(B/(p+'.json'))
    pool=Path(v['manifest']).parents[1]/'objects437'
    for name in mods:
        k=name+'.olean'
        h=m['lib'][k]
        f=Path(v['project_lib'])/k
        assert f.samefile(pool/h[:2]/h) and sha(f)==h
        tools.append(name)
    if p=='GridLink': grid=m['lib']
    if p=='PiPaint': paint=m['lib']
shared=grid.keys()&paint.keys()
assert all(grid[k]==paint[k] for k in shared)
standard={'Quot.sound','propext','Classical.choice'}
receipts={}
for d,mod,log,n in [(B,'SpinGrid31','SpinGrid31-3.log',9),(B/'pivot','QuaternionPivot31','Check2.log',3)]:
    w=load(d/'Workflow.json')
    a,m=pin(d/'Artifacts.json')
    e=w['evidence']
    assert w['receipt']['state']=='matched' and w['receipt']['pin']==a['revision']
    assert sha(e['receipt'])==w['receipt']['sha256']
    r=load(e['receipt'])
    assert r==load(e['capture'])
    assert sha(d/(mod+'.lean'))==w['source_sha256']==r['sha256']==m['source'][mod+'.lean']
    assert w['module']==r['module']==mod
    assert r['libraries']==(load(B/'Inputs.json') if d==B else [])
    k=mod+'.olean'
    obj=Path(a['artifact_path'])/k
    h=r['parts'][k]
    assert sha(obj)==m['artifacts'][k]==h and obj.samefile(pool/h[:2]/h)
    lines=text(d/log)
    assert '8ace68f13a4e75a6379035dc8cb6366221ca8c1d' in lines[0]
    assert not any(re.search(r': error|: warning|sorryAx',s) for s in lines)
    reports=[s for s in lines if 'depends on axioms: ' in s]
    assert len(reports)==n
    assert all(set(s.split('[')[-1][:-1].split(', '))==standard for s in reports)
    receipts[mod]=dict(sha256=r['sha256'],object=h,pin=a['revision'],reports=n,
                       audit_ready=w['safe_to_start_audit'],audits={})
    for f in d.glob('*Audit.json'):
        u=load(f)
        assert w['safe_to_start_audit'] and u['revision']==w['loaded']['revision']
        assert u['graph_sha256']==w['graph']['sha256'] and u['graph_complete']
        assert u['missing_count']==0 and not u['forbidden_hits'] and not u['truncated']
        assert set(u['graph_axioms'])==standard and u['graph_axiom_policy']=='pass'
        assert u.get('required_status') in ('found','not_requested',None)
        receipts[mod]['audits'][u['name']]=u['reached']
for x,y in [('asym/Checks','asym/Checks960'),('numeric/Packed640','numeric/Packed960')]:
    a,b=[load(B/(s+'.json')) for s in [x,y]]
    assert (a.pop('dps'),b.pop('dps'))==(640,960) and a==b
    assert a['GridBalls_sha256']==sha(B.parent/'hex-final31/GridBalls.py')
    if 'interpolation' in a:
        assert len(a['interpolation'])==6
        for row in a['interpolation']+a['rows']:
            assert all(row['odd_coordinates_nonzero']) and len(set(row['winners']))==1 and None not in row['winners']
    else:
        assert sum(len(row['tests']) for row in a['rows'])==42
D=B/'direct'
c=load(D/'Comparison.json')
assert c['measurement_sha256']==sha(D/'Measured.json')
assert c['integral_overlaps']==168 and len(c['results'])==25
assert all(row[k]['k']>0 for row in c['results'] for k in ('complex','pi','e'))
assert c['results'][-1]['pi']['k']==17
assert load(D/'Paint.json')['quaternion_comparisons']==50
alias=load(D/'Alias.json')
assert len(alias['records'])==10
assert all(z['pi']==z['e']==z['joint']==z['modulation']+alias['baseline'] for z in alias['records'])
assert load(B/'hankel/Exact.json')['finite_recoveries']==12 and load(B/'Axes.json')['calibrated_nodes']==12
assert 'passed' in text(B/'alternate/Exact.log')[-1]
if len(sys.argv)>1:
    alt=Path(sys.argv[1])
    for f in D.glob('*.json'):
        assert load(f)==load(alt/f.name), f.name
    assert load(B/'hankel/Exact.json')==load(alt/'Exact.json')
    assert load(B/'Axes.json')==load(alt/'Axes.json')
    assert text(B/'alternate/Exact.log')==text(alt/'Alternate.log')
print(json.dumps(dict(receipts=receipts,imports=tools,shared_objects_matching=len(shared),
    repeated_numerical_records=42,integral_overlaps=c['integral_overlaps'],comparisons=25,
    alias_cases=10,ordered_paint_checks=50,independent_rerun=len(sys.argv)>1),indent=2))

