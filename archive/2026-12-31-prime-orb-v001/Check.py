"""Verify this snapshot with Python 3.10+ and the standard library."""
from pathlib import Path, PureWindowsPath
from hashlib import sha256
import json, collections
if not __debug__: raise RuntimeError('Run without -O')
root=Path(__file__).resolve().parent
def digest(f):return sha256(f.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text(encoding="utf-8-sig"))
def match(p,sha):
    assert root in p.resolve().parents and p.is_file() and digest(p)==sha, p
manifest=(root/'SHA256SUMS').read_text('utf-8').splitlines()
paths=set()
for line in manifest:
    sha,path=line.split('  ',1)
    assert path not in paths
    paths.add(path)
    match(root/path,sha)
print(len(paths),'file hashes verified')
evidence=load(root/'Evidence.json')
current={p:s for p,s,r in evidence['current']}
historical=dict(evidence['historical'])
sources=set(current.values())|set(historical.values())
for p,s in historical.items(): match(root/p,s)
receipts={}
for f in (root/'receipts').glob('*.json'):
    assert digest(f)==f.stem
    a=load(f)
    assert a['sha256'] in sources and a['module']+'.olean' in a['parts']
    receipts[f.stem]=a
for path,s,r in evidence['current']:
    match(root/path,s)
    a=receipts[r]
    assert a['sha256']==s and a['module']==Path(path).stem
    assert PureWindowsPath(a['source']).as_posix().endswith('/'+path)
assert set(current)=={t for t in paths if t.endswith('.lean') and not t.startswith('history/')}
print(len(current),'current Lean paths,',len(set(current.values())),'distinct current sources,',len(historical),'historical sources,',len(receipts),'receipts')
orb=root/'orb-lean31'
runs=0
for p in orb.rglob('*.log.json'):
    a=load(p)
    match(p.with_suffix(''),a['log_sha256'])
    if a.get('checked'):
        assert a['sha256'] in sources and a['exit_code']==0
        assert any(r['sha256']==a['sha256'] and r['source']==a['file'] for r in receipts.values())
        runs+=1
print(runs,'successful Orb check records matched, including earlier versions')
e=root/'ellipse-research31'
idx=load(e/'index/Index.json')
assert not idx['issues']
seen=set()
kinds=collections.Counter()
for unit in idx['units']:
    sha=unit['source_sha256']
    if unit['current']:
        match(e/unit['source'],sha)
        if sha not in seen:
            seen.add(sha)
            kinds.update(d['kind'] for d in unit['declarations'])
    else:assert sha in historical.values()
    assert unit['checks']
    for t in unit['checks']:
        r=receipts[t['receipt_sha256']]
        assert r['sha256']==sha and r['parts']==t['parts'] and r['libraries']==t['libraries']
        assert idx['logs'][t['log']]['status']=='matched'
for f,L in idx['logs'].items():match(e/f,L['sha256'])
assert kinds==idx['totals']['current_unique']['kinds']
assert (len(seen),kinds['theorem'],kinds['lemma'])==(76,923,5)
status=load(e/'matrix/Status31.json')
match(e/'matrix/Status31.py',status['script'])
for a in status['full_audits']+status['credits']+status['awaiting']:match(e/a['file'],a['sha'])
for row in status['full_audits']:
    a=load(e/row['file'])
    assert a['scope']=='full' and a['graph_complete'] and not a['truncated'] and a['missing_count']==0
    assert a['axiom_policy']==a['graph_axiom_policy']=='pass'
    assert a['required_status'] in ('found','not_requested') and not a.get('forbidden_hits')
    assert all(a.get(k)==row[k] for k in ('name','revision','graph_sha256','reached'))
assert len(status['full_audits'])==41 and len(status['awaiting'])==6
assert sum(t['points'] for t in status['credits'] if t['state']=='awarded')==status['points']==32
a=load(e/'matrix/missing-signal-audit.json')
assert a['name']=='SuperZeta.UnitGrid31.missing_recovery' and a['reached']==59470 and len(a['required_hits'])==5
print('Ellipse index matched. 76 modules, 923 theorem declarations, 5 lemmas, 41 full audits, 6 deferred. Missing-root audit reached 59470 names.')
b=e/'review-session/growing/reverse-test'
for name in ['Checked','Run640','Run760']:
    data=load(b/(name+'.json'))
    for f,h in data['files'].items():match(b/f,h)
    if name.startswith('Run'):
        assert data['dps']==int(name[3:]) and len(data['trials'])==10
rows=load(b/'Checked.json')['rows']
assert len(rows)==10 and {(x['case'],x['M']) for x in rows}=={(c,m) for c in 'ABCDE' for m in (203,320)}
assert all(x['phase_match']==(x['case'] in 'ACD') for x in rows)
print('Ten blind experiment records verified, including both controls at both heights.')
for x in load(root/'slotlinks31/Proofs.json'):
    f=root/'slotlinks31'/x['part']
    match(f/x['log'],x['log_sha256'])
    match(f/(x['module']+'.lean'),x['sha256'])
print('Snapshot integrity passed. No compiler, new graph extraction or numerical refitting was run.')
