"""Read only engine receipts and audit copies. Export local snapshot to stdout."""
from pathlib import Path
import json,hashlib
assert __debug__
d=Path(__file__).resolve().parent
r=d.parent
def read(f):return json.loads(f.read_text(encoding="utf-8-sig"))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def path(f):return f.relative_to(r).as_posix()
rows={}
def record(t,k,f):
    if t.get('state')!='awarded':return
    assert t.get("points",0)>0
    row={s:t.get(s) for s in ('task','name','actor','points','reviewer','state')}
    row.update(kind=k,file=path(f),sha=sha(f))
    assert t['task'] not in rows or rows[t['task']]['points']==row['points']
    rows[t['task']]=row
for f in [r/'review/SharpReceipt.json',*sorted(d.glob('*-award.json'))]:record(read(f),'bounty',f)
for f in sorted(d.glob('*-milestone.json')):record(read(f),'milestone',f)
for f in [r/'review/SharpApply.json',*sorted(d.glob('*-applied.json'))]:
    for t in (read(f).get('reuse') or {}).get('items',[]):record(t,'reuse',f)
counts={k:sum(t['points'] for t in rows.values() if t['kind']==k) for k in ('bounty','milestone','reuse')}
audits=[]
for f in [r/'review/SharpFull.json',*sorted(d.glob('*-full.json')),*sorted(d.glob('*-audit.json'))]:
    a=read(f)
    if not a.get('graph_sha256') or a.get('scope')!='full':continue
    assert a['graph_complete'] and a['missing_count']==0 and not a['truncated']
    assert a['graph_axiom_policy']=='pass' and a['axiom_policy']=='pass'
    assert a['required_status'] in ('found','not_requested')
    assert a['forbidden_status'] in ('unreachable','absent_in_graph','not_requested')
    row={k:a.get(k) for k in ('name','label','revision','graph_sha256','reached','missing_count','graph_axioms','required_status','required_hits','forbidden_status','flags')}
    row.update(file=path(f),sha=sha(f))
    audits.append(row)
pending=[]
checks=[(tag,d/(tag+'-latest.json'),d/(tag+'-full.json')) for tag in read(d/'NextAudits.json')]
checks.extend((f.name[:-14],f,d/(f.name[:-14]+'-audit.json')) for f in sorted(d.glob('*-workflow.json')))
for tag,f,audit in checks:
    if not f.exists():continue
    w=read(f)
    if w.get('safe_to_start_audit') and audit.exists():
        a=read(audit)
        if a.get('revision')==(w.get('loaded') or {}).get('revision') and a.get('graph_sha256')==(w.get('graph') or {}).get('sha256'):continue
    inv=w.get('inventory') or {}
    row={k:w.get(k) for k in ('name','project','module','state','source_sha256','next_action')}
    row.update(file=path(f),sha=sha(f),reason=inv.get('reason'),deferral=inv.get('deferral') or (w.get('graph') or {}).get('deferral'))
    pending.append(row)
print(json.dumps(dict(points=sum(counts.values()),breakdown=counts,credits=list(rows.values()),
     full_audits=audits,awaiting=pending,script=sha(Path(__file__))),indent=2,ensure_ascii=False))
