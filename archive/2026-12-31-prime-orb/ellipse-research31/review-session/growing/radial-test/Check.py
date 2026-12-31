"""Check the saved 640- and 760-digit runs against each other and current inputs."""
from pathlib import Path
import json,hashlib,sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parents[3]/'orb-integrated30/oldpy'))
from flint import arb,acb,ctx
if not __debug__:raise RuntimeError("Assertions must remain enabled")
ctx.dps=260
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text(encoding='utf-8-sig'))
paths=[root/'Run640.json',root/'Run760.json']
a,b=[load(p) for p in paths]
for d,n in [(a,640),(b,760)]:
    assert d['digits']==n and d['R']==1 and d['degree']==6 and d['B']=='exp(q)'
    assert d['script']==sha(root/'Radial.py')
    assert d['data']==sha(root.parent/'data/All.json')
    assert d['reference']==sha(root.parent.parent/'quadrature/Errors.json')
    assert len(d['rows'])==6
assert acb(*a['q0']).overlaps(acb(*b['q0']))
summary=[]
for j,(x,y) in enumerate(zip(a['rows'],b['rows'])):
    assert x['M']==y['M']==[153,203,320][j%3]
    assert x['model']==y['model']==('2+iq' if j<3 else '1-q/q0')
    assert x['first_two_labels']==y['first_two_labels']==([0,1] if j<3 else [1,2])
    assert x['index']==y['index']==1 and x['slot']==y['slot']==int(j<3)
    assert acb(*x['pole']).overlaps(acb(*y['pole']))
    for k in ['phase','radial','jump','blend']:
        assert acb(*x['estimates'][k]).overlaps(acb(*y['estimates'][k]))
        assert arb(x['errors'][k]).overlaps(arb(y['errors'][k]))
    summary.append(dict(model=x['model'],M=x['M'],labels=x['first_two_labels'],errors=x['errors']))
print(json.dumps(dict(passed=True,digests={p.name:sha(p) for p in paths},
    matched_poles=len(summary),matched_complex_estimates=4*len(summary),matched_distances=4*len(summary),
    rows=summary),indent=2))
