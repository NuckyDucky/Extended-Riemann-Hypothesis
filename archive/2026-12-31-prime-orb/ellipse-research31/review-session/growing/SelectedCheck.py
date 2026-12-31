"""Compare dyadic selector trials to independent level brackets, including incorrect high counts."""
from fractions import Fraction
from pathlib import Path
from flint import acb,arb,ctx
import json,hashlib
assert __debug__
base=Path(__file__).resolve().parent
ctx.dps=400
def sha(path):return hashlib.sha256((base/path).read_bytes()).hexdigest()
def load(path):return json.loads((base/path).read_text(encoding='utf-8-sig'))
def radius(s):
    v=Fraction(s)
    return arb(v.numerator)/v.denominator
def level(t):
    a=t/t.sinh()
    return (1-a*a).sqrt()*t.cosh()+a.asin()
def bracket(j):
    f=arb.pi()*(j+1)
    lo,hi=arb(1),arb(6)
    for _ in range(740):
        t=(lo+hi)/2
        if level(t)<f:lo=t
        elif level(t)>f:hi=t
        else:raise ArithmeticError
    assert level(lo)<f<level(hi)
    t=lo.union(hi)
    u=acb(t.cosh()*(1-(t/t.sinh())**2).sqrt(),t)
    assert (u.cos()-(-1)**(j+1)*u).contains(0)
    return u
u=[bracket(j) for j in range(19)]
rad=[(-2*z.arg()).exp() for z in u]
assert all(a<b for a,b in zip(rad,rad[1:]))
def count(s):
    v=radius(s)
    assert 0<v<rad[-1] and all(y<v or y>v for y in rad)
    return sum(int(y<v) for y in rad)
files=['Select640.json','Select760.json']
v,w=[load(q) for q in files]
for dat in [v,w]:
    assert dat['script']==sha('Select.py') and dat['dependency']==sha('Causal.py')
    assert dat['data']==sha('data/All.json') and dat['scoring']==sha('../quadrature/Errors.json')
    assert len(dat['results'])==5
rows=[]
for a,b in zip(v['results'],w['results']):
    k=a['estimated_bands']
    assert all(a[q]==b[q] for q in ('M','estimated_bands','higher','count_tests'))
    assert [count(z) for z in k]==[1,1,2,2]
    assert len(a['rows'])==len(b['rows'])==2
    vals=[]
    for x,y in zip(a['rows'],b['rows']):
        assert x['R']==y['R'] and x['degree']==y['degree']
        assert all(arb(x[k]).overlaps(arb(y[k])) for k in ('phase_error','jump_error','combined_error'))
        assert acb(*x['coordinate']).overlaps(acb(*y['coordinate']))
        assert abs(acb(*x['coordinate'])-u[1]).overlaps(arb(x['combined_error']))
        vals.append(dict(R=x['R'],degree=x['degree'],true_count=count(x['R']),combined=x['combined_error']))
    rows.append(dict(endpoint=a['M'],bands=k,estimates=vals))
assert [r['estimates'][1]['true_count'] for r in rows]==[17,15,13,12,12]
print(json.dumps(dict(checker=sha(Path(__file__).name),inputs={f:sha(f) for f in files},rows=rows),indent=2))
