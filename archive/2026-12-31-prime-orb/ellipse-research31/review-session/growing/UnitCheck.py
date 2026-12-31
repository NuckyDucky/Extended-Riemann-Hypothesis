"""Compare both unweighted prefix fits, their errors, and direct residual bounds."""
from pathlib import Path
import json,hashlib
from flint import arb,acb,ctx
ctx.dps=400
assert __debug__
p=Path(__file__).resolve().parent
load=lambda name: json.loads((p/name).read_text(encoding='utf-8-sig'))
sha=lambda name:hashlib.sha256((p/name).read_bytes()).hexdigest()
low,high=[load(f) for f in ('Unit640.json','Unit760.json')]
for a in low,high:
    assert a['script']==sha('Unit.py') and a['data']==sha('data/All.json')
    assert a['dependency']==sha('Causal.py') and len(a['trials'])==10
tgt=acb(*next(x['reference'] for x in load('../quadrature/Errors.json') if x['index']==1))
rows=[]
n=0
for a,b in zip(low['trials'],high['trials']):
    assert a['degree']==b['degree'] and a['height']==b['height']
    assert a['degree']==len(a['modes'])==len(b['modes'])
    for x,y in zip(a['modes'],b['modes']):
        n+=1
        assert x['j']==y['j']
        for k in ('phase','combined'):
            assert acb(*x[k]).overlaps(acb(*y[k]))
        for k in ('phase_error','jump_error','combined_error'):
            assert arb(x[k]).overlaps(arb(y[k]))
    x=b['modes'][1]
    Y=acb(*x['combined'])
    d=abs(Y-tgt)
    assert d.overlaps(arb(x['combined_error'])) and d>0
    f=abs(Y.cos()-Y)
    df=abs(-Y.sin()-1)
    assert 0<f and 0<df
    q=f/df
    radius=q*arb('1.0001')
    assert radius<arb('1e-7') and d<radius
    assert f+(abs(Y.imag)+radius).cosh()*radius**2/2<df*radius
    rows.append(dict(M=a['height'],degree=a['degree'],second_error=d.str(12),
        direct_equation_radius=radius.str(12),last_error=b['modes'][-1]['combined_error']))
assert n==60
print(json.dumps(dict(files={f:sha(f) for f in ('Unit640.json','Unit760.json','UnitCheck.py')},
    paired=n,direct_cosine_tests=len(rows),results=rows),indent=2))
