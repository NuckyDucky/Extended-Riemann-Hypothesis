"""Validate thresholds, both precision replays, and a matched endpoint comparison."""
from pathlib import Path
from flint import acb,arb,ctx
import json,hashlib
assert __debug__
ctx.dps=760
p=Path(__file__).resolve().parent
def load(f):
    return json.loads((p/f).read_text(encoding='utf-8-sig'))
def sha(f):
    return hashlib.sha256((p/f).read_bytes()).hexdigest()
def S(x):
    return x.str(16)
I=acb(0,1)
pi=arb.pi()
def level(t):
    c=t/t.sinh()
    return t.cosh()*(1-c*c).sqrt()+c.asin()
def root(j):
    lo,hi=arb(1),arb(6)
    rhs=pi*(j+1)
    for step in range(1070):
        t=(lo+hi)/2
        value=level(t)
        if value<rhs:lo=t
        elif value>rhs:hi=t
        else:raise ArithmeticError
    assert level(lo)<rhs<level(hi)
    t=lo.union(hi)
    x=t.cosh()*(1-(t/t.sinh())**2).sqrt()
    u=acb(x,t)
    assert u.real>0 and u.imag>0 and (u.cos()-(-1)**(j+1)*u).contains(0)
    return u
roots=[root(j) for j in range(11)]
radii=[(-2*z.arg()).exp() for z in roots]
assert all(x<y for x,y in zip(radii,radii[1:]))
bands={'.4':1,'.5':2,'.69':6,'.70':6,'.775':10,'.78':10}
for r,n in bands.items():
    assert radii[n-1]<arb(r)<radii[n]
    if r in ('.5','.70','.78'):assert arb(r)**2>radii[n-1]*radii[n]
files=['Rays136.json','Rays220.json','Causal540.json','Causal740.json']
ray1,ray2,low,high=[load(f) for f in files]
ref=sha('../quadrature/Errors.json')
src=sha('data/All.json')
for ray in (ray1,ray2):
    assert ray['source']==sha('Rays.py') and ray['all']==src and ray['reference']==ref
    for j,row in enumerate(ray['results']):
        for name in ('from_amplitude','from_moment'):
            assert acb(*row[name]).contains(roots[j])
        assert acb(*ray['cumulative'][j][1]).contains(j+1)
for row in ray2['results']:
    assert arb(row['amplitude_root_radius'])<arb('3.9e-199')
    assert arb(row['moment_root_radius'])<arb('6.5e-201')
for o in (low,high):
    assert o['source']==sha('Causal.py') and o['samples']==src and o['scoring']==ref
    assert len(o['observations'])==21
for a,b in zip(low['observations'],high['observations']):
    for k in ('M','r','rho','edit'):assert a[k]==b[k]
    for k in ('jump_error','phase_error','energy'):assert arb(a[k]).overlaps(arb(b[k]))
    assert acb(*a['recovered']).overlaps(acb(*b['recovered']))
    assert abs(acb(*b['recovered'])-roots[1]).overlaps(arb(b['jump_error']))
    assert arb(b['jump_error'])>0 and arb(b['phase_error'])>0
    assert bands[b['rho']]==b['r']
F=[acb(*v['value']) for v in load('data/All.json')['readings']]
obs={int(v['T']):acb(*v['value']) for v in load('../quadrature/Samples480.json')['readings']}
assert all(obs[k].contains(F[k]) for k in range(200,204))
def old(F):
    x,y,z,t=F[200:204]
    q=x*(y*t-z*z)/(y*(x*z-y*y))
    C=2*I*(2*pi).log()
    m=q*C.exp()
    assert m.real>0
    return ((m.log(analytic=True)-C)/(-2*I)).exp()
oldError=abs(old(F)-roots[1])
assert arb('6.39e-17')<oldError<arb('6.41e-17')
rows=[x for x in high['observations'] if x['M']==203 and x['edit']==0]
assert len(rows)==3
comparison=[dict(degree=x['r'],fit=x['rho'],jump_ratio=S(oldError/arb(x['jump_error'])),
                phase_ratio=S(oldError/arb(x['phase_error']))) for x in sorted(rows,key=lambda x:x['r'])]
jump=1/roots[1].sqrt()
difference=acb(*ray2['cumulative'][1][0])-acb(*ray2['cumulative'][0][0])
assert difference.contains(jump)
extra=['Combined540.json','Combined740.json']
paired=[load(f) for f in extra]
for v in paired:
    assert len(v['rows'])==35 and v['source']==sha('Combined.py')
    assert v['Causal']==sha('Causal.py') and v['data']==src and v['reference']==ref
for a,b in zip(*(v['rows'] for v in paired)):
    assert all(a[k]==b[k] for k in ('M','R','r','edit'))
    assert all(arb(a[k]).overlaps(arb(b[k])) for k in ('phase','jump','combined','improvement'))
    assert acb(*a['center']).overlaps(acb(*b['center']))
    assert abs(acb(*b['center'])-roots[1]).overlaps(arb(b['combined']))
    assert 17<arb(b['improvement'])<229 and arb(b['improvement']).overlaps(arb(b['phase'])/arb(b['combined']))
    assert bands[b['R']]==b['r']
best=[x for x in paired[1]['rows'] if x['R']=='.78' and x['M'] in (203,320) and not x['edit']]
assert len(best)==2
assert arb(best[0]['combined'])<arb('5.48e-51') and arb(best[1]['combined'])<arb('7.05e-80')
files+=extra
print(json.dumps(dict(source=sha(Path(__file__)),files={f:sha(f) for f in files},
    root_levels_verified=len(roots),thresholds=[S(z) for z in radii],bands=bands,
    jump=[S(jump.real),S(jump.imag)],second=[roots[1].real.str(65),roots[1].imag.str(65)],
    paired_trials=21,combined_trials=35,combined_checks=best,matched_endpoint=203,old_error=S(oldError),comparison=comparison),indent=2))
