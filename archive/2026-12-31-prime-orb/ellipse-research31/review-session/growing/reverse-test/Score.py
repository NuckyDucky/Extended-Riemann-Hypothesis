"""Forensic score only. Run after both complete blind runs; no fitter imports."""
from pathlib import Path
import json,hashlib
from flint import arb, acb, ctx
assert __debug__
ctx.threads=1
ctx.dps=330
I=acb(0,1)
pi=arb.pi()
base=Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256((base/f).read_bytes()).hexdigest()
read=lambda f:json.loads((base/f).read_text(encoding='ascii'))
scenarios={'A':(2,1),'B':(0,-1),'C':(0,1),'D':(1,1),'E':(2,-1)}

def reference(j):
    # Different coordinate formula and interval from the fixture.
    def x(t):
        return t.cosh()*(1-(t/t.sinh())**2).sqrt()
    def error(t):
        return x(t)+(t/t.sinh()).asin()-(j+1)*pi
    l,u=arb(1),arb(4)
    for _ in range(820):
        m=(l+u)/2
        if error(m)<0:l=m
        elif error(m)>0:u=m
        else: raise ArithmeticError("target not resolved")
    assert error(l)<0<error(u)
    t=l.union(u)
    z=acb(x(t),t)
    assert (z.cos()-(-1)**(j+1)*z).contains(0)
    return z,(z.log(analytic=True)*(2*I)).exp()

def validate(z,j):
    sign=(-1)**(j+1)
    assert pi*(j+arb(1)/2)<z.real<pi*(j+1) and z.imag>0
    residual=abs(z.cos()-sign*z)
    derivative=abs(-z.sin()-sign)
    assert derivative>0
    r=arb("1.002")*(residual/derivative).abs_upper()+arb("1e-128")
    assert residual+(abs(z.imag)+r).cosh()*r**2/2 < derivative*r
    assert abs(z-U[j][0])<r
    return residual,r

def phase_mismatch(t,z):
    predicted=(2*I*z.log(analytic=True)).exp()
    # Chordal discrepancy of the two unit phase factors. Range [0,2].
    return abs(t/abs(t)-predicted/abs(predicted))

def num(v):
    x=v.str(16)
    assert arb(x).contains(v)
    return x

def metrics(row):
    case=row['case']
    label,sign=scenarios[case]
    true_zero=sign*U[label][1]
    a,b=acb(*row['gain']),acb(*row['slope'])
    zero=acb(*row['zero'])
    candidate=acb(*row['candidate'])
    assert row['label']==label
    expected=[j for j in range(3) if sign<0 or j!=label][:2]
    assert [p['label'] for p in row["leading"]]==expected
    surv=[]
    for obs,j in zip(row['leading'],expected):
        u,t=U[j]
        node,root,amp=[acb(*obs[k]) for k in ("pole","root","amplitude")]
        true_amp=(2+I)*(1-t/true_zero)/u.sqrt(analytic=True)
        f,r=validate(root,j)
        gap=phase_mismatch(node,root)
        assert gap<arb("1e-22") and r<arb("1e-22")
        surv.append(dict(label=j,node_error=num(abs(node-t)),
             amplitude_error=num(abs(amp-true_amp)),root_error=num(abs(root-u)),
             cosine_residual=num(f),phase_gap=num(gap)))
    u,t=U[label]
    f,r=validate(candidate,label)
    err=abs(candidate-u)
    p=phase_mismatch(zero,candidate)
    d=abs(zero-true_zero)
    assert f<arb("1e-22") and d<arb("1e-22")
    # Automatic diagnostic thresholds, separate from the known-sign checks.
    passed=bool(p<arb("1e-15"))
    assert passed==(sign==1)
    if passed:assert p<arb("1e-22")
    else:assert p>arb("1.9999")
    print(case,row['M'],label,expected,"site" if passed else "reject",
          "zero",d.str(7),"root",err.str(7),"phase",p.str(7),"cos",f.str(7))
    return dict(case=case,M=row['M'],label=label,survivors=surv,
                fixture_sign=sign,phase_match=passed,
                gain_error=num(abs(a-(2+I))),slope_error=num(abs(b+(2+I)/true_zero)),
                zero_error=num(d),candidate_error=num(err),cosine_residual=num(f),
                cosine_disk_radius=num(r),phase_gap=num(p),actual_site_distance=num(abs(zero-t)))

def compare(x,y,keys):
    for k in keys:assert acb(*x[k]).overlaps(acb(*y[k])),k

runs=[read(f'Run{d}.json') for d in (640,760)]
for trial in runs:
    assert all(sha(f)==h for f,h in trial['files'].items())
    assert len(trial['trials'])==10
U=[reference(k) for k in range(3)]
rows=[]
for x,y in zip(*(trial['trials'] for trial in runs)):
    assert [x[k] for k in ('case','M','label')]==[y[k] for k in ('case','M','label')]
    compare(x,y,['gain','slope','zero','candidate'])
    for t,v in zip(x['leading'],y['leading']):
        assert t['label']==v['label']
        compare(t,v,['pole','amplitude','root'])
    rows.append(metrics(y))
assert {(x['case'],x['M']) for x in rows}=={(k,m) for k in scenarios for m in (203,320)}
out=dict(files={f:sha(f) for f in ('Run640.json','Run760.json','Score.py')},pairs=len(rows),
         dps=ctx.dps,rows=rows)
(base/'Checked.json').write_text(json.dumps(out,indent=2)+"\n",encoding='ascii')

