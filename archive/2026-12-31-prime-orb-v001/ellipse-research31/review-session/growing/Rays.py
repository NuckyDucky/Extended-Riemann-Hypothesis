"""Independent sector integration of the full Super Zeta kernel. No fitted modes.
Run with python-flint. Cosine roots and F(0) enter only after reconstruction.
The analytic bounds for the omitted ray tails are given in Cylinder.md.
"""
from pathlib import Path
from flint import acb,arb,ctx
import json,sys,hashlib
assert __debug__
ctx.dps=int(sys.argv[1]) if len(sys.argv)>1 else 136
d=Path(__file__).resolve().parent
pi=arb.pi()
i=acb(0,1)
digits=ctx.dps-22
assert 60<=digits<=400
tol=arb(10)**(-digits)
a=10
while 216*arb(a)**6*(-2*arb(a)**2/3).exp()>=tol/100:
    a+=1
X=arb(a)**2
tail=216*X**3*(-2*X/3).exp()
assert X>=30 and tail<tol/100
def ray(theta,p2):
    assert p2 in (-1,0,2) and theta.sin()>arb(1)/3
    rot=(i*theta).exp()
    pre=-4*(i*theta*(4+p2)/2).exp()
    # u=rot*x^2. Every exponent in x is integral, including at x=0.
    def integrand(x,analytic):
        u=rot*x*x
        w=(2*i*u).exp()
        b=1+w
        return pre*x**(3+p2)*4*w*(b+i*u*(1-w))/(b*(b*b-4*u*u*w))
    s=acb(0)
    for l,r in [(0,1),(1,2),(2,3),(3,4),(4,7),(7,a)]:
        t=acb.integral(integrand,l,r,abs_tol=tol/100,rel_tol=tol/100,eval_limit=200000)
        assert t.is_finite() and t.rad()<4*tol, (theta,p2,l,r,t)
        s+=t
    eps=arb(0,tail.abs_upper())
    return s+acb(eps,eps)
def pack(z):
    return [z.real.str(ctx.dps-4,more=True),z.imag.str(ctx.dps-4,more=True)]
def show(x):
    return x.str(11)
def solve():
    theta=[pi/2,-(arb(2)/5).log()/2,arb(2).log()/2]
    rayvalues=[[ray(t,p) for p in (-1,0,2)] for t in theta]
    cumulative=[[(r-y)/(2*pi*i) for r,y in zip(row,rayvalues[0])] for row in rayvalues[1:]]
    estimates=[]
    old=[acb(0)]*3
    for j,row in enumerate(cumulative):
        assert row[1].contains(j+1) and row[1].rad()<tol*20
        amplitude,count,first=[x-y for x,y in zip(row,old)]
        assert count.contains(1) and abs(amplitude)>0
        u=1/amplitude**2
        assert u.overlaps(first) and u.real>0 and u.imag>0
        assert abs(u.cos()**2-u**2).contains(0)
        assert abs(u.cos()-(-1)**(j+1)*u).contains(0)
        assert u.rad()<200*tol and first.rad()<200*tol
        estimates.append((u,first))
        old=row
    f0=(pi/4).sin()/pi*(i*pi/4).exp()*rayvalues[0][0]
    return rayvalues,cumulative,estimates,f0
raw,cumulative,estimates,f0=solve()
# Only the scoring code opens the two comparison files.
ref=d.parent/'quadrature'/'Errors.json'
obs=d/'data'/'All.json'
targets=json.loads(ref.read_text(encoding='utf-8-sig'))
firstF=acb(*json.loads(obs.read_text(encoding='utf-8-sig'))['readings'][0]['value'])
assert f0.overlaps(firstF)
answers=[]
for j,(u,v) in enumerate(estimates):
    reference=acb(*next(x['reference'] for x in targets if x['index']==j))
    assert u.overlaps(reference) and v.overlaps(reference)
    answers.append(dict(index=j,from_amplitude=pack(u),from_moment=pack(v),
        amplitude_root_radius=show(u.rad()),moment_root_radius=show(v.rad()),
        twice_radius=show(2*u.rad()),reference_distance=show(abs(u-reference)),
        rho=show((-2*u.arg()).exp()),signed_residual=show(abs(u.cos()-(-1)**(j+1)*u))))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
print(json.dumps(dict(dps=ctx.dps,source=sha(Path(__file__)),reference=sha(ref),all=sha(obs),
    cutoff=a,analytic_tail_each=show(tail),powers=['-1/2','0','1'],rho=['exp(-pi)','2/5','1/2'],
    ray_integrals=[[pack(z) for z in row] for row in raw],F0=pack(f0),
    cumulative=[[pack(z) for z in row] for row in cumulative],results=answers),indent=2))
