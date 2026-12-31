"""Global minimizer for the second root and per-reading relative radius 10^-40.
All quantities in the proof use Arb balls. See Precision.md, sections 4-6.
"""
from pathlib import Path
import hashlib, json, sys
from flint import ctx,arb,acb
assert __debug__
ctx.dps=int(sys.argv[1]) if len(sys.argv)>1 else 250
d=Path(__file__).resolve().parent
q=d.parent/'quadrature'
def sh(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p): return json.loads(p.read_text(encoding='ascii'))
F=[acb(*r['value']) for r in load(d/'Direct.json')['readings']]
assert len(F)==154 and all(r['T']==j for j,r in enumerate(load(d/'Direct.json')['readings']))
counts={}
for k in [300,360,350,480]:
    v=load(q/('Samples%d.json'%k))['readings']
    pairs=[(F[r['T']],acb(*r['value'])) for r in v if r['T']<len(F)]
    assert all(x.overlaps(y) for x,y in pairs)
    counts[str(k)]=len(pairs)
eps=arb(10)**-40
I=acb(0,1)
center=2*I*(2*arb.pi()).log()
def decode(N):
    x,y,z,t=F[N:N+4]
    A=x*z-y*y
    B=y*t-z*z
    assert abs(A)>0 and abs(B)>0 and abs(x)>0 and abs(y)>0
    Z=(B/A)*(x/y)
    arg=Z*center.exp()
    assert abs(arg.imag)>0 or arg.real>0
    Y=((arg.log(analytic=True)-center)/(-2*I)).exp()
    assert Y.is_finite()
    return Y,x*z/A,y*t/B,arb.pi()-abs(arg.arg())
clean=[decode(N) for N in range(151)]
# Only now import validation and the three root enclosures in the high-N bound.
errors=load(q/'Errors.json')
u=[acb(*next(r['reference'] for r in errors if r['index']==j)) for j in (0,1)]
# Third root bracket by the same explicit equation on the positive ray.
def xy(t):
    a=t/t.sinh()
    x=t.cosh()*(1-a*a).sqrt()
    return x,x+a.asin()-3*arb.pi()
lo,hi=arb(2),arb(4)
assert xy(lo)[1]<0 and xy(hi)[1]>0
for _ in range(200):
    mid=(lo+hi)/2; f=xy(mid)[1]
    if f<0: lo=mid
    elif f>0: hi=mid
    else: raise ArithmeticError
t=lo.union(hi)
u.append(acb(xy(t)[0],t))
assert abs(u[1])>arb("6.3")
def risk(N,all_samples):
    Y,a,b,margin=clean[N]
    if all_samples:
        E=[abs(x)+abs(1-x) for x in (a,b)]
        bound=[(2*eps+eps*eps)*e for e in E]
        assert all(t<1 for t in bound)
        assert margin>2*eps.asin()+sum(t.asin() for t in bound)
        L=eps*sum(abs(x) for x in (1-a, b+2*a-3, 2-2*b-a,b))
        Q=eps**2*sum(E)+sum(t**2/(2*(1-t)) for t in bound)+eps**2/(1-eps)
    else:
        L=abs(b)*eps
        assert L<1 and margin>L.asin()
        Q=L**2/(2*(1-L))
    R=(L+Q)/2
    bias=abs(Y-u[1])
    center=bias+abs(Y)*L/2
    err=abs(Y)*(Q+R**2*R.exp())/2
    return center-err,center+err,bias
def summary(all_samples):
    vals=[risk(N,all_samples) for N in range(151)]
    opt=min(range(151),key=lambda n:float(vals[n][1]))
    runner=min((n for n in range(151) if n!=opt),key=lambda n:float(vals[n][0]))
    assert all(vals[opt][1]<vals[n][0] for n in range(151) if n!=opt)
    assert vals[runner][1]<arb("9e-12")
    assert all(vals[runner][1]<vals[n][0] for n in range(151) if n not in (opt,runner))
    rows=[dict(N=j,lo=v[0].str(15),hi=v[1].str(15),clean=v[2].str(12)) for j,v in enumerate(vals)]
    return dict(best=rows[opt],second=rows[runner],rows=rows)
# Uniform bound for every later N. m=N+1. Compare F(m+j) to its first mode.
m=152
gap=2*(u[1].arg()-u[2].arg())
rho=(2*(u[1].arg()-u[0].arg())).exp()
assert 0<rho<1 and gap*(m+2)>1
e1=106*abs(u[1]).sqrt()*(m+2)*(-gap*m).exp()
B=(abs(u[0])/abs(u[1])).sqrt()*rho**m*(1+e1)
assert B<1
U=((1+rho)**2*B+2*rho**2*B**2)/((1-B)*(1-rho**2*B))
r=arb('4e-12')
assert eps>r*U
distance=6*((((1+r)/(1-r)).log())/4).sin()
assert distance>arb('1e-11')
result=dict(source=sh(Path(__file__)),quadrature=sh(d/'Direct.json'),refs=sh(q/'Errors.json'),
        dps=ctx.dps,overlap=counts,tail=dict(N_min=m-1,residual_bound=U.str(14),
        relative_radius_floor=r.str(10),worst_error_floor='1e-11'),
        all_four=summary(True),last_only=summary(False))
print(json.dumps(result,indent=2))
