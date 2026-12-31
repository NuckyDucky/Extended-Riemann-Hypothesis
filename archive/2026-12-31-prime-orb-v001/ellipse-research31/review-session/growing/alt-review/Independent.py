"""Separate degree-ten prefix certificate. Read-only input. python-flint 0.9.0."""
from pathlib import Path
import sys,json,hashlib
from flint import acb,arb,ctx,acb_poly
assert __debug__
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parent/'alternate'))
# Reuse only the generation of a trial preconditioner and one trial polynomial.
from Prefix import orthogonalize
ctx.dps=300
eps=arb(10)**(-40)
i=acb(0,1)
source=d.parent.parent/'recheck'/'Direct.json'
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
data=json.loads(source.read_text())['readings']
assert [r['T'] for r in data]==list(range(154))
F=[acb(*r['value']) for r in data]
def norm(v):
    return sum((abs(a)**2 for a in v),arb(0)).nonnegative_part().sqrt()
def dot(x,y):
    return sum((a.conjugate()*b for a,b in zip(x,y)),acb(0))
def fmt(x):return x.str(18)
def vdot(x,y):
    return sum((a*b for a,b in zip(x,y)),acb(0))
deg=10
m=154-deg
rate=arb(13)/10
scaled=[[F[k+j]/((arb(k)/5).exp()+eps*(rate*(k+deg)).exp()) for j in range(deg+1)] for k in range(m)]
T,c=orthogonalize([[z.mid() for z in row[:-1]] for row in scaled],[-row[-1].mid() for row in scaled],deg)
P=c+[acb(1)]
nodes=sorted([z.mid() for z in acb_poly(P).roots(tol=arb(10)**-120)],key=lambda z:-float(abs(z)))
assert len(nodes)==deg
Yarg=nodes[1]*(2*i*(2*arb.pi()).log()).exp()
assert Yarg.real>0
Y=((Yarg.log(analytic=True)-2*i*(2*arb.pi()).log())*i/2).exp()

def bracket(j):
    # Bracket the upper root via the cosine-root real part and the branch equation.
    def ev(t):
        a=t/t.sinh()
        return t.cosh()*(1-a*a).sqrt(), (-a).acos()
    def g(t):
        x,theta=ev(t)
        return x+theta-arb.pi()*(arb(j)+arb(3)/2)
    l,h=arb(1),arb(6)
    assert g(l)<0<g(h)
    for _ in range(500):
        mid=(l+h)/2
        if g(mid)>0:h=mid
        else:
            assert g(mid)<0
            l=mid
    t=l.union(h)
    return acb(ev(t)[0],t)
U=[bracket(j) for j in range(4)]
w=[2*z.arg() for z in U]
Z=[(-2*i*z.log()).exp() for z in U]
assert all(w[j]>w[j+1] for j in range(3)) and w[0]<rate
def n1(q,t):return sum((abs(v)*(j*t).exp() for j,v in enumerate(q)),arb(0))
def geometric(g,ratio):
    assert ratio<1
    return g/(1-ratio**2).sqrt()
def tail(q,pert=False):
    s=arb(0)
    for j in range(3):
        factor=n1(q,w[j]) if pert else abs(acb_poly(q)(Z[j]))
        s+=factor*geometric(((w[j]-rate)*m).exp()/abs(U[j]).sqrt(),(w[j]-rate).exp())
    # Remaining raw error at k+i bounded by 109*(k+i+2)*exp(w3*(k+i)).
    s+=109*n1(q,w[3])*geometric((m+deg+2)*((w[3]-rate)*m).exp(),
              (w[3]-rate).exp()*(1+arb(1)/(m+deg+2)))
    return s*(-rate*deg).exp()/(arb(1) if pert else eps)
def noise(q):return eps*norm(sum(abs(z)*abs(a) for z,a in zip(row,q)) for row in scaled)
def image(q):return [vdot(row,q) for row in scaled]
Q=[image(t) for t in T]
R=image(P)
g=norm(dot(v,y)-int(k==j) for k,v in enumerate(Q) for j,y in enumerate(Q))
X=norm(tail(t) for t in T)
B=tail(P)
eta=norm(q for t in T for q in [noise(t),tail(t,True)])
beta=norm([noise(P),tail(P,True)])
sig=(1-g).sqrt()-eta
assert sig>0
delta=(norm(dot(v,R) for v in Q)+X*B+eta*norm([norm(R),B]))/sig**2+beta/sig
def translate(q,z):
    # Horner translation instead of binomial summation.
    v=[]
    for a in reversed(q):
        v=[a]+v
        for k in range(len(v)-1):v[k]+=z*v[k+1]
    return v
def radius(z):
    a=translate(P,z)
    cols=[translate(t,z) for t in T]
    q=[delta*norm(col) for col in zip(*cols)]+[arb(0)]
    r=((abs(a[0])+q[0])*arb('1.001')/abs(a[1])).abs_upper()
    for _ in range(20):
        if sum(((abs(v) if j!=1 else arb(0))+q[j])*r**j for j,v in enumerate(a))<abs(a[1])*r:
            return r
        r*=2
    raise ArithmeticError
radii=[radius(z) for z in nodes]
assert all(abs(nodes[j])-radii[j]>abs(nodes[j+1])+radii[j+1] for j in range(deg-1))
assert Yarg.real>radii[1]
h=radii[1]/abs(nodes[1])
assert h<1
spread=abs(Y)*((1-h)**(-arb(1)/2)-1)
bias=abs(Y-U[1])
assert bias>spread
print(json.dumps(dict(dps=ctx.dps,source=sha(source),script=sha(Path(__file__)),
       trial_generation=sha(d.parent/'alternate'/'Prefix.py'),gram=fmt(g),future_norm=fmt(X),
       future_residual=fmt(B),eta=fmt(eta),beta=fmt(beta),sigma=fmt(sig),delta=fmt(delta),
       disks=[fmt(v) for v in radii],bias=fmt(bias),spread=fmt(spread),
       lower=fmt(bias-spread),upper=fmt(bias+spread)),indent=2))
