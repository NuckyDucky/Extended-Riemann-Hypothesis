"""Prefix-only regression and interval check for the first two Super Zeta modes."""
from pathlib import Path
import sys,json,hashlib
p=Path(__file__).resolve().parent
work=p.parents[3]
sys.path.insert(0,str(work/'orb-integrated30/oldpy'))
from flint import acb,arb,ctx
digits=int(sys.argv[1]) if len(sys.argv)>1 else 240
ctx.dps=digits
assert __debug__ and digits>=240
data=p.parents[1]/'recheck/Direct.json'
obs=json.loads(data.read_text())['readings']
assert [r['T'] for r in obs]==list(range(154))
F=[acb(*t['value']) for t in obs]
def inner(x,y):
    return sum(a.conjugate()*b for a,b in zip(x,y))
def norm(x):
    return sum(a.real*a.real+a.imag*a.imag for a in x)
def orth(x,y,s):
    return [b-s*a for a,b in zip(x,y)]
def perturbed(t,dig):
    if dig==0:return t
    r=arb(0,(abs(t)*arb(10)**(-dig)).abs_upper())
    return t+acb(r,r)
def pin(z):
    return acb(z.real.mid(),z.imag.mid())
def decode(z,k):
    c=acb(0,2*(arb.pi()*(k+1)).log())
    x=z*c.exp()
    assert x.real>0
    return ((x.log()-c)/acb(0,-2)).exp()
def estimate(N,P,dig,seed=None):
    vals=[perturbed(f,dig) for f in F[:N+1]]
    x,y,z=vals[:-2],vals[1:-1],vals[2:]
    xx=norm(x)
    d=pin(inner(x,y)/xx)
    # Use a fixed recentering in the interval calculation. Results independent of d.
    v=orth(x,y,d)
    vv=norm(orth(x,v,inner(x,v)/xx))
    tr=xx+norm(y)
    prod=xx*vv
    largest=(tr+(tr*tr-4*prod).sqrt())/2
    smallest=prod/largest
    assert smallest>1
    q=(smallest.log()/(2*N)).exp()
    weight=[(-(arb(N)/(k+1))**P).exp()/q**k for k in range(N-1)]
    def apply(y):return [a*b for a,b in zip(weight,y)]
    s0,p0=(d,acb(0)) if seed is None else seed
    x,v,t=map(apply,[x,v,[zz-s0*yy+p0*xx for xx,yy,zz in zip(x,y,z)]])
    a=inner(x,v)/norm(x)
    h=orth(x,v,a)
    C=inner(h,t)/norm(h)
    D=inner(x,t)/norm(x)
    # Weighted least-squares fit of z - s0*y + p0*x against C*(y-(d+a)*x) + D*x.
    S=s0+C
    Q=p0+C*(d+a)-D
    disc=S*S-4*Q
    assert disc.imag>0 or disc.imag<0 or disc.real>0
    m=disc.sqrt()
    za,zb=(S+m)/2,(S-m)/2
    if abs(za)<abs(zb):za,zb=zb,za
    assert abs(za)>abs(zb)
    return q,decode(za,0),decode(zb,1),(pin(S),pin(Q))
ans=[]
for N in [40,80,100,120,130,135,140,145,150,153]:
    for P in [1,2,3,5,8]:
        seed=estimate(N,P,0)[-1]
        for dig in [0,40]:
            q,u,v,_=estimate(N,P,dig,seed)
            ans.append((N,P,dig,q,u,v))
# Compare only after every reconstruction.
sys.path.insert(0,str(work/'hex-final31'))
sys.argv=[sys.argv[0],str(digits)]
import GridBalls as gb
rows=[]
for N,P,dig,q,u,v in ans:
    if P==2 and N==140:
        assert abs(v-gb.roots[1])<arb("1.484e-12" if dig else "7.574e-13")
    if P==2 and N==153 and not dig:
        assert abs(v-gb.roots[1])<arb("5.736e-14")
    rows.append(dict(N=N,P=P,noise=dig,q=q.str(12),first=abs(u-gb.roots[0]).abs_upper().str(12),second=abs(v-gb.roots[1]).abs_upper().str(12),second_radius=v.rad().str(10)))
print(json.dumps(dict(input_sha256=hashlib.sha256(data.read_bytes()).hexdigest(),precision=digits,rows=rows),indent=2))

