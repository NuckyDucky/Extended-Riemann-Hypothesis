"""Exact rational delayed-kernel and coefficient tests. No contour estimate by experiment."""
import hashlib, pathlib, json
from math import comb
from fractions import Fraction as F
from Verify import ellipse

def conv(f,g):
    n=len(f)-1
    out=[0]*(n+1)
    for i in range(1,n+1):
        if f[i]:
            for j in range(1,n//i+1):
                out[i*j]+=f[i]*g[j]
    return out

def inverse(h):
    out=[0]*len(h)
    out[1]=1
    for i in range(1,len(h)):
        if out[i]:
            for j in range(2,(len(h)-1)//i+1):
                out[i*j]-=out[i]*h[j]
    return out

def sieve(n):
    fact=[{} for _ in range(n+1)]
    for p in range(2,n+1):
        if fact[p]: continue
        k=p
        while k<=n:
            for d in range(k,n+1,k):
                fact[d][p]=fact[d].get(p,0)+1
            k*=p
    return fact

def W(x):
    if not F(1,2)<x<1: return F(0)
    v=2*x-1
    return 60*v*v*(1-v)**2

def V(x):
    if x>=1: return F(0)
    v=max(0,2*x-1)
    return (1-10*v**3+15*v**4-6*v**5)/x

def P(x):
    # P(-x d/dx)=2+3(-x d/dx), an arbitrary fixed operator for the unit test.
    if not F(1,2)<x<1: return F(0)
    v=2*x-1
    return 2*W(x)-3*x*240*v*(1-v)*(1-2*v)

def delayed(h,u,z,y,lam):
    # Test with genuine turn-power support and an arbitrary integer in place of
    # each prime log. The convolution-unit identity holds for every choice.
    rhs=sum(lam[n]*W(F(n,z)) for n in range(1,z+1))-z
    lhs=0
    for d in range(1,z+1):
        if not u[d]: continue
        K=0
        for m in range(1,z//d+1):
            if not h[m]: continue
            x=F(y*m*d,z)
            K+=h[m]*(sum(lam[n]*W(F(n*m*d,z)) for n in range(y+1,z//(m*d)+1))
                     -y*(V(x)+P(x)))
        if d*y>=z: assert K==0
        lhs+=u[d]*K
    assert lhs==rhs

def main():
    n=50000
    a,m=ellipse(n)
    h=conv(conv(a,a),m)
    u=inverse(h)
    fact=sieve(n)
    trivial=[0]*(n+1)
    trivial[1]=1
    assert conv(h,u)==trivial
    hz=[0]*(n+1)
    hz[1]=1
    counts=[0]*(n+1)
    lam=[0]*(n+1)
    for d in range(1,n+1):
        hh,uu,gg=1,1,1
        for p,v in fact[d].items():
            f,g={(2,2):(1,6),(2,-1):(3,2),(0,0):(2,3),(1,1):(1,3)}[(m[p],a[p])]
            if v%f: hh=uu=0
            else:
                k=v//f
                hh*=comb(k+g-1,k)
                uu*=(-1)**k*comb(g,k)
                counts[d]+=k
            gg*=6**v if (m[p],a[p])==(2,2) and p>23 else 0
            if len(fact[d])==1 and f==3 and v%3: lam[d]=3*(17*p+1)
        assert hh==h[d] and uu==u[d]
        hz[d]=gg
    uz=inverse(hz)
    for d in range(1,n+1):
        assert uz[d]==((-6)**len(fact[d]) if hz[d] and all(v==1 for v in fact[d].values()) else 0)
    term=u[:]
    p=[x-y for x,y in zip(trivial,h)]
    survivor={}
    for r in range(1,9):
        term=conv(term,p)
        for d,v in enumerate(term):
            if v:
                assert counts[d]>=r
                if r>=2: assert (-1)**r*v>0
        survivor[r]=sum(bool(v) for v in term)
    cases=0
    for z in [73,151,300,600,1000]:
        for y in [1,3,7,17,30]:
            for aa,bb in [(h,u),(hz,uz)]: delayed(aa,bb,z,y,lam); cases+=1
    signs=0
    for r in range(2,34):
        for k in range(96):
            b=sum((-1)**j*comb(r,j)*(j-1)**k for j in range(r+1))
            if k<r: assert b==0
            elif r==2: assert b==(2 if k%2==0 else 0)
            else: assert (-1)**r*b>0
            signs+=1
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
            integer_cutoff=n, surviving_U_by_r=survivor, exact_unit_tests=cases, squarefree_weight_tests=signs,
            note='M=1. Finite convolution and delayed rational weights only. No analytic estimate tested.'),indent=2))

if __name__=='__main__': main()
