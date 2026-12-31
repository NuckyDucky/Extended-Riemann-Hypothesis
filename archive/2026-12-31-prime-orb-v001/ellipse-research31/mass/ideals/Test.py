"""Direct arithmetic checks of the determinant factors and exact matching threshold."""
from math import gcd,isqrt,lcm
from functools import lru_cache
from itertools import combinations
import json,hashlib,time

def squareclass(n):
    f=1
    d=2
    while d*d<=n:
        while n%(d*d)==0:
            f*=d
            n//=d*d
        d+=1
    return n,f

def primes(B):
    prime=bytearray([1])*(B+1)
    for p in range(2,isqrt(B)+1):
        if prime[p]:
            for i in range(p*p,B+1,p):prime[i]=0
    return [p for p in range(24,B+1) if prime[p]]

def rep(p):
    ans=[]
    for a in (1,2):
        for b in range(1,isqrt(4*a*p//23)+1):
            delta=4*a*p-23*b*b
            t=isqrt(delta)
            if t*t!=delta:continue
            for T in {t,-t}:
                if (T-b)%(2*a)==0:
                    x=(T-b)//(2*a)
                    assert a*x*x+x*b+(6//a)*b*b==p
                    ans.append((a*x,b,a,abs(T*b)))
    assert len({r[3] for r in ans})<=1
    assert len(ans)==(0 if pow(p,11,23)==22 else (3-ans[0][2]))
    if not ans:return None
    assert 0<ans[0][3]<p
    return ans[0]

def conj(z):return z[0]+z[1],-z[1]
def mul(z,t):
    a,b=z[:2]; c,d=t[:2]
    return a*c-6*b*d,a*d+b*c+b*d
def F_inv(z):
    a,b=z
    assert (a-b)%2==0
    return (a-b)//2,b
def det(x,y):return abs(x[0]*y[1]-x[1]*y[0])

def pair(p,q,reps):
    x,y=reps[p],reps[q]
    X,Y=x[3],y[3]
    g=gcd(X,Y)
    H=max(p*Y//g,q*X//g)
    a,d=squareclass(4*p-1);b,e=squareclass(4*q-1)
    J2=squareclass((4*p-1)*(4*q-1))[0]
    assert J2==a*b//gcd(a,b)**2
    assert 16*p*q*J2>=(d*e*lcm(a,b))**2
    D=0
    if x[2]==y[2]==2:
        r,s,t=map(F_inv,[mul(x,conj(y)),mul(conj(x),y),mul(conj(x),conj(y))])
        for u,v in (r,s,t):assert 2*u*u+3*u*v+4*v*v==2*p*q
        a1,a2,a3=det(s,t),det(r,t),det(r,s)
        assert (a1,a2)==(p*Y,q*X)
        assert gcd(a1,a2,a3)==g
        assert (a1+a2+a3)%(2*g)==0
        D=(a1+a2+a3)//(2*g)
        assert H<D<2*H
    return min(H*H,p*q*J2),D,J2

def main(B=10000):
    t0=time.monotonic()
    reps={p:r for p in primes(B) if (r:=rep(p))}
    P=list(reps); M={}
    pairs=turn=commuting=cheap=0
    for p,q in combinations(P,2):
        score2,D,J2=pair(p,q,reps)
        pairs+=1;turn+=bool(D);commuting+=J2==1;cheap+=score2<=100*p*q
        if q<=200:M[p,q]=score2
    @lru_cache(None)
    def score(t):
        if not t:return 1
        return min(M[t[0],t[i]]*score(t[1:i]+t[i+1:]) for i in range(1,len(t)))
    def exhaustive(t):
        if not t:return [1]
        return [M[t[i],t[-1]]*s for i in range(len(t)-1) for s in exhaustive(t[:i]+t[i+1:-1])]
    samples={}
    for k in [2,4,6,8]:
        count=0
        for c in combinations([p for p in P if p<=200][:12],k):
            assert score(c)==min(exhaustive(c))
            count+=1
        samples[k]=count
    reps[178481]=rep(178481)
    return dict(max_prime=B,split=len(P),pairs=pairs,turn_pairs=turn,
        identical_squareclasses=commuting,cost_le_10=cheap,matching_counts=samples,
        example_899=pair(29,31,reps),example_8388607=pair(47,178481,reps),
        sha256=hashlib.sha256(open(__file__,'rb').read()).hexdigest(),seconds=time.monotonic()-t0)
if __name__=='__main__':print(json.dumps(main(),indent=2))
