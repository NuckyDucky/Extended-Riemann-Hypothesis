"""Rational certificate for a uniform bound at 2 on the completed Sym^3 log derivative.
Only Python's standard library. Only the finite arithmetic is tested here.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json

S=10**12
N=1024
def ceilQ(x):
    return -((-x.numerator)//x.denominator)

def log_interval(x):
    # log x via scaling to 1 <= y < 2 and atanh((y-1)/(y+1)).
    def atanh2(r):
        u=(r-1)/(r+1)
        assert 0<=u<=Q(1,3)
        a=sum(2*u**k/k for k in range(1,26,2))
        b=a+2*u**27/(27*(1-u*u))
        return a,b
    y=Q(x)
    assert y>=1
    e=0
    while y>=2: y/=2; e+=1
    a,b=atanh2(y)
    l,r=atanh2(Q(2))
    return Q(((a+e*l)*S)//1,S), Q(ceilQ((b+e*r)*S),S)

def tau_table():
    # q prod (1-q^n)^24, using the log derivative.
    sigma=[0]*(N+1)
    for k in range(1,N+1):
        for i in range(k,N+1,k): sigma[i]+=k
    tau=[0,1]
    for n in range(2,N+1):
        q,r=divmod(-24*sum(sigma[j]*tau[n-j] for j in range(1,n)), n-1)
        assert r==0
        tau.append(q)
    return tau

def run():
    t=tau_table()
    # pi > 3.14. For x>0, psi(x) < log x - 1/(2x).
    A=Q(15,2)
    B=Q(37,2)
    gamma=log_interval(A*B/(2*Q(314,100))**2)[1]-1/(2*A)-1/(2*B)
    finite=0
    count=0
    for p in range(2,N+1):
        if any(p%r==0 for r in range(2,isqrt(p)+1)): continue
        lo,hi=log_interval(p)
        v,w=2,t[p]
        n=p
        while n<=N:
            # Real symmetric cube coefficient for powers is (w^3-2 n^11 w)/n^(33/2).
            # Also a check using independently generated Fourier coefficients.
            assert w==t[n]-(p**11*t[n//(p*p)] if n>=p*p else 0)
            assert w*w<=4*n**11
            num=2*n**11*w-w**3
            a=isqrt(n*S*S)
            assert a*a<=n*S*S<(a+1)**2
            # Round up even for negative summands, including the extra 1/n².
            r=num*(hi if num>=0 else lo)*S/(n**18*(a if num>=0 else a+1))
            finite+=ceilQ(r*S)
            count+=1
            v,w=w,t[p]*w-p**11*v
            n*=p
    finite=Q(finite,S)
    tail=4*(log_interval(N)[1]+1)/N
    bounds=[gamma,finite,tail,gamma+finite+tail]
    upper=[ceilQ(x*10**6) for x in bounds]
    assert gamma < Q(1165,1000) and finite<Q(111,1000) and tail<Q(31,1000)
    assert sum(bounds[:3])<Q(131,100)<Q(4,3)
    out={'N':N,'primePowers':count,'roundedUpMillionths':
           dict(zip(['archimedean','finite','tail','total'],upper)),
         'rationalUpperBounds':list(map(str,bounds))}
    print(out)
    (Path(__file__).resolve().parent/'Axis.json').write_text(json.dumps(out,indent=2))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    run()
