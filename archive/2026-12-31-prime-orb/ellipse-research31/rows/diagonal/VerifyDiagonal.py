"""Exact integer verification of odd diagonal cancellation and residue bounds."""
from math import isqrt
from collections import Counter
from fractions import Fraction
import json

def norm(j,s):
    assert j%2==1
    a,r=divmod(3*s*s-j*s,2)
    assert not r
    n=j*j+a
    assert 24*n==(6*s-j)**2 +23*j*j
    return n

def diagonal(N):
    out=[0]*(N+1)
    M=(isqrt(24*N//23)+1)//2
    ns=0
    nzero=0
    nw=0
    for t in range(-M,M):
        j=2*t+1
        d=isqrt(24*N-23*j*j)
        lo=-((d-j)//6)
        hi=(d+j)//6
        assert norm(j,lo-1)>N and norm(j,hi+1)>N
        if j%3: ns+=1
        else: nzero+=1
        for s in range(lo,hi+1):
            n=norm(j,s)
            assert 1<=n<=N
            out[n]+=1-2*(s%2)
            nw+=1
            if j%3==0:
                w=j//3-s
                assert w%2!=s%2 and lo<=w<=hi and norm(j,w)==n
    assert ns==2*((2*M+1)//3)
    assert all(n%2==0 for n in out)
    return [n//2 for n in out],dict(total=2*M,surviving=ns,cancelled=nzero,points=nw)

def direct(N):
    R=isqrt(2*N)
    a=[0]*(N+1)
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            n=x*x+x*y+6*y*y
            m=2*x*x+x*y+3*y*y
            if n<=N:a[n]+=1
            if m<=N:a[m]-=1
    assert all(n%2==0 for n in a)
    return [n//2 for n in a]

def test(N,C):
    a,info=diagonal(N)
    assert a==direct(N)
    ratios={}
    for c in range(1,C+1):
        v=[0]*c
        total=0
        maxsq=0
        den=1
        n0=0
        for n in range(1,N+1):
            r=n%c
            total-=abs(v[r])
            v[r]+=a[n]
            total+=abs(v[r])
            M=(isqrt(24*n//23)+1)//2
            p=(2*M+1)//3
            assert total<=c*p and (n==1 or 2*M*M<=n)
            if n>1 and total*total*den>n*maxsq:
                n0=n
                maxsq=total*total
                den=n
        ratios[c]=dict(maxSquaredExcludingOne=str(Fraction(maxsq,den*c*c)),first=n0)
    return dict(N=N,C=C,info=info,ratios=ratios)
print(json.dumps(test(50000,48),indent=2))
