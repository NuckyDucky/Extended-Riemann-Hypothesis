"""Exact finite arithmetic and numerical cost diagnostics. No external data."""
from math import isqrt, sqrt, gcd, prod, fsum, log
import json
N=20000
A=[0]*(N+1)
B=A.copy()
R=isqrt(2*N)
for x in range(-R,R+1):
    for y in range(-R,R+1):
        f=x*x+x*y+6*y*y
        g=2*x*x+x*y+3*y*y
        if 0<f<=N: A[f]+=1
        if 0<g<=N: B[g]+=1
a=[(i-j)//2 for i,j in zip(A,B)]
m=[(i+2*j)//2 for i,j in zip(A,B)]
assert all(2*r==i-j and 2*s==i+2*j for r,s,i,j in zip(a,m,A,B))
b=[0]*(N+1)
b[1]=1
for d in range(1,N+1):
    for t in range(2,N//d+1):
        b[t*d]-=b[d]*a[t]
primes=[p for p in range(2,250) if all(p%j for j in range(2,isqrt(p)+1))]
def smooth(n,S):
    for p in S:
        while n%p==0: n//=p
    return n==1
samples=[]
terms=cases=0
for Y in [5,23,37,97,211]:
    S=[p for p in primes if p<=Y]
    D=prod(S)
    for c in [1,2,4,6,9,23,31,37,46,60]:
        P=[p for p in S if c%p]
        Q=[p for p in S if not c%p]
        HD=prod(Q)
        conv=[0]*(N+1)
        ds=[]
        for d in range(1,N+1):
            if not b[d] or not smooth(d,P): continue
            assert prod(P)**2%d==0
            ds.append(d)
            for k in range(1,N//d+1):
                conv[k*d]+=b[d]*a[k]
        residue=[0]*c
        for n in range(1,N+1):
            assert conv[n]*(gcd(n,HD)==1)==a[n]*(gcd(n,D)==1)
            residue[n%c]+=a[n]*(gcd(n,D)==1)
        terms+=N
        cases+=1
        def factor(p):
            return 1+abs(a[p])/(sqrt(p)*gcd(c,p))+abs(m[p]-1)/(p*gcd(c,p*p))
        full=prod(factor(p) for p in S)
        free=prod(factor(p) for p in P)
        truncated=fsum(abs(b[d])/(sqrt(d)*gcd(c,d)) for d in ds)
        observed=sum(map(abs,residue))/(c*sqrt(N))
        assert observed<=truncated+1e-10 and truncated<=free+1e-10 and free<=full+1e-10
        if c in [1,60] and Y>=23:
            samples.append(dict(Y=Y,c=c,full=full,free=free,truncated=truncated,observed=observed))
from fractions import Fraction
H31=sum(Fraction(a[n],n) for n in range(1,32))
assert sum(a[1:32])==0 and H31==Fraction(1072618057,2903050800) and H31>0 and H31**2*31>4
lam=[0.0]*(N+1)
for p in range(2,N+1):
    if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
    assert (a[p],m[p]) in [(2,2),(-1,2),(0,0),(1,1)]
    j=1
    while p**j<=N:
        lam[p**j]=log(p)*{2:2*(-1)**(j-1),-1:1-3*(j%3==0),0:2*(-1)**(j//2-1) if j%2==0 else 0,1:(-1)**(j-1)}[a[p]]
        j+=1
lhs=[0.0]*(N+1)
for i in range(2,N+1):
    if lam[i]:
        for j in range(1,N//i+1):lhs[i*j]+=lam[i]*abs(b[j])
err=max(abs(lhs[n]-abs(b[n])*log(n)) for n in range(1,N+1))
assert err<1e-10
harmonic=[]
for t in [31,100,1000,10000,N]:
    H=fsum(abs(b[n])/n for n in range(1,t+1))
    J=fsum(abs(b[n])*log(t/n)/n for n in range(1,t+1))
    harmonic.append(dict(t=t,H=H,J=J,scaled=H/log(t)**(2/3),residual=log(t)-(5/3)*J/H))
print(json.dumps(dict(N=N,cases=cases,exact_coefficient_checks=terms,numeric_costs=samples,
    H31=str(H31),numeric_lambda_max_error=err,harmonic=harmonic),indent=2))
