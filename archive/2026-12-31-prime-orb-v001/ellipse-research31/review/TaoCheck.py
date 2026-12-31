"""Exact rational checks for reference extraction and indicative floating arithmetic for -23."""
from fractions import Fraction as F
from math import factorial,log,exp,pi,sqrt,fsum
from pathlib import Path
from hashlib import sha256
from decimal import Decimal as D, localcontext
import json
if not __debug__: raise RuntimeError("no -O")
def atan_inv(q,n=128):
    a=sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n))
    b=a+F((-1)**n,(2*n+1)*q**(2*n+1))
    return min(a,b),max(a,b)
a,b=atan_inv(5)
p,q=atan_inv(239)
lo=16*a-4*q
hi=16*b-4*p
s=10**146
pl=F((lo*s).__floor__(),s)
pu=F((hi*s).__ceil__(),s)
assert 3<pl<pu<4 and pu-pl< F(1,10**145)
def fmt(x):
    with localcontext() as ctx:
        ctx.prec=9
        return str(D(x.numerator)/D(x.denominator))
M=32
# tan z = sum T_k z^(2k+1), T_k from (tan z)'=1+tan^2 z
T=[F(1)]
for k in range(1,M+1):
    T.append(sum(T[i]*T[k-1-i] for i in range(k))/(2*k+1))
moments=[(T[k]*(pl/2)**(2*k+2)/2,T[k]*(pu/2)**(2*k+2)/2) for k in range(M+1)]
poly=[F(1)]
out=[]
for m in range(1,M+1):
    z=F(1,(2*m+1)**2)
    poly=[(u-z*v)/(1-z) for u,v in zip([0]+poly,poly+[0])]
    assert sum(poly)==1
    assert all(sum(co*F(1,(2*i+1)**(2*j)) for j,co in enumerate(poly))==0 for i in range(1,m+1))
    cond=sum(map(abs,poly))
    assert cond<F(5,3)
    low=sum(co*(l if co>0 else u) for co,(l,u) in zip(poly,moments))-1
    high=sum(co*(u if co>0 else l) for co,(l,u) in zip(poly,moments))-1
    bound=F(1,4*m*4**m*factorial(m)*factorial(m+1))
    assert -bound<=low<=high<=bound
    assert (low>0 if m%2==0 else high<0)
    if m in [1,2,4,8,16,32]:
        out.append(dict(m=m,bound=fmt(bound),error_low=fmt(low),error_high=fmt(high),
            normalized_cost=fmt(cond),rational_width=fmt(high-low)))
# Floating-point illustration only. Compute a prime-power reading from the two forms.
from math import isqrt
N=20000
sieve=[True]*(N+1)
for d in range(2,isqrt(N)+1):
    if sieve[d]:
        for j in range(d*d,N+1,d):sieve[j]=False
turn=set()
for y in range(-isqrt(2*N),isqrt(2*N)+1):
    for x in range(-isqrt(2*N),isqrt(2*N)+1):
        p=2*x*x+x*y+3*y*y
        if 1<p<=N and sieve[p]:turn.add(p)
power=[]
for p in sorted(turn):
    n=p
    j=1
    while n<=N:
        if j%3:power.append((n,3*log(p)))
        n*=p;j+=1
def read(t):
    terms=[w/sqrt(n)*(exp(-(t-log(n))**2/2)+exp(-(t+log(n))**2/2))/sqrt(2*pi) for n,w in power]
    return exp(.125+t/2)+exp(.125-t/2)-fsum(terms)
samples=[dict(t=j/8,reading=read(j/8)) for j in range(9)]
print(json.dumps(dict(script_sha=sha256(Path(__file__).read_bytes()).hexdigest(),reference_exact=True,
    displayed_rational_results_rounded=out,discriminant23_diagnostic_only=dict(terms=len(power),cutoff=N,
        truncation_bound=6*(log(N)/3+1/9)/N**3,samples=samples)),indent=2))

