"""Finite certificates for positivity and the exact residual factor."""
from fractions import Fraction as Q
from math import isqrt
from json import dumps

N=10000
A=[0]*(N+1)
B=A.copy()
for i in range(-isqrt(2*N),isqrt(2*N)+1):
    for j in range(-isqrt(2*N),isqrt(2*N)+1):
        p=i*i+i*j+6*j*j
        q=2*i*i+i*j+3*j*j
        if 1<=p<=N: A[p]+=1
        if 1<=q<=N: B[q]+=1

a=[(x-y)//2 for x,y in zip(A,B)]
m=[(x+2*y)//2 for x,y in zip(A,B)]
assert all((x|y)%2==0 for x,y in zip(A,B))

def conv(f,g):
    out=[0]*(N+1)
    for i in range(1,N+1):
        if f[i]:
            for j in range(1,N//i+1):
                out[i*j]+=f[i]*g[j]
    return out

def inv(f):
    out=[0]*(N+1)
    out[1]=1
    for i in range(1,N+1):
        for j in range(2,N//i+1):
            out[i*j]-=out[i]*f[j]
    return out

b=inv(a)
u=list(map(abs,b))
cube=conv(conv(u,u),u)
major=conv(conv(m,m),a)
res=[0]*(N+1)
res[1]=1
primes=[]
for p in range(2,N+1):
    if any(p%q==0 for q in primes if q*q<=p): continue
    primes.append(p)
    power,r={(2,2):(2,6),(2,-1):(3,4),(0,0):(4,3),(1,1):(2,3)}[m[p],a[p]]
    for _ in range(r):
        for i in range(1,N//(p**power)+1):
            res[i*p**power]+=res[i]
assert conv(cube,res)==major
u2,m2,ma=conv(u,u),conv(m,m),conv(m,a)
assert all(3*u[i]<=2*m[i]+a[i] for i in range(1,N+1))
assert all(3*u2[i]<=m2[i]+2*ma[i] for i in range(1,N+1))
assert all(x<=y for x,y in zip(cube,major))
# Check the rational flip directly at every coefficient, including both prime squares.
def rational_flip(z):
    g=b.copy()
    expect=[0]*(N+1)
    expect[1]=1
    for p in primes:
        if p>z:
            for n in range(p,N+1,p):
                if n%(p*p):g[n]*=-1
            local=[1,0,(1 if a[p]==-1 else 2),0,1]
        else:
            t=u[p]
            s=u[p*p] if p*p<=N else 0
            local=[1,2*t,2*s+t*t,2*t*s,s*s]
        for j in range(1,len(local)):
            for i in range(1,N//(p**j)+1):
                if i%p:expect[i*p**j]=expect[i]*local[j]
    assert list(map(abs,conv(b,g)))==expect
thresholds=[23,31,37,100]
for z in thresholds:rational_flip(z)
T=225
Ht=sum(Q(a[i],i) for i in range(1,T+1))
St=sum(a[:T+1])
lower=Ht-Q(St,T)-Q(2,isqrt(T))
assert lower>0
# Rigorous enclosing intervals. Integer rounding at scale 10^12.
scale=10**12
def prefixes(f):
    s=sum((scale*f[j])//j for j in range(1,N+1))
    return Q(s,scale),Q(s+N,scale)
low,high=prefixes(a)
low-=Q(sum(a),N)+Q(2,isqrt(N))
high+=-Q(sum(a),N)+Q(2,isqrt(N))
eps=[0 if i%23==0 else 1 if pow(i,11,23)==1 else -1 for i in range(N+1)]
el,eh=prefixes(eps)
el-=Q(sum(eps),N)
eh+=Q(5-sum(eps),N)
# Use primes at most 100, then the exact telescoping
# upper bound product_{n>100} (1-n^-2)^(-6) = (101/100)^6.
rl=Q(1)
for p in primes:
    if p>100:break
    power,r={(2,2):(2,6),(2,-1):(3,4),(0,0):(4,3),(1,1):(2,3)}[m[p],a[p]]
    rl*=Q(p**power,p**power-1)**r
rh=rl*Q(101,100)**6
def enclose(lo,hi,e=1):
    j,k=0,100000
    while j+1<k:
        mid=(j+k)//2
        if Q(mid,10000)**e<=lo:j=mid
        else:k=mid
    l,r=j,100000
    while l+1<r:
        mid=(l+r)//2
        if Q(mid,10000)**e>=hi:r=mid
        else:l=mid
    assert Q(j,10000)**e<=lo<=hi<=Q(r,10000)**e
    return [j,r]
bounds=dict(A=enclose(low,high),E=enclose(el,eh),R=enclose(rl,rh),
    K=enclose(low*el**2/rh,high*eh**2/rl,3))
print(dumps(dict(bounds_times_10000=bounds,N=N,T=T,Ht=str(Ht),St=St,lower=str(lower),lower_float=float(lower),
    residual_harmonic=sum(res[i]/i for i in range(1,N+1)),
    cube_residual_equal=True,mixtures_checked=N,parity_thresholds=thresholds),indent=2))



