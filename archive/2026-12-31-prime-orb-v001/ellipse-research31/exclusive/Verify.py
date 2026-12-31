"""Exact independent test of single-hit extraction solely from the two integer forms."""
import json, hashlib
from math import isqrt, comb
from pathlib import Path

N=100_000
A, B = [0]*(N+1), [0]*(N+1)
r=isqrt(2*N)
for x in range(-r,r+1):
    for y in range(-r,r+1):
        a=x*x+x*y+6*y*y
        b=2*x*x+x*y+3*y*y
        if 0<a<=N:
            A[a]+=1
        if 0<b<=N:
            B[b]+=1
X=[int(a>0 and b==0) for a,b in zip(A,B)]
Y=[int(b>0 and a==0) for a,b in zip(A,B)]
primes=[False,False]+[True]*(N-1)
for p in range(2,isqrt(N)+1):
    if primes[p]:
        for j in range(p*p,N+1,p):
            primes[j]=False
P=[int(primes[n] and A[n]+2*B[n]==4 and A[n]-B[n]==-2) for n in range(N+1)]
recover=Y[:]
Z=[0]*(N+1)
Z[1]=1
for d in range(1,N+1):
    for m in range(2,N//d+1):
        if X[m]:
            Z[d*m]-=Z[d]
            recover[d*m]-=recover[d]
if recover != P:
    raise ValueError('quotient')
def conv(f,g):
    out=[0]*(N+1)
    for d in range(1,N+1):
        if f[d]:
            for m in range(1,N//d+1):
                out[d*m]+=f[d]*g[m]
    return out
if conv(X,P)!=Y or conv(Z,Y)!=P or conv(Z,X)!=[0,1]+[0]*(N-1):
    raise ValueError('convolution')
if any(abs(z)>1 for z in Z):
    raise ValueError('inverse')
omega=[0]*(N+1)
for p in range(2,N+1):
    if primes[p]:
        for n in range(p,N+1,p):
            omega[n]+=1
stage=Y[:]
U=X[:]
U[1]-=1
starts=[]
distinct_starts=[]
generators=[n for n in range(2,N+1) if Z[n]==-1 and omega[n]==1]
threshold=2
for r in range(5):
    err=[(-1)**r*(s-p) for s,p in zip(stage,P)]
    cutoff=2*23**(r+1)
    if min(err)<0 or any(err[:cutoff]) or (cutoff<=N and err[cutoff]!=1):
        raise ValueError(('stage',r))
    starts.append(dict(r=r,first_error=next((n for n,t in enumerate(err) if t),None)))
    stage=[y-s for y,s in zip(Y,conv(U,stage))]
    truncated=conv([z if w<=r else 0 for z,w in zip(Z,omega)],Y)
    threshold*=generators[r]
    first=next((n for n in range(1,N+1) if truncated[n]!=P[n]),None)
    if first!=(threshold if threshold<=N else None):
        raise ValueError(('distinct cutoff',r,first))
    distinct_starts.append(dict(r=r,first_error=first))
    for n in range(1,N+1):
        expected=P[n]+(Y[n]*(-1)**r*comb(omega[n]-2,r) if omega[n]>=2 else 0)
        if truncated[n]!=expected:
            raise ValueError(('species',r,n))
print(json.dumps(dict(script=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    cutoff=N, exclusive_A=sum(X), exclusive_B=sum(Y), turn_primes=sum(P),
    inverse_support=sum(map(abs,Z)),
    tests=['X*P=Y','Z*Y=P','Z*X=unit','recursive quotient=P','abs(Z)<=1',
           'alternating recovery stage error','truncated species error'],
    alternating_starts=starts,
    distinct_starts=distinct_starts,first_generators=generators[:10],
    sample={n: [A[n],B[n],X[n],Y[n],P[n],Z[n]] for n in (1,2,3,4,5,6,8,23,29,31,46,58,59,841,899)}),indent=2))
