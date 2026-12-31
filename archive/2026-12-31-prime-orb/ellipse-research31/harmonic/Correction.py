"""Independent local factor and explicit-bound checks. Only standard library."""
from math import comb, log
from fractions import Fraction
import json
def mul(a,b,N):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]
def geom(k,m,N):
    return [comb(m+i//k-1,m-1) if i%k==0 else 0 for i in range(N+1)]
def powers(k,m,N):
    return [comb(m,i//k) if i%k==0 else 0 for i in range(N+1)]
N=90
turn=[1,1,1]+[0]*(N-2)
turn3=mul(turn,mul(turn,turn,N),N)
data={
 "identity":(powers(1,6,N),geom(2,6,N),geom(1,6,N)),
 "turn":(turn3,geom(3,4,N),mul(geom(1,3,N),geom(3,1,N),N)),
 "inert":(powers(2,3,N),geom(4,3,N),geom(2,3,N)),
 "ramified":(powers(1,3,N),geom(2,3,N),geom(1,3,N))}
for u3,r,major in data.values(): assert mul(u3,r,N)==major
def loss(Y): return 1+2*log(Y)+log(Y)**2/2
def candidates(limit):
    a=[]
    for i in range(limit.bit_length()):
        for j in range(limit.bit_length()):
            n=8**i*27**j
            if n>limit: break
            a.append((n,comb(3+i,3)*comb(3+j,3)))
    H=Fraction(0)
    for n,r in sorted(a):
        H+=Fraction(r,n)
        yield n,H
def best(D):
    x,T,H=min((loss(T*D**3)/float(h),T,h) for T,h in candidates(10**9))
    return dict(D=D,T=T,lower=str(H),old=(loss(D**3)*(5401/2520)**2)**(1/3),
             new=(x*(5401/2520)**2)**(1/3))
print(json.dumps(dict(local_degrees=[0,N],cases=list(data),illustrations=[best(10**k)
    for k in (3,6,9,12,20,50,100)],limiting_ratio=float(Fraction(7,8)*Fraction(26,27))**(4/3)),indent=2))
