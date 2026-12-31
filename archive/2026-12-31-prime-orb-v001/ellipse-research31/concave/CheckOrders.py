"""Exact finite cross-checks for diagonal thresholds and the representation recursion."""
import math,json,itertools
from fractions import Fraction as F
cases = [(2,1,2,8),(3,1,3,8),(4,3,16,52),(5,3,25,12736)]
a = [0]*12737
for j in range(1,1+math.isqrt(24*12736//23),2):
    if j%3==0:continue
    for k in range(1,1+math.isqrt(24*12736-23*j*j),2):
        if k%3==0:continue
        n,r=divmod(23*j*j+k*k,24)
        assert r==0
        a[n]+=1 if (j*k)%12 in (1,11) else -1
thresholds=[]
for C,p,q,N in cases:
    # upper rational approximations with 10^12 denominators
    m=10**12
    upper=(math.isqrt(24*m*m//23)+1+2*(math.isqrt(m*m//N)+1))
    assert q*upper**2 < 9*p*m*m
    equalities=[]
    for c in range(C,129):
        v=[0]*c
        for n in range(1,N+1):
            if c<128:v[n%c]+=a[n]
            else:v[0]+=abs(a[n])
            test=q*sum(map(abs,v))**2-p*c*c*n
            assert test<=0
            if test==0:equalities.append((c,n))
    thresholds.append(dict(c=C,upper=upper,checks=(129-C)*N,equalities=equalities))
def mob(n):
    ds=[d for d in range(2,n+1) if not n%d and all(d%i for i in range(2,d))]
    return 0 if any(not n%(d*d) for d in ds) else (-1)**len(ds)
def char(D,o,N,j,n):
    h=sum(mob(d)*((N*D)**(n//d)-(-j*D)**(n//d)) for d in range(1,n+1)
        if n%d==0 and d%o==0)
    assert h%n==0
    return h//n
s3char=[[1,1,1],[1,-1,1],[2,0,-1]]
# S3 x (C2)^r, with r=0,1,2,3; verify character multiplicities and formal log
ct=0
for r in range(4):
    D=6*2**r
    for N in [2,16,32]:
        for j in range(N):
            for n in range(1,25):
                for x in s3char:
                    for y in range(2**r):
                        h=0
                        for o,sz,tr in zip([1,2,3],[1,3,2],x):
                            for z in range(2**r):
                                e=math.lcm(o,2 if z else 1)
                                h+=sz*tr*(-1)**((z&y).bit_count())*char(D,e,N,j,n)
                        assert h%D==0 and h>=0
                        ct+=1
                for o in [1,2,3,6]:
                    s=sum(n//d*char(D,o//math.gcd(d,o),N,j,n//d)
                          for d in range(1,n+1) if n%d==0)
                    assert s==((N*D)**n-(-j*D)**n if o==1 else 0)
print(json.dumps(dict(thresholds=thresholds,multiplicities=ct),indent=2))
