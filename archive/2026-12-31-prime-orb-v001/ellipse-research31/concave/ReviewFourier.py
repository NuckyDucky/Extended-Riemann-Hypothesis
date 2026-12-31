from math import isqrt
from collections import Counter
import json
N=57500
a=[0]*(N+1)
# actual residual lattice, taking positive j only
for j in range(1,1+isqrt((24*N)//23),2):
    t=isqrt(24*N-23*j*j)
    for s in range(-((t-j)//6), (t+j)//6+1):
        n=j*j+(3*s*s-j*s)//2
        assert 1<=n<=N
        a[n]+=(-1 if s%2 else 1)
wc=[]
for c in range(2,65):
    v=[0]*c
    for i in range(1,(N if c==3 else 1024)+1):
        if c==64: v[0]+=abs(a[i])
        else: v[i%c]+=a[i]
        sq=2*sum(map(abs,v))**2
        assert sq<=i*c*c
        if sq==i*c*c:wc.append((c,i))
# Test all interval mean estimates (A), all centered bounds and mean-zero
mx=[]
for c in range(1,129):
    tc=sum(c%d==0 for d in range(1,c+1))
    rows=[]
    for s in range(2*c):
        r=[0]*c
        for k in range(c):
            n=((8*k+3*s+4*(s%2==0))**2+23*s*s)//16
            r[n%c]+=1-2*(s%2)
        rows.append(r)
    assert not any(map(sum,zip(*rows)))
    z=0
    for x in range(2*c):
        v=[0]*c
        for w in range(c):
            v=[a+b for a,b in zip(v,rows[(x+w)%(2*c)])]
            n=sum(map(abs,v))
            assert n*n<=c**3*tc,(x,w,c)
            if (2*x+w)%(2*c)==0:z=max(z,n)
    if c!=3 and c!=1: assert 25*z<=13*c*c
    if 25*z==13*c*c:mx.append(c)
print(json.dumps(dict(equalities=wc,maximizers=mx,N=N,c_max=128,means='passed')))
