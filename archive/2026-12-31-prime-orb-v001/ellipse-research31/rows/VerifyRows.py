"""Independent exact row audit. Uses parity partitions and integer endpoints."""
import json
from math import isqrt
from collections import Counter

def a(x,y): return x*x+x*y+6*y*y
def b(x,y): return 2*x*x+x*y+3*y*y

def audit(t):
    M=isqrt(2*t)
    points=range(-M,M+1)
    delta=Counter()
    totals=Counter()
    for x in points:
        for y in points:
            n=a(x,y)
            if n<=t:
                delta[n]+=1
                if (x+y)%2:
                    s,k=2*y,(x-y-1)//2
                    assert (s//2+1+2*k,s//2)==(x,y)
                    assert (3*s+4+8*k)**2+23*s*s==16*n
                    totals['positive']+=1
                else:
                    u,v=(x+3*y)//2,(y-x)//2
                    assert (u+v)%2==0 and b(u,v)==n
                    assert ((u-3*v)//2,(u+v)//2)==(x,y)
                    totals['shared A']+=1
            n=b(x,y)
            if n<=t:
                delta[n]-=1
                if (x+y)%2:
                    s,k=x+y,-y
                    assert (s+k,-k)==(x,y)
                    assert (3*s+8*k)**2+23*s*s==16*n
                    totals['negative']+=1
                else:
                    u,v=(x-3*y)//2,(x+y)//2
                    assert (u+v)%2==0 and a(u,v)==n
                    assert ((u+3*v)//2,(v-u)//2)==(x,y)
                    totals['shared B']+=1
    assert totals['shared A']==totals['shared B']
    N=isqrt(16*t//23)
    for s in range(-N,N+1):
        shift=3*s+(0 if s%2 else 4)
        d=isqrt(16*t-23*s*s)
        lo=-((d+shift)//8)
        hi=(d-shift)//8
        for k in (lo-1,hi+1):
            assert (shift+8*k)**2+23*s*s>16*t
        for k in range(lo,hi+1):
            n=b(s+k,-k) if s%2 else a(s//2+1+2*k,s//2)
            assert 0<n<=t and (shift+8*k)**2+23*s*s==16*n
            delta[n]+=1 if s%2 else -1
            totals['row points']+=1
    assert totals['row points']==totals['positive']+totals['negative']
    assert not any(delta.values())
    return dict(totals)

print(json.dumps({t:audit(t) for t in [0,1,23,63,64,827,828,100000]}, indent=2))
