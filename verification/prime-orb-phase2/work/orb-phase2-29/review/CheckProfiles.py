"""Finite rational checks of the gap construction in Covering.md."""
from fractions import Fraction as F
from itertools import count
from math import isqrt, sqrt


def gaps(k):
    n = 2*k
    q = next(p for p in count(n*(n+1)//2+1)
             if all(p%d for d in range(2, isqrt(p)+1)))
    start = 0
    out = []
    for t in range((n+2)*q, 2*q, -1):
        phase = next(p for p in range(q)
                     if all((j*t+p)//q == (j*(t-1)+p)//q for j in range(1,n+1)))

        def locate(v):
            if v%q == 0:
                return 0
            return next(i for i in range(q) if i*v%q == phase)

        cut = n + (locate(t)-start-n)%q
        for i in range(start,start+cut+n):
            out.append(((i+1)*t)//q - (i*t)//q)
        start = (locate(t-1)+n)%q
    out.extend([2]*(2*n))
    prefix = [0]
    for a in out:
        prefix.append(prefix[-1]+a)
    for i in range(k,len(out)-k+1):
        for j in range(1,k+1):
            assert abs(2*prefix[i] - prefix[i-j] - prefix[i+j]) <= 1
    return out


def profile(k):
    left = [1]*(2*k)
    for d in gaps(k):
        left.extend([0,2])
        left.extend([1]*(d-2))
    return left+[0]+left[::-1]


def check(x, radius, k=0):
    # Every truncated sum is a lower bound. Digits are in {0,1,2}.
    assert sum(x) == len(x)-1 and min(x)==0 and max(x) <= 2
    scale = 4**radius
    a = 0
    left = []
    for v in x:
        left.append(a)
        a = (a + v*scale)//4
    b = 0
    even = scale
    odd2 = 2*scale
    continuous2 = scale*scale
    for i in range(len(x)-1,-1,-1):
        if x[i] == 0:
            a = left[i]
            even = min(even, a+b)
            odd2 = min(odd2, 4*a+b, a+4*b)
            continuous2 = min(continuous2,4*a*b)
        b = (b+x[i]*scale)//4
    e = F(even,scale)
    o = F(odd2,2*scale)
    c2 = F(continuous2,scale*scale)
    if k:
        loss = F(2,16**k)
        assert min(e,o) >= F(11,12)-loss
        assert c2 >= F(7,9)-4*loss
    return e,o,c2


if __name__ == '__main__':
    example = [1,1,0,2,1,0,2,0,1,2,0,1,1]
    e,o,c2 = check(example,len(example))
    assert min(e,o)>F(13,15)
    print('counterexample',example,'min even',e,'min odd or 1',o)
    print('K | width | lower bound on even | odd | continuous')
    for k in range(1,6):
        x = profile(k)
        e,o,c2 = check(x,4*k+5,k)
        print(k,len(x)-1,float(e),float(o),sqrt(c2),sep=' | ')
