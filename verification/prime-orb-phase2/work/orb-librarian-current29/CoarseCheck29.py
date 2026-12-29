"""Exact count comparison for RankPacking. No Lean imports or jobs."""
from collections import Counter
from time import perf_counter
from itertools import product
from fractions import Fraction
import json


def run(w):
    W = w-2
    ordinary = set(range(W,-1,-4))
    special = W%4==3
    mags = ordinary | ({1} if special else set())
    sites = [i for i in range(w+1) if abs(2*i-w) in mags]
    assert len(sites)==(w+1)//2+special
    full,sub = Counter(),Counter()
    exceptional = 0
    for a,b in product(range(w+1),repeat=2):
        t = min(a,b,w-a,w-b)
        j = abs(a-b)+t
        full[j,t] += 1
        if a in sites and b in sites:
            assert t>=1
            sub[j,t] += 1
            if special and min(abs(2*a-w),abs(2*b-w))==1:
                exceptional += 1
    assert sum(full.values())==(w+1)**2
    assert sum(full[j,0] for j in range(w+1))==4*w
    assert sum(sub.values())==len(sites)**2
    assert exceptional==(4*len(sites)-4 if special else 0)
    assert sum(v for (j,t),v in sub.items() if t==1)==(4*len(sites)-4 if W else 1)
    packed = square = 0
    bins = []
    max_tail = Fraction()
    for j in range(w+1):
        b = abs(2*j-w)
        depth = min(j,w-j)
        unit = 1<<depth
        total = coarse = top = extra = 0
        for t in range(depth+1):
            L = w-2*t
            u,v = j-t,w-j-t
            mu = (1+(u>0))*(1+(v>0))
            assert full[j,t]==mu
            keep = L in mags and b in mags
            assert sub[j,t]==(mu if keep else 0)
            total += mu*(unit>>t)
            if keep:
                assert (1<<u)*(1<<t)==1<<j and (1<<v)*(1<<t)==1<<(w-j)
                coarse += mu*(unit>>t)
                if L==W:
                    top += mu*(unit>>t)
                if special and L==1:
                    assert b==1 and mu==2
                    extra += mu*(unit>>t)
        square += (total+unit-1)//unit
        if not coarse:
            continue
        assert b in mags
        tail = Fraction(coarse-top,unit)
        assert tail<Fraction(2,3)
        max_tail = max(max_tail,tail)
        groups = (coarse+unit-1)//unit
        assert groups==(1 if b==W else 3)
        packed += groups
        bins.append([j,sub[j,1],str(tail),str(Fraction(extra,unit)),groups])
    assert len(bins)==len(sites)
    assert packed==(1 if w==2 else 3*len(sites)-4)
    claimed = 3*w//2 if w%2==0 else 3*((w+1)//2)+6
    assert packed<=claimed
    return dict(w=w,full=(w+1)**2,selected=len(sites)**2,exceptional=exceptional,
                full_groups=square,coarse_groups=packed,note_cap=claimed,
                max_tail=str(max_tail),detail=bins if w==5 else [])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("assertions required")
    start = perf_counter()
    rows = [run(w) for w in range(2,129)]
    print(json.dumps(dict(widths=len(rows),full=sum(r['full'] for r in rows),
                          selected=sum(r['selected'] for r in rows),
                          examples=rows[:8],seconds=round(perf_counter()-start,4))))
