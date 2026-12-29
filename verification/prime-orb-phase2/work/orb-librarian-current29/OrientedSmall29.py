"""Python 3.10+. Only exact integer arithmetic. No input files."""
from collections import Counter
from itertools import combinations, product

N=range(4)
edges=list(combinations(N,2))  # 01 02 03 12 13 23
sets=[tuple(i for i in N if mask>>i&1) for mask in range(16)]
nested=[(a,b,b^a) for a,b in product(range(16),repeat=2) if a&b==a]

def cuts(g):
    return [sum(w for w,(i,j) in zip(g,edges) if (i in S)!=(j in S)) for S in sets]

def outcomes(g,k):
    # All terminal graphs. Only diagonals 02 and 13 ever cross.
    a,b,c,d,e,f=g
    r=min(b,e)//k
    for u in range(r*k+1):
        for v in range(r*k-u+1):
            yield (a+u,b-r*k,c+v,d+v,e-r*k,f+u)

def orientations(g):
    for flow in product(*(range(-w,w+1,2) for w in g)):
        z=[0]*4; reach=[1<<i for i in N]
        for p,w,(i,j) in zip(flow,g,edges):
            z[i]+=p; z[j]-=p
            if p>-w:reach[i]|=1<<j
            if p<w:reach[j]|=1<<i
        for i,j in product(N,N):
            if reach[j]>>i&1:reach[j]|=reach[i]
        yield tuple(z),reach

def test(g,k,boxes,stats):
    C=cuts(g)
    deg=[C[1<<i] for i in N]
    H=[cuts(h) for h in outcomes(g,k)]
    O=list(orientations(g))
    memo={}
    def single(l):
        if l in memo:return memo[l]
        p=sum(((l[i]+deg[i])%2)<<i for i in N)
        s=[sum(l[i] for i in S) for S in sets]
        f=[x-y for x,y in zip(s,C)]
        d=max(f)
        alt=min(max(x-y for x,y in zip(s,c)) for c in H)
        # Independent exhaustive minimization over edge orientations.
        best=10**9
        for z,reach in O:
            t=[x-y for x,y in zip(l,z)]
            cost=sum(x for x in t if x>0)
            if cost<best:best,T,R=cost,t,reach
        def pre(j):
            m=sum(1<<i for i in N if T[i]>=j)
            return sum(1<<i for i in N if R[i]&m)
        a,b=pre(2),pre(1)
        rhs=max(f[i]+f[j]+(p&u).bit_count() for i,j,u in nested)
        assert rhs==2*best==f[a]+f[b]+(p&(b^a)).bit_count()
        assert d<=best<=d+p.bit_count()//2 and alt<=best
        memo[l]=(alt-d,best-d)
        return memo[l]
    for b in boxes:
        vals=[single(l) for l in product(*(range(-x,x+1,2) for x in b))]
        delta,ori=map(max,zip(*vals))
        half=sum((x+y)%2 for x,y in zip(b,deg))//2
        assert 0<=delta<=ori<=half
        if min(g[1],g[4])>=k:
            stats[delta,ori,half]+=1
            if (delta,ori,half) not in seen and min(b)>0:
                seen.add((delta,ori,half))
                print((delta,ori,half),g,k,b,[(l,t) for l,t in memo.items() if all(abs(x)<=y and (x-y)%2==0 for x,y in zip(l,b)) and t[1]==ori][:1])
    return len(memo)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    seen=set(); stats=Counter()
    boxes=list(product(range(3),repeat=4))
    total=sum(test(g,1,boxes,stats) for g in product(range(2),repeat=6))
    print("simple",total,sorted(stats.items()))
    stats.clear()
    extra=0
    for k in range(2,6):
        stats.clear()
        extra+=test((0,k,0,0,k,0),k,[(k,0,k,0)],stats)
        assert stats=={(k%2,k%2,k%2):1}
    print("weighted",extra)
