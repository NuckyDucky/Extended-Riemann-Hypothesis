"""Run with python -I -B UncrossSmall29.py. No external inputs."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def local(k):
    for p,q in product(range(-k,k+1,2),repeat=2):
        A,B=(p-q)//2,(p+q)//2
        u,v=k-abs(B),abs(B)
        assert abs(A)<=u and (u-A)%2==0
        assert (A+B,B-A,-A-B,A-B)==(p,q,-p,-q)

def check(n,bound,k):
    edges=list(combinations(range(n),2))
    moves=[tuple(edges.index(e) for e in ((a,c),(b,d),(a,b),(c,d),(b,c),(a,d)))
           for a,b,c,d in combinations(range(n),4)]
    def energy(g):
        return sum(w*(b-a)*(n-b+a) for w,(a,b) in zip(g,edges))
    def orientations(g):
        S={(0,)*n}
        for w,(a,b) in zip(g,edges):
            if w:
                S={tuple(x+t*((i==a)-(i==b)) for i,x in enumerate(z))
                   for z in S for t in range(-w,w+1,2)}
        return S
    counts=Counter()
    @lru_cache(None)
    def visit(g):
        S=orientations(g)
        counts['states']+=1
        for i,j,h,l,r,s in moves:
            if min(g[i],g[j])<k: continue
            counts['choices']+=1
            total=set()
            for u in range(k+1):
                child=list(g)
                for idx,t in zip((i,j,h,l,r,s),(-k,-k,u,u,k-u,k-u)):
                    child[idx]+=t
                child=tuple(child)
                assert energy(child)+2*k<=energy(g)
                T=visit(child)
                counts['fixed_fail']+=int(not S<=T)
                total.update(T)
            assert S<=total
            counts['inclusions']+=len(S)
            counts['strict']+=int(S!=total)
        return S
    for g in product(range(bound+1),repeat=len(edges)):
        visit(g)
    print(n,bound,k,dict(counts))
    visit.cache_clear()

def cuts(g,l):
    return max(sum(l[i] for i in range(4) if mask>>i&1)-
               sum(w for i,j,w in g if ((mask>>i)^(mask>>j))&1)
               for mask in range(16))

def square(k):
    G=[(0,2,k),(1,3,k)]
    H=[[(0,1,u),(2,3,u),(1,2,k-u),(0,3,k-u)] for u in range(k+1)]
    def gap(l):return min(cuts(h,l) for h in H)-cuts(G,l)
    assert gap((k,-k,k,-k))==-2*k
    assert gap((k,0,-k,0))==k%2
    # For every split with b=(1,1,1,1) the best child matches or beats G.
    assert max(gap(l) for l in product((-1,1),repeat=4))==0
    if k>=3 and k%2:
        assert max(gap((a,0,c,0)) for a,c in product((-2,0,2),repeat=2))==0

if __name__=='__main__':
    for k in range(1,65):
        local(k)
        square(k)
    for case in ((4,2,1),(4,2,2),(5,1,1)):
        check(*case)
