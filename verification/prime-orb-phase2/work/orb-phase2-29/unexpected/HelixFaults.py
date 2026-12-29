"""Finite certificates for twelve fixed ellipse counts at half-height six."""
from itertools import combinations, combinations_with_replacement, product
from math import prod, comb
from collections import Counter


def check(sets, q):
    assert len(set(sets)) == len(sets)
    m = 12
    assert all(len(S)==m//2 and 0<=min(S)<=max(S)<m for S in sets)
    assert min(len(A-B) for A in sets for B in sets if A!=B)==q
    degree = [sum(i in A for A in sets) for i in range(m)]
    assert min(degree)>=4
    print("distance",q,"axes",len(sets),"selected per row",sorted(set(degree)))


def residue(x,p):
    if x%p==0: return 0
    return 1 if pow(x,(p-1)//2,p)==1 else -1


def large():
    check([frozenset(A) for A in combinations(range(12),6)],1)
    Q=[[0 if i==j else 1 if min(i,j)==0 else residue(i-j,5)
        for j in range(6)] for i in range(6)]
    def word(v):
        return v+tuple(sum(x*y for x,y in zip(v,col))%3 for col in zip(*Q))
    S=set()
    for v in product(range(3),repeat=6):
        A=frozenset(j for j,x in enumerate(word(v)) if x)
        if len(A)==6:
            S.add(A)
    assert len(S)==132
    assert len(set(B for A in S for B in combinations(sorted(A),5))) == comb(12,5)
    check(sorted(S,key=sorted),2)
    H=[[1 if min(i,j)==0 else -1 if i==j else residue(i-j,11)
        for j in range(12)] for i in range(12)]
    assert all(sum(x*y for x,y in zip(v,w))==0 for v,w in combinations(H,2))
    check([frozenset(i for i,x in enumerate(h) if x==s)
           for h in H[1:] for s in (-1,1)],3)

def chi(x):
    return (0,1,-1)[x%3]

def traces(d):
    for x in product([1,2,3,6],repeat=d):
        if 6%prod(x): continue
        b=6//prod(x)
        for u in sorted({a*2*t*chi(b//t) for t in range(1,b+1) if not b%t for a in [-1,2]}):
            yield x,u

def value(f,e):
    x,u=f
    P=prod(t+r for t,r in zip(x,e))
    w=12//prod(x)*P+u*chi(P)
    assert w%3==0
    return w//3


def small(d,q,E):
    assert len(E)==12
    V={f:tuple(value(f,e) for e in E) for f in traces(d)}
    h=min(sum(x!=y for x,y in zip(v,w)) for v,w in combinations(V.values(),2))
    assert h>=q
    print("distance",h,"axes",d,"maximum exponent",max(map(max,E)),"traces",len(V))


def impossible(d,q,K):
    E=list(product(range(K+1),repeat=d))
    rows=[tuple(value(f,e) for e in E) for f in traces(d)]
    agree={frozenset(i for i,(a,b) in enumerate(zip(f,g)) if a==b)
           for f,g in combinations(rows,2)}
    maximal=sorted((u for u in agree if not any(u<v for v in agree)),
                   key=len, reverse=True)
    tests=0
    for S in combinations_with_replacement(range(len(E)),12):
        n=Counter(S)
        assert any(sum(n[i] for i in u)>12-q for u in maximal)
        tests+=1
    assert tests==comb(len(E)+11,12)
    print("No 12-reading schedule, axes",d,"distance",q,"cap",K,"multisets",tests)


if __name__=="__main__":
    large()
    P=[tuple(1 if i in A else 3 for i in range(4))
       for A in combinations(range(4),2)]
    small(4,4,P*2)
    f,g=((1,1,1,1),-12),((1,1,1,2),12)
    assert f in list(traces(4)) and g in list(traces(4))
    assert all(value(f,e)==value(g,e)==12 for e in product(range(2),repeat=4) if sum(e)==2)
    small(2,6,[(0,1),(1,0),(3,1),(1,3)]*3)
    impossible(2,5,2)
    small(1,7,[(x,) for x,k in enumerate([2,2,3,3,2]) for _ in range(k)])
    impossible(1,7,3)
    small(1,8,[(3,),(4,),(5,)]*4)
    impossible(1,8,4)
