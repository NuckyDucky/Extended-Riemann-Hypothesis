"""Finite arithmetic checks. Run python -B HelixAggregate.py with assertions."""
from itertools import product, permutations
from math import isqrt, prod, comb
from functools import lru_cache
from HelixFaults import chi


@lru_cache(None)
def ellipse(n,a):
    # 4 a n = (2 a x + y)^2 + 23 y^2, a=1 or 2
    r=isqrt(4*a*n//23)
    total=0
    for y in range(-r,r+1):
        z=4*a*n-23*y*y
        t=isqrt(z)
        if t*t==z:
            total+=sum((u-y)%(2*a)==0 for u in {t,-t})
    return total


def examples():
    p=(13,3,29,2)
    left,right=(12,4901),(116,507)
    for n in left+right:
        assert (ellipse(n,1),ellipse(n,2))==(4,4)
    def totals(m):
        return tuple(sum(ellipse(m*x,1) for x in S) for S in (left,right))
    cube=[prod(y**x for x,y in zip(e,p)) for e in product(range(2),repeat=4)]
    assert all(a==b for a,b in map(totals,cube))
    assert totals(116)==(30,34)
    print("Direct lattice counts, 16 equal pairs on squarefree multipliers, multiplier 116:",totals(116))
    p=(2,3,13)
    seen=set()
    for m in range(1,41):
        for a in [1,2]:
            T={(i,j):ellipse(m*p[i]*p[j]**2,a) for i,j in permutations(range(3),2)}
            assert T[0,1]+T[1,2]+T[2,0]==T[1,0]+T[2,1]+T[0,2]
            if a==1: seen.add(tuple(T.values()))
    print("Directed triangles, both ellipses through 40 multipliers, distinct A vectors",len(seen))


def det(B):
    A=[list(r) for r in B]
    c=1
    s=1
    for k in range(len(A)-1):
        i=next((i for i in range(k,len(A)) if A[i][k]),None)
        if i is None: return 0
        if i!=k:
            A[k],A[i]=A[i],A[k]
            s=-s
        a=A[k]
        for i in range(k+1,len(A)):
            b=A[i]
            for j in range(k+1,len(A)):
                z=b[j]*a[k]-a[j]*b[k]
                assert z%c==0
                b[j]=z//c
        c=a[k]
    return s*A[-1][-1]


def hankel(d):
    E=list(product(range(4),*([range(2)]*(d-1))))
    for c,r in [(2,8),(-1,4)]:
        def count(e,f):
            u=[x+y+1 for x,y in zip(e,f)]
            return (2*prod(u)+2*c*prod(map(chi,u)))//3
        A=[[count(e,f) for f in E] for e in E]
        assert abs(det(A))==r**(2**d)
    print("Both Hankel determinants at d =",d,"matrix size",len(E))


def schedule(d,K,L):
    E=list(product(range(2),repeat=d))
    D=[x for x in E if sum(x)<=K or sum(x)>=d-L]
    I=[x for x in E if d-L<=sum(x)<=K]
    queries=list(D)
    for x in I:
        y=list(x)
        if sum(x): y[y.index(1)]=2
        else: y[0]=3
        queries.append(tuple(y))
    # For the mass side use a(j)=1+j, b(j)=1-2j.
    # For the periodic side take their unique zero-sum period-three extensions.
    columns=[(x,False) for x in E if sum(x)<=K]+[(x,True) for x in E if sum(x)>=d-L]
    assert len(columns)==len(queries)
    def entry(j,t,cyclic):
        if cyclic: return ((1,2,-3),(1,-1,0))[t][j%3]
        return 1+(1-3*t)*j
    H=[[prod(entry(x,z,r) for x,z in zip(j,t)) for t,r in columns] for j in queries]
    if I and not any(I[0]):
        # Empty overlap row uses a difference, actual determinant is still odd.
        assert sum(I[0])==0
    assert det(H)%2==1


if __name__=="__main__":
    examples()
    for d in range(1,6):
        hankel(d)
        for K in range(d+1):
            for L in range(K+1):
                schedule(d,K,L)
        print("All",comb(d+2,2),"capped K,L schedules have odd determinant at d =",d)
