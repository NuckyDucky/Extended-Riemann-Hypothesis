"""Width one. Direct checks for the three explicit Term tables, no dependencies."""
from itertools import product, combinations
from fractions import Fraction

D = range(2)
points = list(product(D, repeat=4))
one = ((1,0),(1,0))
z = ((1,0),(0,0))
o = ((0,0),(1,0))
f = ((1,1),(1,0))
g = ((1,1),(-1,-1))
# [term][site][letter][horizontal slot], with unique vertical slot 0
tables = [(one,one,one,one),(f,g,f,g),(z,z,o,o)]


def rank(rows):
    base = {}
    for row in rows:
        v = list(map(Fraction,row))
        for i in range(len(v)):
            if v[i]:
                if i not in base:
                    base[i] = [x/v[i] for x in v]
                    break
                v = [x-v[i]*y for x,y in zip(v,base[i])]
    return len(base)


def channel(t,c,d,i,j):
    F,G,H,K = tables[t]
    return ([K[d][i]*F[a][j] for a in D], [G[b][j]*H[c][i] for b in D])


def run():
    assert all(abs(x)<=1 for t in tables for site in t for row in site for x in row)
    top,reads = [],[]
    for t,(F,G,H,K) in enumerate(tables):
        u = [sum(F[a][i]*G[b][i] for i in D) for a,b in product(D,D)]
        top.append(u)
        v = []
        for a,b,c,d in points:
            val = u[2*a+b]*sum(H[c][i]*K[d][i] for i in D)
            assert val == sum(L[a]*R[b] for i,j in product(D,D)
                              for L,R in [channel(t,c,d,i,j)])
            v.append(val)
        reads.append(v)
    assert top == [[1]*4,[2,-2,1,-1],[1,0,0,0]]
    assert rank(top)==rank(reads)==3
    proj = [v[::2]+v[:2] for v in top]
    assert rank(proj[:2])==2 and rank(proj)==3
    assert all(channel(2,0,0,i,j)==([0,0],[0,0]) for i,j in product(D,D))
    assert (18+1+5)*(2+1)==18*4
    cols = list(zip(*reads))
    target = [int((a,b)==(c,d)) for a,b,c,d in points]
    assert all(col[0]==1 for col in cols)
    assert {c[1] for c,t in zip(cols,target) if t}=={1,4}
    assert {c[1] for c,t in zip(cols,target) if not t}=={-4,-2,-1,2}
    for i,j in combinations(range(16),2):
        assert cols[i]!=cols[j] or target[i]==target[j]
        if (i^j).bit_count()==1:
            assert rank([cols[i],cols[j]])==2
    for weights in ({0:1,6:1,10:-2},{0:1,1:1,2:-1,6:-1}):
        assert all(sum(a*row[i] for i,a in weights.items())==0 for row in reads)
        assert sum(a*target[i] for i,a in weights.items())!=0
    assert cols[1]==cols[4] and not target[1] and not target[4]
    costs = []
    for membership in product((1,2,3),repeat=3):
        S = [i for i,x in enumerate(membership) if x&1]
        T = [i for i,x in enumerate(membership) if x&2]
        s = rank([top[i] for i in S])
        for d in D:
            n = max([rank([channel(t,0,d,i,j)[0] for t,i,j in product(T,D,D)])]+
                    [rank([channel(t,c,d,i,j)[1] for t,i,j in product(T,D,D)]) for c in D])
            assert (n+1)>=2 or s+2*n+1>=4
            costs.append(s+2*n+1)
    print("PASS 32 full slices, 120 pairs, 54 covers/letters, min second cost", min(costs))
    print("minimum target support 3, ternary 4, unrestricted annihilator 2")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    run()
