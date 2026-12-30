"""Exact checks for the four signed width-one tables. No external dependencies."""
from fractions import Fraction
from itertools import product, combinations


J0 = ((1,0),(1,0))
F = ((1,1),(1,0))
G = ((1,1),(-1,-1))
H = ((1,0),(1,1))
Z = ((1,0),(0,0))
O = ((0,0),(1,0))
# [term][site][letter][horizontal slot], unique vertical index 0
tables = [(J0,J0,J0,J0),(F,G,F,G),(H,H,F,G),(Z,Z,O,O)]
D = range(2)
P = range(4)


def rank(rows):
    base = {}
    for row in rows:
        v = list(map(Fraction,row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in base:
                base[i] = [x/v[i] for x in v]
                break
            v = [x-v[i]*y for x,y in zip(v,base[i])]
    return len(base)


def reflected(t,c,d,i,j):
    f,g,h,k = tables[t]
    return [k[d][i]*f[a][j] for a in D], [g[b][j]*h[c][i] for b in D]


def run():
    assert all(abs(x)<=1 for t in tables for f in t for row in f for x in row)
    M = (2,-2,1,-1)
    N = (1,1,1,2)
    assert len({Fraction(x,y) for x,y in zip(M,N)})==4
    tops = []
    cols = {(p,q):[] for p,q in product(P,repeat=2)}
    for t,(f,g,h,k) in enumerate(tables):
        top = [sum(f[a][i]*g[b][i] for i in D) for a,b in product(D,repeat=2)]
        tops.append(top)
        for (p,q),col in cols.items():
            a,b = divmod(p,2)
            c,d = divmod(q,2)
            val = top[p]*sum(h[c][i]*k[d][i] for i in D)
            assert val==sum(l[a]*r[b] for i,j in product(D,repeat=2)
                            for l,r in [reflected(t,c,d,i,j)])
            col.append(val)
    for (p,q),col in cols.items():
        assert col==[1,M[p]*M[q],N[p]*M[q],int(p==0 and q==3)]
    assert rank(tops[:3])==3 and rank(tops)==rank(cols.values())==4
    proj = [r[::2]+r[:2] for r in tops]
    assert rank(proj[:3])==2 and rank(proj)==3
    assert all(reflected(3,0,0,i,j)==([0,0],[0,0]) for i,j in product(D,repeat=2))
    assert (18+1+5)*(2+1)==18*4
    assert all(rank([x[:3],y[:3]])==2 for x,y in combinations(cols.values(),2))
    for witness,hit in [({(1,1):1,(2,1):1,(3,3):-2},-1),
                        ({(0,0):1,(0,1):1,(1,2):-1,(1,3):-1},1)]:
        assert all(sum(a*cols[pq][i] for pq,a in witness.items())==0 for i in P)
        assert sum(a for (p,q),a in witness.items() if p==q)==hit
    minima = [100,100]
    for assignment in product((1,2,3),repeat=4):
        s = rank([tops[t] for t in P if assignment[t]&1])
        T = [t for t in P if assignment[t]&2]
        n = rank([reflected(t,1,0,i,j)[1] for t,i,j in product(T,D,D)])
        for m in (1,2):
            cost = s+n*m*(m+1)+m*m
            assert cost>=4*m
            minima[m-1] = min(minima[m-1],cost)
    print("PASS 64 reads, projected 2/3, full 4, 120 pairs, support 3/4, 81 covers", minima)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    run()
