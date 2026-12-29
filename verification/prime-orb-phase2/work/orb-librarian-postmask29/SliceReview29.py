"""Independent mod-3 certificate and cover search. Standard library only."""
from itertools import product
from math import comb


def reduce3(rows):
    # Full reduced echelon form, including back elimination.
    mat = [list(row) for row in rows]
    piv = []
    for col in range(len(mat[0])):
        p = len(piv)
        i = next((i for i in range(p,len(mat)) if mat[i][col] % 3), None)
        if i is None:
            continue
        mat[i],mat[p] = mat[p],mat[i]
        mat[p] = [(v*mat[p][col]) % 3 for v in mat[p]]
        for j,row in enumerate(mat):
            if j != p and row[col] % 3:
                mat[j] = [(v-row[col]*u) % 3 for u,v in zip(mat[p], row)]
        piv.append(col)
    return piv,mat[:len(piv)]


def rank(rows):
    return len(reduce3(rows)[0])


def bit(mask, letter):
    return (mask >> letter) & 1


def run():
    # Each channel stores the four site supports as 4-bit masks.
    D = range(4)
    corners = list(product(D,repeat=4))
    interior = [(i,j) for i,j in product(range(1,4), repeat=2)]
    tops = [(1<<i,1<<j,0,0) for i,j in interior]
    tops += [(1<<i,1,1,2) for i in D] + [(1,5,0,0),(3,1,1,8)]
    bottoms = [(15,15)] + [(1<<i,1<<j) for i,j in product(D,D) if i or j]
    terms = [((f,g,h,k),(F,G,0,0)) for f,g,F,G in tops for h,k in bottoms]
    terms += [((1,1,1<<i,1<<j),(0,0,0,0)) for i,j in interior]
    assert len(terms) == len(set(terms)) == 249
    # Recompute ordinary and reflected contractions on every input.
    table, ordinary = [], []
    for idx,t in enumerate(terms):
        assert all(0 <= f < 16 for channel in t for f in channel)
        top = [sum(bit(f,a)*bit(g,b) for f,g,_,_ in t) for a,b in product(D,D)]
        ordinary.append(top)
        row = []
        for a,b,c,d in corners:
            flip = 0
            for i,j in product(range(2),repeat=2):
                left = bit(t[i][3],d)*bit(t[j][0],a)
                right = bit(t[j][1],b)*bit(t[i][2],c)
                if idx >= 240:
                    assert (d or not left) and (c or not right)
                flip += left*right
            read = top[4*a+b]*sum(bit(h,c)*bit(k,d) for _,_,h,k in t)
            assert read == flip
            row.append(read)
        table.append(row)
    assert rank(ordinary[:240]) == 15 and rank(ordinary) == 16
    projected = [r[::4]+r[:4] for r in ordinary]
    assert rank(projected[:240]) == 6 and rank(projected) == 7
    assert (42+1+5)*7 == 42*8 and (1+2)*1 <= 4
    piv,mat = reduce3(table)
    assert len(piv) == 249
    free = sorted(set(range(256))-set(piv))
    basis = []
    for q in free:
        v = [0]*256
        v[q] = 1
        for i,p in enumerate(piv):
            v[p] = -mat[i][q] % 3
        basis.append({i for i,x in enumerate(v) if x})
    assert all(len(s)==7 for s in basis) and len(set.union(*basis))==49
    # Recover integer lifts independently by solving the equations on each support.
    hits = []
    for s in basis:
        indices = sorted(s)
        restricted = {tuple(row[i] for i in indices) for row in table}
        solutions = []
        for tail in product((-2,-1,1,2),repeat=6):
            v = (1,)+tail
            if all(sum(a*b for a,b in zip(v,row))==0 for row in restricted):
                solutions.append(v)
        assert solutions == [(1,-1,-1,-2,1,1,1)]
        hits.append(sum(value for i,value in zip(indices,solutions[0])
                        if corners[i][:2]==corners[i][2:]))
    assert sorted(hits)==[-2,-1,-1,1,1,1,1]
    for axis in D:
        slices = {}
        for i,p in enumerate(corners):
            slices.setdefault(p[:axis]+p[axis+1:],[]).append(i)
        for indices in slices.values():
            assert rank([[r[i] for i in indices] for r in table])==4
    # Group overlaps by their cardinality for each reflected subset.
    # Mod-3 span dimension lower bounds Q dimension, even after arbitrary restrictions.
    right = []
    for t in terms[:240:16]:
        assert t[0][2:] == (15,15) and t[1][2:] == (0,0)
        right.append({g for _,g,_,_ in t if g})
    cache = {frozenset():0}
    best = [100]*4
    covers = 0
    for mask in range(1<<15):
        R = frozenset().union(*(right[i] for i in range(15) if mask>>i & 1))
        if R not in cache:
            cache[R] = rank([[bit(g,b) for b in D] for g in R])
        n = cache[R]
        k = mask.bit_count()
        assert k <= 4*n
        for overlap in range(k+1):
            covers += comb(k,overlap)
            s = 15-k+overlap
            for m in range(1,5):
                cost = s+n*m*(m+1)+m*m
                best[m-1] = min(best[m-1],cost)
                assert cost>=8*m or (n+1)*m>=4
    assert covers == 3**15 and best == [9,19,24,31]
    # Delete a single independent J top, discard other bottoms, take m=3.
    assert (6+2)*3 == 4*6 and (253+6+5)*(14+9) == 253*24
    print("PASS",len(table)*256,"entries,",covers,"cover assignments,",best,
          "support sizes",list(map(len,basis)),"target pairings",hits)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    run()
