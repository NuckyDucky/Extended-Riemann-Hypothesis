"""Width-one unsigned table and fixed-frame certificate. Python 3, standard library."""
from fractions import Fraction
from itertools import product, combinations

D = range(2)
pairs = tuple(product(D, repeat=2))
cells = tuple(product(D, repeat=4))

# Each site has two bit masks indexed by the internal index.
# The bits of a mask correspond to the two physical letters.
ones = ((3,0), (3,0))
u = ((1,3), (3,2))
v = ((2,3), (2,3))
e0 = ((1,0), (1,0))
e1 = ((2,0), (2,0))
terms = (ones+ones, u+v, v+u, e0+e1)


def raw_tables():
    return terms


def bit(site, i, a):
    return (site[i] >> a) & 1


def face(t, side, x, y):
    return sum(bit(t[side], i, x)*bit(t[side+1], i, y) for i in D)


def top(t):
    return tuple(face(t, 0, a, b) for a, b in pairs)


def bottom(t):
    return tuple(face(t, 2, c, d) for c, d in pairs)


def read(t, a, b, c, d):
    return sum(bit(t[0], j, a)*bit(t[1], j, b)*bit(t[2], i, c)*bit(t[3], i, d)
               for i, j in pairs)


def left(t, d):
    return tuple(tuple(bit(t[0], j, a)*bit(t[3], i, d) for a in D) for i, j in pairs)


def right(t, c):
    return tuple(tuple(bit(t[1], j, b)*bit(t[2], i, c) for b in D) for i, j in pairs)


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [x/v[i] for x in v]
                break
            v = [x-v[i]*y for x, y in zip(v, basis[i])]
    return len(basis)


def project(t, d, x):
    return tuple(face(t,0,a,d) for a in D) + tuple(
        sum(x[a]*face(t,0,a,b) for a in D) for b in D)


def check():
    A = tuple(map(top,terms))
    B = tuple(map(bottom,terms))
    assert A == ((1,1,1,1),(1,2,0,1),(1,1,1,2),(1,0,0,0))
    assert B == (A[0],A[2],A[1],(0,0,0,1))
    assert rank(A) == 4
    assert len({Fraction(j,k) for j,k in zip(A[1],A[2])}) == 4
    values = tuple(tuple(read(t,*p) for t in terms) for p in cells)
    target = tuple(int(a==c and b==d) for a,b,c,d in cells)
    assert rank(values) == 4 and rank([v+(z,) for v,z in zip(values,target)]) == 5
    for v,z,(a,b,c,d) in zip(values,target,cells):
        assert v[0] == 1 and (v[1]==v[2]) == bool(z)
        for t,s in zip(terms,v):
            assert s == face(t,0,a,b)*face(t,2,c,d)
            assert s == sum(g[a]*h[b] for g,h in zip(left(t,d),right(t,c)))
    collisions = 0
    for i,j in combinations(range(16),2):
        if (i^j).bit_count()==1:
            assert rank([values[i],values[j]]) == 2
        if values[i] == values[j]:
            assert target[i] == target[j]
            collisions += 1
    for mark in ({0:-2,4:1,8:1}, {0:1,1:-1,4:-1,5:1}):
        assert all(sum(w*values[i][j] for i,w in mark.items())==0 for j in range(4))
        assert sum(w*target[i] for i,w in mark.items()) in (-2,2)
    assert collisions > 0
    # 1 = ordinary, 2 = reflected, 3 = both
    whole = [100,100]
    candidates = []
    for choice in product((1,2,3),repeat=4):
        S = [t for t,z in zip(terms,choice) if z&1]
        T = [t for t,z in zip(terms,choice) if z&2]
        s = rank(map(top,S))
        r = [rank(g for t in T for g in right(t,c)) for c in D]
        l = [rank(g for t in T for g in left(t,d)) for d in D]
        for m in (1,2):
            n = max(max(r),min(l) if m==1 else max(l))
            whole[m-1] = min(whole[m-1],s+n*m*(m+1)+m*m)
        # Necessary m=1 cost using just the selected column, valid for any x.
        for c,d in pairs:
            col = rank(tuple(face(t,0,a,d) for a in D) for t in S)
            n = max(r[c],l[d])
            if col+2*n+1 < 4:
                candidates.append((choice,c,d))
    assert whole == [5,8]
    assert all(rank(g for g in left(t,0)+left(t,1)) > 0 for t in terms)
    assert rank(project(t,0,(1,0)) for t in terms[:3]) == 2
    for d in D:
        for pivot in ((1,0),(0,1),(1,1)):
            assert rank(project(t,d,pivot) for t in terms) == 3
    for choice,c,d in candidates:
        if choice[3] & 1:
            assert all(z&1 for z in choice)
        else:
            assert (choice,c,d)==((1,1,1,2),0,0)
    assert ((1,1,1,2),0,0) in candidates
    assert (2+2)*1 == 2*2 and (21+2+5)*3 == 21*4
    print("PASS 4 independent unsigned terms, 64 flips, 32 slices, 120 pairs,",
          collisions, "nonseparating collisions, costs", whole, "81 covers,",
          len(candidates), "survived column alone, exact support 3/4")


if __name__ == "__main__":
    check()
