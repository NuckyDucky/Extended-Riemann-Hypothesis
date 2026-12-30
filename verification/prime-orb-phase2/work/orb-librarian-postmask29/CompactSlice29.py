"""Exact 16-term fixed-frame test. Python standard library. Run with -I -B."""
from fractions import Fraction
from itertools import product


def rank(rows):
    base = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in base:
                base[i] = [x/v[i] for x in v]
                break
            v = [x-v[i]*y for x,y in zip(v,base[i])]
    return len(base)


D = range(4)
I = (1,2,3)
J = (1,)*4
Z = (0,)*4
def e(*indices):
    return tuple(int(i in indices) for i in D)


def facepair(x,y,X=Z,Y=Z):
    return ((x,X),(y,Y))


def matrix(pair):
    f,g = pair
    return tuple(sum(f[i][a]*g[i][b] for i in range(2)) for a,b in product(D,D))


def run():
    flat = facepair(J,J)
    base = [facepair(e(i),e(0),e(0),e(1)) for i in D]
    base += [facepair(e(0),e(0,2)),facepair(e(0,1),e(0),e(0),e(3))]
    for i,j,k in ((1,2,3),(2,3,1),(3,1,2)):
        base += [facepair(e(i),e(i,j),e(i),e(i)),facepair(e(i),e(k))]
    terms = [top+flat for top in base]
    for i in I:
        miss = tuple(int(a!=i) for a in D)
        terms.append(facepair(J,J,e(i),e(i))+facepair(miss,J,J,miss))
    terms.append(facepair(e(0),e(0))+facepair(e(1),e(1)))
    assert len(terms)==16 and all(v in (0,1) for t in terms for f in t for r in f for v in r)
    tops = [matrix(t[:2]) for t in terms]
    bottoms = [matrix(t[2:]) for t in terms]
    assert rank(tops[:15])==15 and rank(tops)==16
    proj = [u[::4]+u[:4] for u in tops]
    assert rank(proj[:15])==6 and rank(proj)==7
    L = (1,-1,-1,-2,1,0,0,0,1,0,0,0,1,0,0,0)
    assert [sum(x*y for x,y in zip(L,u)) for u in tops]==[0]*15+[1]
    points = list(product(D,repeat=4))
    rows = []
    for p,(f,g,h,k) in enumerate(terms):
        row = []
        for a,b,c,d in points:
            read = tops[p][4*a+b]*bottoms[p][4*c+d]
            flipped = 0
            for i,j in product(range(2),repeat=2):
                left = k[i][d]*f[j][a]
                right = g[j][b]*h[i][c]
                if p==15:
                    assert (d or not left) and (c or not right)
                flipped += left*right
            assert read==flipped
            row.append(read)
        rows.append(row)
    assert rank(rows)==16 and (42+1+5)*7==42*8
    for axis in D:
        for fixed in product(D,repeat=3):
            cols = [i for i,p in enumerate(points) if p[:axis]+p[axis+1:]==fixed]
            assert rank([[row[i] for i in cols] for row in rows])==4
    x,y = points.index((0,1,0,1)),points.index((0,1,1,0))
    assert all(row[x]==row[y] for row in rows)
    assert all(any(col) for col in zip(*rows))
    # All three dense terms have an all-ones third-site slot, so the
    # selected right letter zero also exposes every g across the first 15.
    # The last term is exposed at one. Fibres.by_rank permits checking all.
    assert all(any(r[0] for r in t[2]) for t in terms[:15])
    assert all(any(r[1] for r in t[2]) for t in terms)
    cache = {frozenset():0}
    minima = [100]*4
    for mask in range(1<<16):
        right = frozenset(g for i,t in enumerate(terms) if mask>>i & 1
                          for g in t[1] if any(g))
        if right not in cache:
            cache[right] = rank(right)
        n = cache[right]
        s = 16-mask.bit_count()
        assert 16-s <= 4*n
        for m in range(1,5):
            cost = s+n*m*(m+1)+m*m
            assert cost >= 8*m
            minima[m-1] = min(minima[m-1],cost)
    assert minima == [9,20,25,32]
    print("PASS 16 independent reads, projections 6/7, 256 full slices, support 2, costs", minima)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    run()
