"""Forty-two binary terms. Exact rational ranks and sparse-support certificates."""
from fractions import Fraction
from itertools import combinations, product


def rank(rows):
    basis = {}
    for row in rows:
        v = {i:Fraction(x) for i,x in enumerate(row) if x}
        while v:
            i = min(v)
            a = v[i]
            if i not in basis:
                basis[i] = {j:x/a for j,x in v.items()}
                break
            for j,x in basis[i].items():
                y = v.get(j,0)-a*x
                if y:
                    v[j] = y
                else:
                    v.pop(j,None)
    return len(basis)


def bit(x,i):
    return (x >> i) & 1


def matrix(pair):
    f,g,F,G = pair
    return [bit(f,i)*bit(g,j)+bit(F,i)*bit(G,j) for i,j in product(range(4),repeat=2)]


def raw_tables():
    """Return 42 tuples of four (slot0,slot1) masks in site order a,b,c,d.
    Table value at label x, horizontal slot i, vertical slot 0 is bit(mask[i],x).
    Indices 0..40 ordinary, 41 reflected. All have w=2,u=1,v=0,e=0.
    """
    # A pair (f,g,F,G) means fg^T + FG^T, using subsets as indicator vectors.
    D = range(4)
    J = (15,15,0,0)
    tops = [(1<<i,1<<j,0,0) for i,j in product(D,D) if i*j]
    tops += [(1<<i,1,1,2) for i in D] + [(1,5,0,0),(3,1,1,8)]
    labels = [(3,11,4,3),(3,7,4,12),(3,13,8,3),(1,10,14,5)]
    bits = [(10,15,0,0),(12,15,0,0),(15,10,0,0),(15,12,0,0)]
    quadratic = [(f&F,g&G,0,0) for (f,g,_,_),(F,G,_,_) in combinations(bits,2)]
    tests = bits+quadratic
    terms = [(p,J) for p in tops]+[(J,q) for q in tests]+list(product(labels,bits))
    terms.append(((1,1,0,0),(2,2,0,0)))
    return [((f,F),(g,G),(h,H),(k,K)) for (f,g,F,G),(h,k,H,K) in terms]


def check():
    D = range(4)
    J = (15,15,0,0)
    terms = [((f,g,F,G),(h,k,H,K)) for (f,F),(g,G),(h,H),(k,K) in raw_tables()]
    tests = [q for _,q in terms[15:25]]
    bits = tests[:4]
    labels = [p for p,_ in terms[25:41:4]]
    assert len(terms)==42 and all(0<=x<16 for t in terms for pair in t for x in pair)
    for family in (labels,bits):
        code = list(zip(*(matrix(p) for p in family)))
        assert set(code)==set(product((0,1),repeat=4))
        assert all(rank([(1,)+p for p in triple])==3 for triple in combinations(code,3))
    # Even mod 2, no <=7 positions can annihilate the 11 bottom measurements.
    code = list(zip(*(matrix(q) for q in [J]+tests)))
    words = [sum(x<<i for i,x in enumerate(p)) for p in code]
    for size in range(1,8):
        for subset in combinations(words,size):
            total = 0
            for w in subset:
                total ^= w
            assert total
    L = [1,-1,-1,-2,1,0,0,0,1,0,0,0,1,0,0,0]
    P = [matrix(p) for p,q in terms]
    assert rank(P[:15])==rank(P[:-1])==15 and rank(P)==16
    assert [sum(a*b for a,b in zip(L,p)) for p in P]==[0]*41+[1]
    proj = [p[::4]+p[:4] for p in P]
    assert rank(proj[:-1])==6 and rank(proj)==7 and 48*7==42*8
    points = list(product(D,repeat=4))
    rows = []
    for idx,((f,g,F,G),(h,k,H,K)) in enumerate(terms):
        bottom = matrix(terms[idx][1])
        row = []
        for a,b,c,d in points:
            read = P[idx][4*a+b]*bottom[4*c+d]
            flip = 0
            for i,j in product(range(2),repeat=2):
                left = bit((k,K)[i],d)*bit((f,F)[j],a)
                right = bit((g,G)[j],b)*bit((h,H)[i],c)
                if idx == 41:
                    assert (d or not left) and (c or not right)
                flip += left*right
            assert flip==read
            row.append(read)
        rows.append(row)
    assert rank(rows)==42
    for axis in D:
        for fixed in product(D,repeat=3):
            I = [i for i,p in enumerate(points) if p[:axis]+p[axis+1:]==fixed]
            assert rank([[r[i] for i in I] for r in rows])==4
    witness = [L[4*a+b]*int(c==d==0) for a,b,c,d in points]
    assert sum(bool(v) for v in witness)==7
    assert all(sum(x*y for x,y in zip(witness,r))==0 for r in rows)
    assert sum(v for v,(a,b,c,d) in zip(witness,points) if a==c and b==d)==1
    ternary = [(-1)**(c//2+d.bit_count()) if a==b==0 and c%2==0 else 0
               for a,b,c,d in points]
    assert sum(map(abs,ternary))==8 and max(map(abs,ternary))==1
    assert all(sum(x*y for x,y in zip(ternary,r))==0 for r in rows)
    assert sum(v for v,(a,b,c,d) in zip(ternary,points) if a==c and b==d)==1
    # A 16-top basis exposed at the same right letter 1.
    core = terms[:15]+terms[-1:]
    assert all(bit(q[0],1) for _,q in core)
    dims = {frozenset():0}
    best = [100]*4
    for mask in range(1<<16):
        R = frozenset(x for i,(p,q) in enumerate(core) if bit(mask,i)
                      for x in (p[1],p[3]) if x)
        if R not in dims:
            dims[R] = rank([[bit(x,b) for b in D] for x in R])
        n = dims[R]
        s = 16-mask.bit_count()
        assert mask.bit_count()<=4*n
        for m in range(1,5):
            price = s+n*m*(m+1)+m*m
            best[m-1] = min(best[m-1], price)
            assert price>=8*m
    assert best == [9,20,25,32]
    print("PASS 42 independent, ranks 6/7, 256 slices, support 7 (ternary 8), whole costs",best)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check()
