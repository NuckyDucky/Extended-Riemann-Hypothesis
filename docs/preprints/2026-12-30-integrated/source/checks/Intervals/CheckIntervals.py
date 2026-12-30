"""Check finite identities and enclose all printed examples. Python 3.10+."""
from collections import Counter
from functools import cache
from math import isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("finite verification failed")


LIMIT = 2048
SCALE = 10**40


def roots(p):
    return tuple(x for x in range(p) if (x*x*x-x-1) % p == 0)


def log_small(a, b):
    # 2*atanh((a-b)/(a+b)), retaining positive powers through 89.
    require(b <= a <= 2*b)
    u, v = a-b, a+b
    lo = sum(2*SCALE*u**n // (n*v**n) for n in range(1, 90, 2))
    # Each retained term lost less than one unit. The remaining tail is < 1 unit.
    require(18*SCALE < 8*91*3**91)
    return lo, lo+46


@cache
def logp(p):
    n = p.bit_length()-1
    a, b = log_small(p, 2**n)
    c, d = log_small(2, 1)
    return a+n*c, b+n*d


def weight(rows, kind):
    counts = Counter()
    for _,p,a in rows:
        counts[p] += {"U":a, "C":int(a!=0), "E":int(a==-2), "Z":int(a==1)}[kind]
    return counts


def linear(*terms):
    counts = Counter()
    for multiplier, vector in terms:
        for p,w in vector.items():
            counts[p] += multiplier*w
    return counts


def nn(vector):
    return all(c >= 0 for c in vector.values())


def enclose(vector, base=0, denominator=1):
    lo = hi = base*SCALE
    for p,w in vector.items():
        a,b = logp(p)
        lo += min(a*w, b*w)
        hi += max(a*w, b*w)
    unit = 10**6
    den = denominator*SCALE
    def fixed(n):
        return ("-" if n < 0 else "") + f"{abs(n)//unit}.{abs(n)%unit:06d}"
    return f"[{fixed(lo*unit//den)}, {fixed(-((-hi*unit)//den))}]"


def stations(powers=False, cutoff=0):
    for p in range(max(2,cutoff+1), LIMIT+1):
        if p == 23 or any(p%d == 0 for d in range(2,isqrt(p)+1)):
            continue
        order = {0:3, 1:2, 3:1}[len(roots(p))]
        if p > 2:
            require((order != 2) == (pow(-23,(p-1)//2,p) == 1))
        n, l = p, 1
        while n <= LIMIT:
            a = -2 if l % order == 0 else (1 if order == 3 else 0)
            regular = 6 * (l % order == 0)
            quadratic = 2 * (order != 2 or l % 2 == 0)
            require(regular == 6*(a == -2))
            require(quadratic == 2*(a != 0))
            require(regular-quadratic == -2*a)
            yield n,p,a
            if not powers:
                break
            n, l = n*p, l+1


def recover(rows, a, b, show=False):
    require(0 < a < b <= LIMIT)
    def cell(scale):
        return [row for row in rows if a < row[0]*scale <= b]
    def right(t, scale):
        return weight([row for row in rows if t < 2*scale*row[0] <= 2*t], "U")
    C0, E0, U0 = [weight(cell(1), k) for k in ("C", "E", "U")]
    observed = Counter()
    steps = 0
    for depth in range(b.bit_length()+1):
        factor = 2**depth
        c,e,u = [weight(cell(factor),k) for k in ("C", "E", "U")]
        require(linear((1,observed),(1,u)) == U0)
        lo = linear((1,C0),(-1,observed),(-1,c))
        hi = linear((1,lo),(3,c))
        require(linear((3,E0),(-1,lo)) == linear((3,e)))
        require(nn(linear((3,E0),(-1,lo))))
        require(nn(linear((1,hi),(-3,E0))))
        if show and depth <= 3:
            print(depth,enclose(observed),enclose(c),enclose(lo,denominator=3),
                  enclose(hi,denominator=3))
        observed = linear((1,observed),(1,right(b,factor)),(-1,right(a,factor)))
        steps += 1
    require(observed == U0)
    return steps


if __name__ == "__main__":
    require(roots(829) == (82,218,529))
    rows = tuple(stations())
    for t in (829,830):
        S = weight([row for row in rows if t <= 2*row[0] < 2*t], "U")
        print(f"S({t})",enclose(S))
    for a,b in ((821,848),(193,225)):
        I = [row for row in rows if a < row[0] <= b]
        c,e,z = [weight(I,k) for k in ("C", "E", "Z")]
        print(f"({a},{b}] P, A, B",enclose(linear((2,c)),base=a-b),
              enclose(linear((6,e)),base=a-b),enclose(linear((3,z)),base=a-b))
    print("Depth, observed, remaining even mass, lower end, upper end for (50,75]")
    recover(rows,50,75,True)
    intervals = [(50,75),(821,848),(193,225),(1,2),(1,23),(23,24)]
    for s in (3,4):
        intervals += [(m**s,m**s+y) for m in (2,3,4,5,6) for y in (1,7,29,64)]
    count = cases = 0
    for powers in (False,True):
        for cutoff in (0,23):
            rows = tuple(stations(powers,cutoff))
            for a,b in intervals:
                count += recover(rows,a,b)
                cases += 1
    print(cases,"cases and",count,"stopping depths verified in exact coefficient arithmetic.")
