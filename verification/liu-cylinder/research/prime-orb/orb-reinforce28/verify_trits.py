"""Exact finite checks for one signed Prime Orb coordinate after all 81 ordinary ones.

Run with Python 3.10+ and assertions enabled. No files, builds, or nonstandard packages.
The inputs are the recursive taps in OrbCyclic.lean, lines 813-816 and 876-884,
and the sign inversion in OrbCylinders.lean, line 62. This checks the finite
arithmetic, not the Lean identification with the physical counts or the price API.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions by removing -O or PYTHONOPTIMIZE.")


def column(k, n=81, twist=True):
    """One unit input at k = leaf + 27*component. Lowest ternary digit first."""
    if n == 1:
        return [1]
    q, a = divmod(k, 3)
    r = (0, 2, 1)[a] if twist else a
    x = [0] * n
    x[a::3] = column(q, n // 3, twist and a == 0)
    e, o = (4 if r == 0 else 2), (1 if r == 2 else 5)
    return [(x[i] - x[(i+e) % n] + x[(i+o) % n]) % 3 for i in range(n)]


def rank(rows):
    basis = {}
    for v in rows:
        while any(v):
            k = next(i for i, a in enumerate(v) if a)
            if k not in basis:
                basis[k] = [(a*v[k]) % 3 for a in v]
                break
            v = [(a-v[k]*b) % 3 for a,b in zip(v, basis[k])]
    return len(basis)


C = [column(k) for k in range(81)]
B = list(zip(*C[:27]))  # Z - Y acts on first signs by -2 = 1 in F_3.
assert rank(C) == 54 and rank(B) == 27
for i in range(27):
    cols = C[i::27]
    assert rank(cols) == 2  # All 27 two-dimensional spans form a direct sum.
    labels = {}
    for a,b,c in product((-1,1), repeat=3):
        key = tuple((a*x+b*y+c*z) % 3 for x,y,z in zip(*cols))
        labels.setdefault(key, []).append(a)
    assert Counter(map(len,labels.values())) == ({1:4,2:2} if i == 0 else {1:6,2:1})
    assert all(len(v) == len(set(v)) for v in labels.values())

zeros = [sum(1 << i for i,a in enumerate(row) if not a) for row in B]


def minimal(menu):
    return sorted({z for z in menu if not any(y != z and y & z == y for y in menu)})


core = minimal(zeros)
dense = [i for i in range(27) if all(row[i] for row in B)]
assert dense == [0,1,3,7,9,19,21,25]
assert zeros[50] == 1 << 12 and all(z.bit_count() > 1 for r,z in enumerate(zeros) if r != 50)
assert len(core) == 21 and len(set(zeros)) == 73
print("Minimal menu for maximal visible count:", sorted(zeros.index(z) for z in core))

# Inclusion-exclusion on the 19 non-dense columns. Merge equal forbidden unions.
def unions(masks):
    d = {0:1}
    for z in masks:
        nxt = Counter(d)
        for m,v in d.items():
            nxt[m | z] -= v
        d = {m:v for m,v in nxt.items() if v}
    return d


D = unions(core)
assert len(D) == 548
T = [sum(v*comb(19-m.bit_count(),i) for m,v in D.items()) for i in range(20)]
assert T == [0,0,0,0,7,297,2354,8947,21120,34927,43152,41230,30972,18365,8539,3058,816,153,18,1]
assert all(z & sum(1 << i for i in (4,12,14,15)) for z in zeros)


def P(r, j):
    """Coefficient of z^j in (4+2z)(6+z)^r."""
    return sum(a*comb(r,k)*6**(r-k) for a,k in ((4,j),(2,j-1)) if 0 <= k <= r)


N = 2**81
A = [P(26,j) for j in range(28)]
U = [sum(P(7,j-i)*v*6**(19-i) for i,v in enumerate(T)) for j in range(28)]
assert sum(A) == 6*7**26 and sum(j*2**j*v for j,v in enumerate(A)) == 7*N
assert Q(sum(2**j*v for j,v in enumerate(U)), N) == Q(1064744563,17179869184)

# Each histogram counts nonempty final report fibers of each size.
splits = [(1,0,0)]
for _ in range(27):
    a,b,c = splits[-1]
    splits.append((b+c,a+c,a+b))
for j,(a,b,c) in enumerate(splits):
    assert a+b+c == 2**j and b == c and a-b == (-1)**j


def refined(misses):
    hist = Counter()
    for j,(all_reports,m) in enumerate(zip(A,misses,strict=True)):
        assert 0 <= m <= all_reports and (j or m == 0)
        for invisible,count in ((0,all_reports-m),(1,m)):
            if count:
                for size in splits[j-invisible]:
                    if size:
                        hist[size << invisible] += count
    assert sum(s*n for s,n in hist.items()) == N
    return hist


fixed = refined([P(25,j-1) for j in range(28)])
adaptive = refined(U)
balanced = refined([0]*28)
assert sum(fixed.values()) == 163667658978739366578162
assert sum(adaptive.values()) == sum(balanced.values()) == 164312078840751106476018
assert [max(h) for h in (fixed,adaptive,balanced)] == [44739244,44739244,44739243]


# Bound log by the positive odd series through z^39 and a geometric tail.
def ln(u):
    assert 1 <= u <= 2
    z = Q(u-1,u+1)
    low = 2*sum(z**k/k for k in range(1,40,2))
    return low, low + 2*z**41/(41*(1-z*z))


lo2,hi2 = ln(Q(2))
scale = 10**20


def log2_bounds(n):
    k = n.bit_length()-1
    lo,hi = ln(Q(n,2**k))
    return k*scale + lo*scale//hi2, k*scale - (-hi*scale//lo2)


def entropy(hist):
    lo = hi = 81*N*scale
    for n,count in hist.items():
        a,b = log2_bounds(n)
        lo -= b*n*count
        hi -= a*n*count
    return Q(lo,N*scale), Q(hi,N*scale)


for name,h,expected in (("fixed",fixed,1579140550879), ("adaptive",adaptive,1580255201940),
                        ("balanced",balanced,1580262228548)):
    lower,upper = entropy(h)
    assert (lower-74)*10**12//1 == (upper-74)*10**12//1 == expected
    print(name, "floor(10^12 H1) =", lower*10**12//1)
assert entropy(fixed)[0] > Q("75.57914")
assert entropy(adaptive)[0] > Q("75.5802552")

# A row menu is fixed in advance, then its single query is a function of Y.
# Optimistically allow at most one missed sign even if a restricted menu misses more.
def misses(menu):
    counts = Counter()
    for mask,v in unions(minimal(menu)).items():
        counts[mask.bit_count()] += v
    return [sum(v*P(26-r,j)*6**r for r,v in counts.items()) for j in range(28)]


assert misses(zeros) == U
small = refined(misses([zeros[i] for i in (9,11,50)]))
assert sum(small.values()) == sum(adaptive.values())
assert all(x*10**12//1 == 75580163769437 for x in entropy(small))
print("Best of rows 9,11,50: floor(10^12 H1) = 75580163769437")

upper = {}
for omit in core:
    # Keep every other row, including those dominated by the omitted mask.
    loss = misses([z for z in zeros if z != omit])
    assert all(x <= y for x,y in zip(U,loss))
    upper[zeros.index(omit)] = entropy(refined(loss))[1]
assert max(upper.values()) == upper[36] < Q("75.580255183")
assert upper[36]*10**12//1 == 75580255182875
print("Any menu under 21 rows: H1 < 75.580255183")

# Check the one- and two-trit dictionary counts and the 75 through 81 bit thresholds.
def image(m):
    return sum(a*min(2**j,m) for j,a in enumerate(A))


for k,m in enumerate((1,2,3,6,15,50,2**27),75):
    assert image(m-1) < 2**k <= image(m)
pairs = [(11,9),(13,9),(14,5),(14,6),(15,5),(18,11),(20,14),(20,18),(22,9),
         (23,2),(23,4),(23,5),(23,6),(23,11),(29,23),(31,23),(32,14)]
lines = [[(y*x % 3 if x else 3 if y else -1) for x,y in zip(B[r],B[s])] for r,s in pairs]
for I in combinations(range(27),4):
    assert any(-1 not in d and 2 in d.values() for d in
               (Counter(row[i] for i in I) for row in lines))
for I in combinations(range(27),3):
    patterns = {tuple(row[i] for i in I) for row in B}
    can_split = any(len({a*b % 3 for a,b in zip(p,q)}) == 3
                    for p in patterns if 0 not in p for q in patterns)
    assert can_split == (not set(I).issubset(dense))
bad = 4*comb(7,3)*6**23 + 2*comb(7,2)*6**24
assert image(9)-2*bad == 428276284779516535265238
assert image(9)-A[3]-bad == 417292716837287027300310
print("Two-trit witness and threshold checks passed.")

# Numerical inequalities used for the angular bound and the uniform price gaps.
# The real-variable and frame arguments remain written hypotheses for this check.
def root_low(x):
    return Q(isqrt(x*scale**2//1),scale)
def lower(t):
    return root_low(t*t/(4*(1+t*t)))
A0,B0,C0=Q("1.9"),Q("3.1"),Q("2.05")
assert lower(B0)-lower(A0)+Q(1,scale) < Q(".0334")
assert lower(B0)-lower(A0)-lower(Q(3))+lower(Q(2))+Q(2,scale) < Q(".00627")
assert lower(C0)-lower(A0)-Q(1,scale) > Q(".00627")
for t,d in ((C0,Q(".042")),(B0,Q(".0144"))):
    assert 4*d*d*(1+t*t)**3 < 1
assert Q(".74")*(root_low(Q(".042")*(12*A0+5))+
                 root_low(Q(".0144")*(12*B0+5)))**2 > 31*13*Q(".00627")
eps=Q(".000334")/31
assert 74+eps*Q(41,16)*hi2 < Q("74.00002")
low=(1-eps)*(1-27*hi2*eps)
high=1/(1-27*hi2*eps)
assert low > Q(".999787") and high < Q("1.000202")
# For a physical single row, every nonempty split has mass at least 1/4.
# This keeps the variance bound of section 7 valid for the three-row menu.
assert all(4*x >= 2**j for j,s in enumerate(splits) for x in s if x)
assert (Q("2.27")**2 > Q(41,8)) and Q("3.27")**2 < 11
assert entropy(small)[1] + eps*hi2*high*11/2 < Q("75.580205")
for h,k,l,u in ((fixed,adaptive,".0011144",".0011149"),
                (adaptive,balanced,".000007025",".000007029")):
    a,b=entropy(h)
    c,d=entropy(k)
    assert Q(l)<low*(c-b)<high*(d-a)<Q(u)
print("Conditional width and price-gap numerical checks passed.")
