"""Rational interval certificates for two clusters in Liu's signed test.

Run with Python 3.11 or later. Everything affecting the assertions is
rational. Printed endpoints are rounded outwards to six decimal places.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, floor, ceil


class I:
    """Closed intervals. Round out after each elementary operation."""

    scale = 10**30

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert lo <= hi
        self.lo = F(floor(lo*self.scale), self.scale)
        self.hi = F(ceil(hi*self.scale), self.scale)

    def __add__(self, other):
        other = box(other)
        return I(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) - self

    def __mul__(self, other):
        other = box(other)
        p = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        assert other.lo > 0
        return self * I(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return box(other) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0 and self.lo >= 0
        return I(self.lo**n, self.hi**n)

    def __str__(self):
        def decimal(u):
            a, b = divmod(abs(u), 10**6)
            return ("-" if u < 0 else "") + f"{a}.{b:06d}"
        return f"[{decimal(floor(self.lo*10**6))}, {decimal(ceil(self.hi*10**6))}]"


def box(a):
    assert isinstance(a, (I, int, F))
    return a if isinstance(a, I) else I(a)


def series(u):
    """Enclose 2*atanh(u) by its positive series and a geometric tail."""
    assert 0 <= u.lo <= u.hi < F(34, 100)
    n = 36
    s = sum(2*u**(2*j+1)/(2*j+1) for j in range(n))
    err = 2*u**(2*n+1)/(2*n+1)/(1-u**2)
    return I(s.lo, (s+err).hi)


LOG2 = series(I(F(1, 3)))


@lru_cache(maxsize=256)
def log_at(x):
    assert isinstance(x, F) and x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    return k*LOG2 + series(I((x-1)/(x+1)))


def log(x):
    x = box(x)
    return I(log_at(x.lo).lo, log_at(x.hi).hi)


def atan(x):
    s = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(24))
    return I(s, s+x**49/49)


def gamma():
    # Consecutive elementary bounds on H_n - log n - EulerGamma.
    n = 1024
    h = sum(F(1, k) for k in range(1, n+1)) - log(n)
    return h - I(F(1, 2*n+2), F(1, 2*n))


def exp_small(x):
    assert 0 < x < 1
    total = sum(x**k/factorial(k) for k in range(20))
    return I(total, total+x**20/factorial(20)/(1-x/21))


PI = 16*atan(F(1, 5)) - 4*atan(F(1, 239))
GAMMA = gamma()
ARCH = log(23)/2 - log(2*PI) - GAMMA


def diagonal(r, beta):
    return ARCH + beta*r/(1-r) - log(1-r)


def cross(q, r, beta, k, adjacent=False):
    """q=exp(-d/2), r=exp(-beta). The second log drops out for kd=beta."""
    t = q**k
    z = t*t
    L = beta*(1-r) + (1/z-r)*log((1-r*z)/(1-z))
    if adjacent:
        assert k == 1 and r.lo == z.lo and r.hi == z.hi
    else:
        assert z.hi < r.lo
        L -= (1-r/z)*log((1-z/r)/(1-z))
    return t*L/(1-r)


def sign():
    # beta=log(221/200), d=2 log(41/39), e^(d-beta)=1+59/336141.
    q, r = I(F(39, 41)), I(F(200, 221))
    beta = -log(r)
    assert 0 < beta.lo <= beta.hi < F(1, 10)
    assert F(200, 221)/F(39, 41)**2 == 1+F(59, 336141)
    assert (r*q**22).lo > F(1, 8)
    a = diagonal(r, beta)
    vals = [cross(q, r, beta, k) for k in range(1, 12)]
    total = 12*a - sum((12-k)*b for k, b in enumerate(vals, 1))
    margin = (1-r)*total
    assert total.hi < -F(52, 1000) and margin.hi < -F(49, 10000)
    print("12 intervals per cluster, fixed strict gap")
    print("beta", beta, "d-beta", -2*log(q)-beta)
    print("diagonal", a, "normalized form", total)
    print("upper endpoint for limsup Q on the line", margin)


def smaller():
    # Touching intervals maximize all cross terms of a given width.
    beta = I(F(1, 10))
    q = 1/exp_small(F(1, 20))
    r = q*q
    a = diagonal(r, beta)
    vals = [cross(q, r, beta, k, adjacent=(k == 1)) for k in range(1, 11)]
    left = [57013, 75281, 86663, 94190, 98561]
    v = left + [100000] + left[::-1]
    print("11 intervals per cluster, limiting touching configuration")
    for i, value in enumerate(v):
        row = sum(vals[abs(i-j)-1]*w for j, w in enumerate(v) if i != j)/(2*value)
        gap = a-row
        if i <= 5:
            print("row", i+1, "slack", gap)
        assert gap.lo > F(22, 10000) and row.hi < 3


def wide():
    # The small norm contributions vanish through norm eight (boundary zero).
    # These also certify an upper bound by dropping the nonpositive sum.
    for u, a in [(4, F(2)), (8, F(3343, 1000))]:
        r, b = I(F(1, u)), log(u)
        s = (2*b+6*diagonal(r, b))*(1-r)
        assert s.hi < {4: F(1641, 1000), 8: F(1452, 1000)}[u]
        # 8(1-1/sqrt(8))^2 = 9-4*sqrt(2) > 3.343.
        assert u == 4 or (9-a)**2 > 32
        assert ((s-a)/6).hi < {4: -F(59, 1000), 8: -F(315, 1000)}[u]
        print("width log", u, "mass", s, "prime-only limsup at most", (s-a)/6)


def finite_lists():
    """Compare the actual overlaps with the shifted tents, prime by prime."""
    from math import isqrt
    u, R = F(41, 39), F(221, 200)
    ys = [u**(2*i) for i in range(12)]
    heights = [u**i for i in range(12)]
    assert all((x*39**11).denominator == 1 for x in heights)
    assert all(x*R < y for x, y in zip(ys, ys[1:]))
    assert sum(x*x/y for x, y in zip(heights, ys)) == 12
    rows = (3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 29, 32)
    cap = ceil(ys[-1]*R*rows[-1]**2)
    powers = []
    for p in range(24, cap+1):
        if any(p % k == 0 for k in range(2, isqrt(p)+1)):
            continue
        roots = sum((x**3-x-1) % p == 0 for x in range(p))
        f = {0: 3, 1: 2, 3: 1}[roots]
        assert f == 1 or pow(-23, (p-1)//2, p) == (p-1 if f == 2 else 1)
        j, n = f, p**f
        while n <= cap:
            powers.append((p, j, n))
            j += f
            n *= p**f
    assert any(j > 1 for _, j, _ in powers)
    checked = 0
    for m in rows:
        assert ys[-1]*R < m*m
        c = (1+m)*sum(heights)*(1-1/R)*(1+F(1, m))*sum(1/x for x in heights)/6
        Q = -c*log(R)
        for p, j, n in powers:
            if not n < m*m*R*ys[-1]:
                continue
            full = F(0)
            for left, h in zip(ys, heights):
                for right, g in zip(ys, heights):
                    lo = max(n*left, m*m*right)
                    hi = R*min(n*left, m*m*right)
                    full += h*m*g*max(0, 1/lo-1/hi)
            compact = F(0)
            for k in range(-11, 12):
                center = m*m*u**(2*k)
                z = center/n
                T = max(0, min(z-1/R, 1-z/R))
                compact += (12-abs(k))*T/(m*u**k)
            assert full == compact
            if full:
                checked += 1
                Q += full*log(p)
        assert Q.hi < 0 or Q.lo > 0
        print(f"m={m:2d}  Q in {Q}")
    print("Nonzero prime-power comparisons", checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    wide()
    sign()
    smaller()
    finite_lists()
