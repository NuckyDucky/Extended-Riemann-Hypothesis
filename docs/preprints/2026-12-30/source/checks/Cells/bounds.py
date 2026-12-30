"""Outward interval arithmetic and a small independent split-prime sieve."""
from dataclasses import dataclass
from functools import cache
from math import isqrt


def require(ok, message="certificate failed"):
    if not ok:
        raise ArithmeticError(message)


SCALE = 10**36


def ceildiv(a, b):
    return -(-a // b)


@dataclass(frozen=True, slots=True)
class Box:
    lo: int
    hi: int

    def __post_init__(self):
        require(self.lo <= self.hi)

    def __add__(self, b):
        return Box(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return Box(self.lo - b.hi, self.hi - b.lo)

    def __abs__(self):
        return Box(max(0, self.lo, -self.hi), max(-self.lo, self.hi))

    def __mul__(self, b):
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Box(min(p) // SCALE, ceildiv(max(p), SCALE))

    def by(self, a, b=1):
        require(a >= 0 and b > 0)
        return Box(self.lo*a // b, ceildiv(self.hi*a, b))

    def square(self):
        x = abs(self)
        return x*x

    def show(self, places=7):
        unit = 10**places
        def fmt(n):
            return ("-" if n < 0 else "") + f"{abs(n)//unit}.{abs(n)%unit:0{places}d}"
        return f"[{fmt(self.lo*unit//SCALE)}, {fmt(ceildiv(self.hi*unit,SCALE))}]"


ZERO = Box(0, 0)


def same(a, b):
    require(max(a.lo, b.lo) <= min(a.hi, b.hi), "disjoint enclosures")


def log_small(a, b):
    # 1 <= a/b <= 2. 2 atanh(z) with z=(a-b)/(a+b) in [0, 1/3].
    require(b <= a <= 2*b)
    lo = (a-b)*SCALE // (a+b)
    hi = ceildiv((a-b)*SCALE, a+b)
    l2, h2 = lo*lo//SCALE, ceildiv(hi*hi, SCALE)
    s, t = 0, 0
    for j in range(1, 81, 2):
        s += 2*lo//j
        t += ceildiv(2*hi, j)
        lo, hi = lo*l2//SCALE, ceildiv(hi*h2, SCALE)
    # The total tail is <= 2/(81*3^81*(1-1/9)), below one unit.
    require(18*SCALE < 8*81*3**81)
    return Box(s, t+1)


LOG2 = log_small(2, 1)
CENTER = log_small(16, 15).by(1, 96)


@cache
def log_int(n):
    k = n.bit_length()-1
    return LOG2.by(k) + log_small(n, 1 << k)


def split(p):
    # A separable monic cubic splits iff it divides T^p-T in F_p[T].
    # Square then optionally multiply by T, reducing by T^3=T+1.
    a, b, c = 1, 0, 0
    for bit in bin(p)[2:]:
        bc, cc = 2*b*c, c*c
        a, b, c = (a*a+bc)%p, (2*a*b+bc+cc)%p, (b*b+2*a*c+cc)%p
        if bit == "1":
            a, b, c = c, (a+c)%p, b
    return (a, b, c) == (0, 1, 0)


def primes(cap):
    sieve = bytearray([1])*(cap+1)
    for p in range(2, isqrt(cap)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((cap-p*p)//p+1)
    result = []
    for p in range(24, cap+1):
        if not sieve[p]:
            continue
        ok = split(p)
        if p < 1000:
            require(ok == (sum((x**3-x-1)%p == 0 for x in range(p)) == 3))
        if ok:
            result.append(p)
    return result


@cache
def base_log(k, head):
    return LOG2.by(k) + log_small(head,4096)


def fast_log(p):
    if p < 4096:
        a = log_int(p)
        return a.lo, a.hi
    k = p.bit_length()-1
    head = p >> (k-12)
    base = head << (k-12)
    a = base_log(k, head)
    # log(p/base) = 2 atanh(t), 0 <= t < 1/8192.
    # Floor each of the three terms once. Error < 3 scale units.
    # Remaining tail <= 2 t^7 / (7(1-t^2)) < 8192^(-7).
    x, y = p-base, p+base
    u, v = x*x, y*y
    lower = 2*x*SCALE//y + 2*x*u*SCALE//(3*y*v) + 2*x*u*u*SCALE//(5*y*v*v)
    return a.lo+lower, a.hi+lower+10+ceildiv(SCALE,8192**7)


