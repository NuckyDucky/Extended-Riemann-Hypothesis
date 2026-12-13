"""Enclose J(1/2) from the Dottie root and conjugate pairs, using only Python 3.

The Lean tail estimate is SuperZeta.RelativeSeries.half_bracket.
The fixed-point interval calculation below is a separate numerical check.
Floating point proposes bracket centers and prints diagnostics. Integer and
Fraction arithmetic verify the brackets and round the bounds outward.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import acos, cosh, factorial, fsum, isqrt, log, log1p, pi, sinh, sqrt

Q = 1 << 96


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def up(a, b):
    """Ceiling of a/b for positive b."""
    return -(-a // b)


def atan_inverse(q, n):
    # Alternating series. Use both endpoints, irrespective of parity.
    a = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))
    b = a + F((-1)**n, (2*n+1)*q**(2*n+1))
    return min(a, b), max(a, b)


def circle():
    # Machin's identity.
    a, b = atan_inverse(5, 25)
    c, d = atan_inverse(239, 8)
    lo, hi = 16*a - 4*d, 16*b - 4*c
    return int(lo*Q), up(hi.numerator*Q, hi.denominator)


PL, PH = circle()


def dottie():
    # cos(d)-d is strictly decreasing on (0, 1). Alternate through degree 28/30.
    a = F("0.7390851332151606416553120876")
    b = a + F(1, 10**28)
    def partial(x, m):
        return sum((-1)**j * x**(2*j) / factorial(2*j) for j in range(m+1))
    require(partial(a, 15) > a and partial(b, 14) < b, "Dottie bracket")
    return int(a*Q), up(b.numerator*Q, b.denominator)


def exp_point(t):
    """Enclose Q*exp(t/Q) by Taylor expansion at t/(32Q) and five squarings."""
    require(0 < t <= 32*Q, "exp range")
    l = h = a = b = Q
    for k in range(1, 36):
        l = (l*t)//(32*k*Q)
        h = up(h*t, 32*k*Q)
        a += l
        b += h
    # Tail <= 2/36! < 1/Q.
    b += 1
    for _ in range(5):
        a, b = a*a//Q, up(b*b, Q)
    return a, b


def asin_positive(lo, hi):
    """Enclose Q*asin(x) for Q*x in [lo, hi] and x^2 <= 1/2."""
    require(0 < lo <= hi and 2*hi*hi <= Q*Q, "arcsine range")
    a, b = lo, hi
    l, h = lo, hi
    for k in range(95):
        r, s = (2*k+1)**2, 2*(k+1)*(2*k+3)
        l = (l*lo*lo*r)//(Q*Q*s)
        h = up(h*hi*hi*r, Q*Q*s)
        a += l
        b += h
        if h <= 2:
            break
    # Each subsequent term is at most half its predecessor.
    return a, b+h


def coordinates(tl, th):
    """Enclose x(t) and asin(t/sinh t) throughout [tl,th]/Q."""
    el, eh = exp_point(tl)[0], exp_point(th)[1]
    il, ih = Q*Q//eh, up(Q*Q, el)
    sl, sh = (el-ih)//2, up(eh-il, 2)
    cl, ch = (el+il)//2, up(eh+ih, 2)
    require(sl > 0, "positive sinh")
    al, ah = tl*Q//sh, up(th*Q, sl)
    rl = isqrt(Q*Q-ah*ah)
    rh = isqrt(Q*Q-al*al)+1
    return cl*rl//Q, up(ch*rh, Q), *asin_positive(al, ah)


def root_box(k):
    """Enclose x and t of positive level k as (xl, xh, tl, th) in units of 1/Q."""
    # Solve x(t)+asin(t/sinh(t)) = k*pi, k starts at one.
    a, b = 1., log(8*k)+1
    for _ in range(54):
        t = (a+b)/2
        ratio = t/sinh(t)
        if cosh(t)*sqrt(1-ratio*ratio) + acos(-ratio) < (k+0.5)*pi:
            a = t
        else:
            b = t
    center = int(t*Q)
    for bits in (40, 35, 30, 25):
        tl, th = center-(Q >> bits), center+(Q >> bits)
        _, xl, _, sl = coordinates(tl, tl)
        xh, _, sh, _ = coordinates(th, th)
        if xl+sl < k*PL and xh+sh > k*PH:
            # Continuity and the uniqueness theorem pin down the actual level.
            x, y, _, _ = coordinates(tl, th)
            require(0 < x <= y and 0 < tl < th, "positive level")
            return x, y, tl, th
    raise ArithmeticError(f"level {k} sign check failed")


def level(k):
    x, y, tl, th = root_box(k)
    low = 2*x*Q*Q//(y*y+th*th)
    high = up(2*y*Q*Q, x*x+tl*tl)
    return low, high


def integral_check(steps=32768):
    # Independent floating-point Simpson check of the original Mellin integral.
    def f(x):
        return log1p((x/cosh(x))**2)/x**2 if x else 1.
    h = 20/steps
    return (h/(3*pi)) * fsum((1 if i in (0, steps) else (2 if i%2 == 0 else 4))
                              * f(i*h) for i in range(steps+1))


def fixed(x, upper=False, places=12):
    d = 10**places
    v = up(x*d, Q) if upper else x*d//Q
    return f"{'-' if v < 0 else ''}{abs(v)//d}.{abs(v)%d:0{places}d}"


def enclose(n):
    require(n >= 1, "positive number of levels")
    dl, dh = dottie()
    lo, hi = Q*Q//dh, up(Q*Q, dl)
    band = 0
    for k in range(1, n+1):
        l, h = level(k)
        # 2 / position(k-1) = 4 / ((2k-1)*pi).
        lo += l - up(4*Q*Q, (2*k-1)*PL)
        hi += h - (4*Q*Q)//((2*k-1)*PH)
        if k > n//2:
            band += l+h
    tail = up((PH+4*Q)*Q*Q, PL*PL*n)
    require(lo <= hi, "nonempty enclosure")
    return lo-tail, hi, tail, band/(4*Q*log(2)) if n%2 == 0 else None


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("levels", nargs="?", type=int, default=4096)
    args = p.parse_args()
    if not 1 <= args.levels <= 1_000_000:
        p.error("choose 1 to 1000000 levels")
    lo, hi, tail, band = enclose(args.levels)
    print(f"N = {args.levels}    J(1/2) in [{fixed(lo)}, {fixed(hi, True)}]")
    print(f"Upper bound on the omitted deficit = {fixed(tail, True)}")
    val = integral_check()
    print(f"Mellin integral (numerical check) = {val:.12f}")
    require(lo/Q <= val <= hi/Q, "independent integral disagrees")
    if band is not None:
        print(f"Last half of the levels, divided by 2 log(2) = {band:.12f}")
        print(f"Limit 1/pi = {1/pi:.12f}")


if __name__ == "__main__":
    main()
