"""Independent finite check of the cubic test for three adjacent Riesz increments.
Uses rational arithmetic throughout, without assuming the all-field bound.
"""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache


def check(test):
    if not test:
        raise RuntimeError("Finite certificate failed")


def series(t, terms=25):
    # 2 atanh(t) with its remaining positive terms bounded by a geometric series.
    check(0 <= t <= Q(1, 3))
    s = sum((2*t**(2*j+1)/(2*j+1) for j in range(terms)), Q(0))
    return s, s + 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


@lru_cache(None)
def ln(p):
    e = p.bit_length()-1
    a, b = series(Q(1, 3))
    c, d = series(Q(p-2**e, p+2**e))
    return e*a+c, e*b+d


def signed_bounds(coeffs):
    lo = hi = Q(0)
    for p, c in coeffs.items():
        a, b = ln(p)
        lo += min(c*a, c*b)
        hi += max(c*a, c*b)
    return lo, hi


def dec(q):
    sign = "-" if q < 0 else ""
    a, b = divmod(abs(q), 10**10)
    return f"{sign}{a}.{b:010}"


def show(name, lo, hi):
    print(name, "[" + dec(int(lo*10**10//1)) + ", " + dec(int(-((-hi)*10**10//1))) + "]")


def cubic_coefficients():
    ans = {}
    for p in range(401, 1058):
        if p % 12 != 1 or any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        roots = sum((x**3-x-1) % p == 0 for x in range(p))
        if roots != 1:
            ans[p] = 8*(1-roots)
    return ans


def main():
    marks = cubic_coefficients()
    check(marks == {409:8, 541:8, 577:8, 601:8, 673:8, 829:-16, 853:-16, 877:-16, 997:-16, 1021:8})
    print("Cubic test for 800 through 1057. Nonzero marks", marks)
    raw_lo = raw_hi = net_lo = net_hi = up_lo = up_hi = Q(0)
    for k in [21, 22, 23]:
        start, end = 2*(k-1)**2, 2*k*k
        coeffs = {}
        for p, c in marks.items():
            direct = sum((Q(c, m*(m+1)) for m in range(start, end) if p <= m < 2*p), Q(0))
            compressed = c*max(Q(0), Q(1, max(start, p)) - Q(1, min(end, 2*p)))
            check(direct == compressed)
            coeffs[p] = direct
        lo, hi = signed_bounds(coeffs)
        check((lo > 0 if k == 21 else hi < 0))
        show(f"Increment {k}",lo,hi)
        raw_lo += lo
        raw_hi += hi
        lo, hi = 12*k*lo, 12*k*hi
        net_lo += lo
        net_hi += hi
        up_lo += max(0,lo)
        up_hi += max(0,hi)
    check(raw_hi < 0 and net_hi < 0 and up_lo > 3 and up_hi < Q(32,10))
    show("Endpoint change", raw_lo, raw_hi)
    show("Weighted signed sum", net_lo, net_hi)
    show("Weighted positive variation", up_lo, up_hi)
    print("FINITE_CUBIC_CANCELLATION_PASS")


if __name__ == "__main__":
    main()
