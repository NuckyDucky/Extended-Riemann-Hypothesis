"""Reproduce the two finite budget tests in the rectangle and loss examples.

Python 3.10+, standard library. All bounds are rational. Cubic roots are
enumerated directly in every contributing prime field. The verifier also checks the six ordered root differences.
No data files, Lean build, or network connection are needed.
"""
from fractions import Fraction as Q
from functools import cache
from math import isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("Certificate inequality failed")


# Each interval is an ordered pair of inclusive rational endpoints.
def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def scale(a, c):
    require(c >= 0)
    return a[0] * c, a[1] * c


def mul(a, b):
    require(a[0] >= 0 and b[0] >= 0)
    return a[0] * b[0], a[1] * b[1]


def sqrt_bounds(a):
    require(a[0] >= 0)
    d = 10**24
    lo, hi = (isqrt(x * d * d // 1) for x in a)
    return Q(lo, d), Q(hi + 1, d)


def verify(label, interval, lo, hi):
    require(Q(lo) < interval[0] <= interval[1] < Q(hi))
    print(f"    {lo} < {label} < {hi}")


def log_small(x):
    """Bound log(x) on [1,2] by 2 atanh(z), using 32 positive terms."""
    require(1 <= x <= 2)
    z = (x - 1) / (x + 1)
    # For k >= 32, each 1/(2k+1) is at most 1/65.
    low = sum(2 * z**(2*k+1) / (2*k+1) for k in range(32))
    high = low + 2 * z**65 / (65 * (1 - z*z))
    d = 10**27
    return Q(low*d // 1, d), Q(-(-high*d // 1), d)


log2 = log_small(Q(2))
center = scale(log_small(Q(16, 15)), Q(1, 96))


@cache
def is_split(p):
    roots = [a for a in range(p) if (a*a*a - a - 1) % p == 0]
    require(len(roots) in (0, 1, 3))
    if len(roots) != 3:
        return False
    differences = {(a-b) % p for a in roots for b in roots if a != b}
    require(len(differences) == 6)
    for t in differences:
        require(((t**3 - 3*t)**2 + 23) % p == 0)
        c = 3 * pow(1-t*t, -1, p) % p
        a = (t-c) * pow(2, -1, p) % p
        b = (-t-c) * pow(2, -1, p) % p
        require({a, b, c} == set(roots))
    return True


@cache
def tent(X):
    result = (Q(0), Q(0))
    for p in range(max(24, 15*X//16+1), (16*X-1)//15+1):
        if any(p % n == 0 for n in range(2, isqrt(p)+1)):
            continue
        if is_split(p):
            k = p.bit_length()-1
            logp = add(scale(log2, k), log_small(Q(p, 2**k)))
            factor = Q(min(16*X-15*p, 16*p-15*X), 16*p)
            result = add(result, scale(logp, factor))
    return result


def row(a, b, k):
    H = 0
    F = J = (Q(0), Q(0))
    for m in range(a, b+1):
        A = tent(m**k)
        H += m**(k-1)
        F = add(F, scale(A, Q(1, m)))
        J = add(J, scale(mul(A, A), Q(1, m**(k+1))))
    slope = scale(F, Q(1, H))
    minimum = sub(J, mul(F, slope))
    fixed = sub(add(J, scale(mul(center, center), H)), scale(mul(F, center), 2))
    return H, minimum, fixed, slope


def check_order():
    def mixed(m):
        return sub(scale(tent(m**4), Q(1,m)), scale(center,m**3))
    f6, f7 = mixed(6), mixed(7)
    verify("F6",f6,"-0.07583786","-0.07583785")
    verify("F7",f7,"0.07958679","0.07958680")
    delta = scale(mul(sqrt_bounds((Q(3),Q(3))),mul((-f6[1],-f6[0]),f7)),4)
    verify("swap magnitude",delta,"0.04181649","0.04181650")


def main():
    check_order()
    verify("c", center, "0.00067227626", "0.00067227627")
    for a, b, k, B, h, min_lo, min_hi, fix_lo, fix_hi in [
        (4, 10, 4, Q(65, 10**6), 2989, "0.000062394529513", "0.000062394529514",
         "0.000070880420641", "0.000070880420642"),
        (2, 6, 6, Q(90, 10**6), 12200, "0.000088997802628", "0.000088997802629",
         "0.000092065801254", "0.000092065801255"),
    ]:
        H, V, fixed, slope = row(a, b, k)
        print(f"m = {a}..{b}, k = {k}, H = {H}, B = {B}")
        require(H == h and 0 < V[0] <= V[1] < B < fixed[0])
        verify("V", V, min_lo, min_hi)
        verify("loss(c)", fixed, fix_lo, fix_hi)
        span = sqrt_bounds(scale(sub((B, B), V), Q(1, H)))
        if k == 4:
            verify("b+", add(slope, span), "0.00064851795", "0.00064851796")
            hs, vs, *_ = row(4, 9, 4)
            ht, vt, *_ = row(5, 10, 4)
            hi, vi, *_ = row(5, 9, 4)
            bound = add(vi, add(scale(sub(vs, vi), Q(hs, hi)),
                                scale(sub(vt, vi), Q(ht, hi))))
            require(hs + ht - hi == H and V[1] < bound[0] <= bound[1] < B)
            verify("overlap bound", bound, "0.00006277575", "0.00006277576")
        else:
            verify("b-", sub(slope, span), "0.00067907071", "0.00067907072")
    print("All interval checks passed.")


if __name__ == "__main__":
    main()
