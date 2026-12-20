"""Two independent computations at discriminant -23.

Enumerate integer points on both forms, with multiplicity and signs. Separately
iterate the Frobenius map in F_p[T]/(T^3-T-1) by binary powering. The two
computations meet only in the assertions. Requires Python 3.10+ and NumPy.
"""
from argparse import ArgumentParser
from collections import Counter
from math import isqrt

import numpy as np

CHUNK = 32768


def check(test, msg):
    if not np.all(test):
        raise ArithmeticError(msg)


def shells(limit, a, c):
    # 4a Q = (2ax+y)^2 + 23y^2 gives the entire row, including its endpoints.
    check(4*a*c-1 == 23, "form")
    arr = np.zeros(limit+1, dtype=np.int32)
    top = isqrt(4*a*limit // 23)
    for y in range(-top, top+1):
        h = isqrt(4*a*limit-23*y*y)
        x = np.arange(-((h+y)//(2*a)), (h-y)//(2*a)+1, dtype=np.int64)
        z = a*x*x + x*y + c*y*y
        check((0 <= z) & (z <= limit), "shell bound")
        np.add.at(arr, z, 1)
    return arr


def principal_dilation(limit, q):
    """Count A(qn) directly from the principal form, retaining only multiples of q."""
    bound = q*limit
    top = isqrt(4*bound // 23)
    aq = np.zeros(limit+1, dtype=np.int32)
    residues = [[r for r in range(q) if (r*r+r*y+6*y*y) % q == 0]
                for y in range(q)]
    for y in range(-top, top+1):
        h = isqrt(4*bound-23*y*y)
        lo, hi = -((h+y)//2), (h-y)//2
        for r in residues[y % q]:
            x = np.arange(lo+(r-lo) % q, hi+1, q, dtype=np.int64)
            t = x*x+x*y+6*y*y
            check((t >= 0) & (t <= bound) & (t % q == 0), "lifted shell")
            np.add.at(aq, t//q, 1)
    return aq


def primes(limit):
    tab = np.ones(limit+1, dtype=bool)
    tab[:2] = False
    for p in range(2, isqrt(limit)+1):
        if tab[p]:
            tab[p*p::p] = False
    return np.flatnonzero(tab).astype(np.int64)


def mul(x, y, p):
    a, b, c = x
    d, e, f = y
    t = b*f+c*e
    u = c*f
    return (a*d+t) % p, (a*e+b*d+t+u) % p, (a*f+b*e+c*d+u) % p


def same(x, y):
    return (x[0] == y[0]) & (x[1] == y[1]) & (x[2] == y[2])


def frobenius(p):
    # T^3=T+1. The Frobenius of any quadratic representative is substitution.
    z = np.zeros_like(p)
    base = (z, z+1, z)
    term, val = base, (z+1, z, z)
    e = p.copy()
    while e.any():
        full = mul(val, term, p)
        val = tuple(np.where(e & 1, f, v) for v, f in zip(val, full))
        e >>= 1
        term = mul(term, term, p)
    square = mul(val, val, p)

    def step(t):
        a, b, c = t
        return tuple((d+b*j+c*k) % p for d, j, k in zip((a, z, z), val, square))

    second = step(val)
    first_ok = same(val, base)
    second_ok = same(second, base)
    third_ok = same(step(second), base)
    check((p == 23) | first_ok | second_ok | third_ok, "cycle length")
    check((first_ok == (second_ok & third_ok)) | (p == 23), "cycle intersections")
    return np.where(p == 23, 0, np.where(first_ok, 1, np.where(second_ok, 2, 3)))


def verify_shells(a, b):
    limit = len(a)-1
    d, mass = a-b, a+2*b
    pitch = principal_dilation(limit, 8)-a
    check(pitch[1:] >= 0, "nonnegative pitch")
    check((pitch[1:] == 0) == (mass[1:] == 0), "flat pitch")
    check(pitch[1::2] == mass[1::2], "pitch at odd starts")
    check(pitch[2::2] == pitch[1:limit//2+1], "pitch at even starts")
    for q in (2, 3):
        for start in range(1, limit//(q**3)+1, CHUNK):
            n = np.arange(start, min(start+CHUNK, limit//(q**3)+1))
            rise = mass[q*n]-mass[n]
            check(d[n]+d[q*n]+d[q*q*n] == 0, "phase sum")
            check(d[q**3*n] == d[n], "full turn")
            check((n % q == 0) | (rise == mass[n]), "first step")
            check(mass[q*q*n]-mass[q*n] == rise, "shear")
            check(a[q**3*n]-a[n] == rise, "principal lift")
            check(b[q**3*n]-b[n] == rise, "second lift")
    for q in (2, 3, 6):
        f = q
        k = 1
        while f <= limit:
            for start in range(1, limit//f+1, CHUNK):
                n = np.arange(start, min(start+CHUNK, limit//f+1))
                n = n[np.gcd(n, q) == 1]
                u = (1, -1, 0)[k % 3]
                axes = 2 if q == 6 else 1
                check(d[n*f] == u**axes * d[n], "signed ray")
                check(mass[n*f] == (k+1)**axes * mass[n], "unsigned ray")
            k += 1
            f *= q
    # Two independent rotations. Check the mixed coefficient on all base levels.
    for start in range(1, limit//6+1, CHUNK):
        n = np.arange(start, min(start+CHUNK, limit//6+1))
        r = mass[6*n]-mass[3*n]-mass[2*n]+mass[n]
        check((r == 0) == (mass[n] == 0), "mixed zero")
        check((np.gcd(n, 6) != 1) | (r == mass[n]), "mixed away")
        good = n <= limit//216
        x, t = n[good], r[good]
        check(a[216*x]-a[8*x]-a[27*x]+a[x] == 3*t, "two whole turns")
        for v in (a, b):
            good = n <= limit//216**2
            x, t = n[good], r[good]
            check(v[216**2*x]-2*v[216*x]+v[x] == 6*t, "second difference")
            x = n[n <= limit//216**3]
            check(v[216**3*x]-3*v[216**2*x]+3*v[216*x]-v[x] == 0, "third difference")
    for x in (1, 5, 59, 169):
        print("A at", x, "times 216^k", [int(a[x*216**k]) for k in range(4)
                                          if x*216**k <= limit])
    print("count pairs 59*2^k", [(int(a[59*2**k]), int(b[59*2**k]))
                                 for k in range(7) if 59*2**k <= limit])
    print("all shell identities checked wherever the levels fit")
    for n in (5, 13, 59, 169, 236, 2197):
        if n <= limit:
            print("level", n, "difference", d[n], "mass", mass[n], "pitch", pitch[n])
    return d, mass, pitch


def verify_powers(a, d, mass, pitch):
    limit = len(d)-1
    prime = primes(limit)
    twice = principal_dilation(limit, 2)
    thrice = principal_dilation(limit, 3)
    # 23 is the only discriminant prime. Its factorization is (T-10)^2(T-3).
    check(all(((t-10)**2*(t-3)-(t**3-t-1)) % 23 == 0 for t in range(23)), "23")
    totals = Counter()
    powers = Counter()
    read = Counter()
    classes, flat = Counter(), Counter()
    for i in range(0, len(prime), CHUNK):
        p = prime[i:i+CHUNK]
        order = frobenius(p)
        totals.update(map(int, order))
        chi = np.where(order == 0, 0, np.where(order == 2, -1, 1))
        prev = np.zeros_like(p)
        curr = np.ones_like(p)
        trace = np.choose(order, [1, 2, 0, -1])
        k = 1
        n = p.copy()
        while n.size:
            prev, curr = curr, trace*curr - chi*prev
            check(2*curr == d[n], "Euler factor")
            m = 2*np.select([order == 0, order == 2], [1, (k+1) % 2], default=k+1)
            check(mass[n] == m, "ideal count")
            hit = (order != 0) & (k % np.maximum(order, 1) == 0)
            expected = np.where(p == 23, 3, 6*hit)
            observed = np.where(p == 23, 3, 6)*(d[n] > 0)
            check(observed == expected, "positive difference")
            # The decoder sees only the two measurements at this level.
            # The comparison class comes independently from polynomial powering.
            unram = order != 0
            decoded = np.where(d[n] > 0, 1, np.where(pitch[n] == 0, 2, 3))
            actual = order//np.gcd(order, k)
            check(decoded[unram] == actual[unram], "class at prime power")
            sampled = np.where(n % 2 == 1, twice[n], thrice[n])
            check(sampled == mass[n]-a[n], "second count from first ellipse")
            one_form = np.where(2*a[n] > sampled, 1, np.where(a[n]+sampled == 0, 2, 3))
            check(one_form[unram] == actual[unram], "one form, two counts")
            classes.update(map(int, decoded[unram]))
            flat.update(map(int, decoded[unram & (d[n] == 0) & (n % 2 == 1)]))
            # The linear correction uses no class information from the cubic.
            # The sign is read once, on the original prime shell.
            shell_chi = mass[p]//2 - 1
            check(shell_chi == chi, "sign at prime")
            old_a = 0 if k == 1 else a[n//(p*p)]
            old_b = 0 if k == 1 else a[n//(p*p)]-d[n//(p*p)]
            ca = a[n]-shell_chi*old_a
            cb = a[n]-d[n]-shell_chi*old_b
            check(3*ca == 2*expected, "corrected principal count")
            check(np.where(unram, 2*(actual == 3), 0) == cb, "corrected second count")
            # Twice the number of conjugators to a fixed target in each class.
            for parity, paint, target in ((1, -2, 1), (-1, 0, 2), (1, 1, 3)):
                result = 2+(ca+2*cb-2)*parity-(ca-cb)*paint
                unramified = np.where(actual == target, (0, 12, 4, 6)[target], 0)
                inertia = (0, 6, 2, 0)[target]
                check(result == np.where(unram, unramified, inertia), "full histogram")
            sign = chi**k
            old = 0 if k == 1 else d[n // (p*p)]
            check(1+sign+d[n]-chi*old == expected, "linear trace")
            check(2*sign == mass[n]-mass[n//p], "sign channel")
            read.update(map(int, observed))
            powers[k] += len(n)
            keep = n <= limit // p
            p, order, chi, trace, prev, curr, n = (
                x[keep] for x in (p, order, chi, trace, prev, curr, n))
            n *= p
            k += 1
    print("primes by order (0 denotes ramified)", dict(sorted(totals.items())))
    print("prime powers", sum(powers.values()), "through exponent", max(powers))
    print("coefficients divided by log p", dict(sorted(read.items())))
    print("unramified powers by order", dict(sorted(classes.items())))
    print("odd unramified powers with all three waves zero", dict(sorted(flat.items())))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2**20)
    args = parser.parse_args()
    if not 59 <= args.limit <= 2**24:
        parser.error("choose an integer from 59 to 16777216")
    a = shells(args.limit, 1, 6)
    b = shells(args.limit, 2, 3)
    check(a[1] == 2 and b[1] == 0, "unit")
    d, mass, pitch = verify_shells(a, b)
    verify_powers(a, d, mass, pitch)
    print("PASS through", args.limit)


if __name__ == "__main__":
    main()
