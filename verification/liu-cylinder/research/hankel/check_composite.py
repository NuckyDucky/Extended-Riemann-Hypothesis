"""Two ellipse counts, a composite input and an independent prime check.

Run beside check_slice.py and check_moment_rows.py with Python 3.10+.
Exact integer equalities check the log coefficients before any evaluation.
The numerical comparison uses rational bounds, including for the logarithms.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from check_slice import R, ROOTS, coefficients, plus, response, three_roots, times

J = coefficients(R, ROOTS + (0, 0))
Z = (Q(0), Q(0))


def shells(bound):
    """Full pairs of signed coordinates, including both conjugates."""
    a, b = [0]*(bound+1), [0]*(bound+1)
    for f, count in ((1, a), (2, b)):
        # 4f n = (2fx+y)^2 + 23y^2
        h = isqrt(4*f*bound//23)
        for y in range(-h, h+1):
            w = isqrt(4*f*bound-23*y*y)
            for t in range(-w+(y+w) % (2*f), w+1, 2*f):
                n, r = divmod(t*t+23*y*y, 4*f)
                assert r == 0
                if n:
                    count[n] += 1
    assert all(v % 2 == 0 for counts in (a, b) for v in counts)
    return [v//2 for v in a], [v//2 for v in b]


def first_divisors(n):
    """Mark composite integers by a small factor. Leave primes unmarked."""
    least = [0]*(n+1)
    for p in range(2, isqrt(n)+1):
        if not least[p]:
            for j in range(p*p, n+1, p):
                if not least[j]:
                    least[j] = p
    return least


def factor(n, least):
    while n > 1:
        p, e = least[n] or n, 0
        while n % p == 0:
            n, e = n//p, e+1
        yield p, e


def dot(v, w):
    return v[0]*w[0]+2*v[1]*w[1]


def driver(m):
    """Construct the two tails before testing any prime from the target band.

    Integer vectors store coefficients in the basis log p. 'five' has
    denominator 6. 'plain' is the log k comparison with no denominator.
    """
    x, limit = m**6, m**5
    top = (x*R**8).__ceil__()-1
    assert 23 < x and top < 2*x
    least = first_divisors(top)
    bound = top//2
    a, b = shells(bound)

    def couple(d, k):
        # Compute the outer pair using only the prime divisors of d.
        u, v, sign = 1, 1, 1
        for p, j in factor(d, least):
            assert p <= bound < x
            if j > 2:
                return 0
            height, trace = a[p]+2*b[p], a[p]-b[p]
            if j == 2:
                sign *= height-1
            else:
                sign *= -1
                u, v = u*height, v*trace
        # u = r0/2 + 2*r1/2, v = r0/2 - r1/2 on the squarefree part.
        r, s = divmod(u+2*v, 3), divmod(u-v, 3)
        assert r[1] == s[1] == 0 and k <= bound
        return 3*sign*(r[0]*a[k]+2*s[0]*b[k])

    data = {}
    for n in range(x+1, top+1):
        if not least[n]:
            continue
        fac = dict(factor(n, least))
        if len(fac) == 1:
            continue
        assert all(p < x for p in fac)
        five = dict.fromkeys(fac, 0)
        plain = dict.fromkeys(fac, 0)
        for k in range(1, (n-1)//limit+1):
            d, rem = divmod(n, k)
            if rem:
                continue
            assert d > limit and k**6 < R**48*x
            q = couple(d, k)
            ex = dict(factor(k, least))
            for p, e in fac.items():
                five[p] += q*(6*ex.get(p, 0)-e)
                plain[p] += q*ex.get(p, 0)
        if max(fac) > limit:
            p = max(fac)
            # The remaining factor must be a prime power to contribute.
            assert five[p] == plain[p] == 0
            if len(fac) > 2:
                assert not any(five.values()) and not any(plain.values())
        data[n] = five, plain
    return data

# A fixed-point enclosure of 2*atanh(a/b), 0 <= a/b <= 1/3.
# Forty-eight terms leave at most 2*(1/3)^97/(97*(1-1/9)) < 10^-45.
SCALE = 10**45


def log_part(a, b):
    assert 0 <= 3*a <= b
    u = v = 0
    for j in range(47, -1, -1):
        den = (2*j+1)*b*b
        u = (u*(2*j+1)*a*a + SCALE*b*b)//den
        v = (v*(2*j+1)*a*a + SCALE*b*b + den-1)//den
    return Q((2*a*u)//b, SCALE), Q((2*a*v+b-1)//b+1, SCALE)


LOG2 = log_part(1, 3)
BETA = log_part(1, 31)


@lru_cache(None)
def log_int(n):
    k = n.bit_length()-1
    return plus(times(LOG2, k), log_part(n-2**k, n+2**k))


def reading(x, n):
    """Bound J(log(n/x)) by the nine rational branches."""
    lo = Q(0)
    scale = Q(0)
    for j, c in enumerate(J):
        y = x*R**j/n
        if y <= 1:
            v = ((y/4-Q(4, 3))*y+3)*y
            lo += c*v
        else:
            lo += c*(4-Q(25, 12)/y)
            scale += c/y
    base = (lo, lo)
    for j, c in enumerate(J):
        y = x*R**j/n
        if y > 1:
            base = plus(base, times(BETA, -j*c/y))
    return plus(base, times(plus(log_int(n), times(log_int(x), -1)), scale))


def enclose_product(a, b):
    v = [x*y for x in a for y in b]
    return min(v), max(v)


def number(a):
    assert a[1]-a[0] < Q(1, 10**32)
    return f'{float(a[0]):+.10e}'


def reference(m, data):
    """Compute independently from all shells and test the band primes here."""
    x = m**6
    top = (x*R**8).__ceil__()-1
    a, b = shells(top)
    least = first_divisors(top)
    # Recover U by the convolution identity itself, not by local rules.
    def inverse(f):
        u = [0]*(top+1)
        u[1] = 1
        for d in range(1, top+1):
            if u[d]:
                for k in range(2, top//d+1):
                    u[d*k] -= u[d]*f[k]
        return u

    h = [u+2*v for u, v in zip(a, b)]
    t = [u-v for u, v in zip(a, b)]
    ih, it = inverse(h), inverse(t)
    target, head, tail, powers = Z, [Z, Z], [Z, Z], [Z, Z]
    splits = mixed = 0
    for n in range(x+1, top+1):
        fac = dict(factor(n, least))
        prime = not least[n]
        power = not prime and len(fac) == 1
        if prime:
            assert a[n] == 2*int(three_roots(n))
        if prime and a[n]:
            splits += 1
        if not prime and not power:
            mixed += 1
        # A separate divisor enumeration checks all logarithmic coefficients.
        ds = [1]
        for p, e in fac.items():
            ds = [d*p**j for d in ds for j in range(e+1)]
        total = 0
        left = [dict.fromkeys(fac, 0), dict.fromkeys(fac, 0)]
        right = [dict.fromkeys(fac, 0), dict.fromkeys(fac, 0)]
        for d in ds:
            k = n//d
            q = ih[d]*h[k]+2*it[d]*t[k]
            total += q
            if not q:
                continue
            exp = dict(factor(k, least))
            pair = left if d <= m**5 else right
            for p, e in fac.items():
                pair[0][p] += q*(6*exp.get(p, 0)-e)
                pair[1][p] += q*exp.get(p, 0)
        assert total == 0
        if prime:
            assert left[0][n] == 15*a[n] and left[1][n] == 3*a[n]
        elif not power:
            assert tuple(right) == data[n]
            assert all(left[i][p]+right[i][p] == 0 for i in range(2) for p in fac)
        if not any(v for row in left+right for v in row.values()):
            continue
        j = reading(x, n)
        if n in (x+1, top) or (prime and a[n] and splits <= 2):
            u = response(Q(x, n), J)
            assert j[0] <= u[1] and u[0] <= j[1]
        weight = times(j, Q(m**3, n))
        if prime and a[n]:
            target = plus(target, enclose_product(weight, log_int(n)))
        for i, denom in enumerate((6, 1)):
            def value(row):
                v = Z
                for p, e in row.items():
                    if e:
                        v = plus(v, times(log_int(p), Q(e, denom)))
                return enclose_product(weight, v)
            head[i] = plus(head[i], value(left[i]))
            if power:
                powers[i] = plus(powers[i], value(left[i]))
            if not prime and not power:
                tail[i] = plus(tail[i], value(data[n][i]))
    assert mixed == len(data)
    print(f'X={x}  split={splits}  two_or_more={mixed}  J={number(target)}')
    for i, scale in enumerate((5, 6)):
        error = plus(head[i], times(powers[i], -1))
        recovered = times(plus(error, tail[i]), Q(1, scale))
        assert recovered[0] <= target[1] and target[0] <= recovered[1]
        assert max(target[1], recovered[1])-min(target[0], recovered[0]) < Q(1, 10**32)
        print(f'  {scale}J  tail={number(tail[i])}  head={number(head[i])}  '
              f'power_head={number(powers[i])}  residual={number(error)}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep the checks enabled.')
    for m in (2, 3, 4, 5):
        reference(m, driver(m))
