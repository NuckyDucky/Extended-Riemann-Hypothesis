"""Two checks for CylinderSlice.md. Python 3.10+, standard library only.

The tabulated split-prime sums use directed rational enclosures. The
independent convolution comparison uses Decimal and is diagnostic.
Run in the directory containing check_moment_rows.py.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt

from check_moment_rows import split, weight

R = Q(16, 15)
ROOTS = (-1, -1, 0, 1, 2, 3)
SCALE = 10**40


def coefficients(q, roots):
    """Ascending coefficients of -product (T-q^a)."""
    c = [-1]
    for a in roots:
        t = q**a
        c = [-t*c[0]] + [u-t*v for u, v in zip(c, c[1:])] + [c[-1]]
    return c


B = coefficients(R, ROOTS)
H = coefficients(R, ROOTS + (0,))


def multiply(a, b, p):
    # X^3=X+1. Entries are constant first.
    c = [0]*5
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    for i in (4, 3):
        c[i-2] += c[i]
        c[i-3] += c[i]
    return tuple(t % p for t in c[:3])


def three_roots(p):
    # The caller supplies a prime. Test divisibility into X^p-X.
    n, a, b = p, (1, 0, 0), (0, 1, 0)
    while n:
        if n & 1:
            a = multiply(a, b, p)
        b = multiply(b, b, p)
        n //= 2
    return a == (0, 1, 0)


def verify_primes(n):
    # Independent sieve and polynomial check against the ellipse.
    s = [True]*(n+1)
    for i in range(2, isqrt(n)+1):
        if s[i]:
            for k in range(i*i, n+1, i):
                s[k] = False
    primes = [p for p in range(24, n+1) if s[p] and three_roots(p)]
    assert primes == split(n)
    return primes


def floor(x):
    return x.numerator // x.denominator


def down(x):
    return Q(floor(x*SCALE), SCALE)


def enclose(x, y):
    assert x <= y
    return down(x), -down(-y)


def times(a, c):
    x, y = a[0]*c, a[1]*c
    return (x, y) if c >= 0 else (y, x)


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def unit_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    # 44 nonnegative terms and the first omitted term times a geometric tail.
    w = z*z
    lo = Q(0)
    for j in reversed(range(44)):
        lo = Q(1, 2*j+1) + w*lo
    lo *= 2*z
    return enclose(lo, lo+2*z**89/(89*(1-w)))


@lru_cache(None)
def log_bounds(x):
    x = Q(x)
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < Q(2)**k:
        k -= 1
    return plus(times(unit_log(Q(2)), k), unit_log(x/Q(2)**k))


def exact_weight(y):
    if y <= 1:
        v = ((y/4-Q(4, 3))*y+3)*y
        return v, v
    a = 4-Q(25, 12)/y
    return plus((a, a), times(log_bounds(y), -1/y))


def response(y, coeff=H):
    a = (Q(0), Q(0))
    for j, c in enumerate(coeff):
        a = plus(a, times(exact_weight(y*R**j), c))
    return enclose(*a)


ZERO = (Q(0), Q(0))


def prime_row(m, primes):
    """Enclose sqrt(X) times each contribution at X=m^6."""
    x = m**6
    for p in primes:
        if x < p < R**7*x:
            a, b = response(Q(x, p))
            l, h = log_bounds(p)
            assert l > 0 and (a > 0 or b < 0)
            v = [w*z for w in (a, b) for z in (l, h)]
            yield p, enclose(min(v)*m**3/p, max(v)*m**3/p)


def as_decimal(q):
    return Decimal(q.numerator)/q.denominator


def convolution(u, beta):
    # Untruncated convolution has transform
    # 24/((z-1)^2 z (z+1) (z+2) (z+3)). Use partial fractions.
    def base(v):
        if v <= 0:
            return Decimal(0)
        e = v.exp()
        return e*(v-Decimal(25)/12)+4-3/e+Decimal(4)/3/e**2-Decimal(1)/4/e**3

    # Cut each ray off at beta by inclusion and exclusion.
    total = Decimal(0)
    for mask in product((0, 1), repeat=len(ROOTS)):
        j = sum(mask)
        k = sum(a for a, b in zip(ROOTS, mask) if not b)
        total += (-1)**j*(k*beta).exp()*base(u-j*beta)
    return total


def diagnostics(primes):
    with localcontext() as ctx:
        ctx.prec = 80
        r = as_decimal(R)
        beta = r.ln()
        tested = 0
        for j in range(-8, 65):
            u = beta*j/8
            val = sum(as_decimal(c)*weight((i*beta-u).exp()) for i, c in enumerate(B))
            assert abs(val-convolution(u, beta)) < Decimal('1e-68')
            if 0 < j < 48:
                assert val > 0
            else:
                assert abs(val) < Decimal('1e-68')
            tested += 1
        print('Box convolution and six differences agree at', tested, 'arguments.')
        for m in (2, 3, 4, 5):
            x = m**6
            low, high = ZERO, ZERO
            ps, ns = 0, 0
            for _, a in prime_row(m, primes):
                if a[0] > 0:
                    high = plus(high, a)
                    ps += 1
                else:
                    low = plus(low, a)
                    ns += 1
            answer = plus(high, low)
            assert answer[1]-answer[0] < Q(1, 10**31)
            # All primes up to the sieve limit, even outside the shell.
            # Terms beyond it vanish by the exact support calculation.
            row = [(Decimal(p), Decimal(p).ln()) for p in primes]
            z = [sum(lp/p*weight(r**j*x/p) for p, lp in row) for j in range(8)]
            direct = m**3 * sum(as_decimal(a)*v for a, v in zip(H, z))
            if ps+ns == 0:
                # Exact shell is empty. Ordinary rounded subtraction at
                # eighty digits can leave a tiny nonzero remainder.
                assert answer == ZERO and abs(direct) < Decimal('1e-68')
                print(f'X={x:5}  empty shell  D=0 exactly')
                continue
            assert as_decimal(answer[0]) <= direct <= as_decimal(answer[1])
            print(f'X={x:5}  -{ns} +{ps}  negative={as_decimal(low[0]):.10e}  '
                  f'positive={as_decimal(high[0]):.10e}  '
                  f'D in [{as_decimal(answer[0]):.40f}, {as_decimal(answer[1]):.40f}]')


def interpolate(primes, m=500, s=6, x0=4096):
    """Numerical check on the grid a*(m+i)^s, a=x0/m^s."""
    with localcontext() as ctx:
        ctx.prec = 76
        d = Decimal
        r, a = as_decimal(R), d(x0)
        xs = [(1+d(i)/m)**s for i in range(6)]
        x = (1+d(1)/(2*m))**s
        assert 1 < x < xs[1] < xs[-1] < r
        assert R**7*x0*Q(m+5, m)**s < 24549

        def dd(nodes):
            row = [v.ln() for v in nodes]
            for k in range(1, len(nodes)):
                row = [(row[j+1]-row[j])/(nodes[j+k]-nodes[j])
                       for j in range(len(row)-1)]
            return row[0]

        weights = []
        for i, v in enumerate(xs):
            value = dd(xs[:i]+[x]+xs[i+1:])/dd(xs)
            for j, w in enumerate(xs):
                if i != j:
                    value *= (x-w)/(v-w)
            weights.append(value)

        def residual(f):
            return f(x)-sum(w*f(v) for v, w in zip(xs, weights))

        for k in range(5):
            assert abs(residual(lambda v: v**k if k else d(1))) < d('1e-52')
        assert abs(residual(lambda v: v.ln())) < d('1e-52')
        ps = [d(p) for p in primes if a < p < r**7*a*xs[-1]]
        logs = [(p, p.ln()/p) for p in ps]

        def row(v):
            return a.sqrt()*v*sum(
                lp*sum(as_decimal(c)*weight(r**j*a*v/p) for j, c in enumerate(H))
                for p, lp in logs)

        crossing = [d(0)]*8
        counts = [0]*8
        for p, lp in logs:
            for j, c in enumerate(H):
                y = p/(r**j*a)
                # Measure the change of branch directly at each scaled knot.
                def atom(v):
                    return v*weight(v/y)
                err = residual(atom)
                if 1 < y < xs[-1]:
                    assert err > 0
                    counts[j] += 1
                    crossing[j] += a.sqrt()*lp*as_decimal(c)*err
                else:
                    assert abs(err) < d('1e-52')
        true_value = row(x)
        approx = sum(w*row(v) for w, v in zip(weights, xs))
        assert abs(true_value-approx-sum(crossing)) < d('1e-50')
        print(f'Grid at X={x0}  m={m}  s={s}  {len(ps)} split primes, '
              f'{sum(counts)} crossing in {counts}')
        print(f'Scaled value={true_value:.15e}, interpolated={approx:.15e}, '
              f'signed correction={sum(crossing):.10e}')
        print('Signed edge contributions', ', '.join(f'{y:.6e}' if y else '0' for y in crossing))
        return counts, crossing


if __name__ == '__main__':
    assert sum(H) == 0 and sum(j*c for j, c in enumerate(H)) == 0
    assert all(sum(c*R**(a*j) for j, c in enumerate(B)) == 0 for a in ROOTS)
    assert sum(j*c*R**(-j) for j, c in enumerate(B)) == 0
    limit = floor(R**7*5**6) + 1
    all_split = verify_primes(limit)
    print('Split primes above 23 through', limit, 'by two methods:', len(all_split))
    diagnostics(all_split)
    interpolate(all_split)
    interpolate(all_split, m=3000)
