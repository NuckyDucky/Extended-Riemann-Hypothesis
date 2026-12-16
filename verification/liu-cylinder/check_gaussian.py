"""Interval checks for GaussianReview.md. Requires python-flint 0.9.0."""

from math import gcd, isqrt

from flint import acb, arb, arb_mat, ctx

LIMIT = 4096
SIZE = 5
STEP = 32
BAD = (2, 3, 23)
SAMPLES = {11: 1, 47: 0, 59: 3, 71: 0, 83: 1, 107: 1,
           131: 0, 167: 3, 179: 0, 191: 1, 227: 1, 239: 0}


def local(p, k, roots):
    """Compute the four local traces separately, then group the two pairs."""
    if p == 23:
        tr = 1
    elif roots == 0:
        tr = 2 if k % 3 == 0 else -1
    elif roots == 1:
        tr = 2 if k % 2 == 0 else 0
    else:
        assert roots == 3
        tr = 2
    a = (0 if p == 2 else 1 if p % 4 == 1 else -1) ** k
    b = (0 if p == 3 else 1 if p % 3 == 1 else -1) ** k
    return tr * (1 + a*b), tr * (a + b)


def coefficients():
    samples = {}
    terms = []
    for p in range(2, LIMIT+1):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        roots = sum((x**3-x-1) % p == 0 for x in range(p))
        if p in SAMPLES:
            samples[p] = roots
        first = local(p, 1, roots)
        for k in range(1, 13):
            a, b = local(p, k, roots)
            if p in BAD:
                cube = 4 if k % 6 == 3 else 0
            else:
                assert (a+b == 0 or pow(p, k, 12) == 1)
                assert (a-b == 0 or pow(p, k, 12) == 11)
                cube = 8 if k % 6 == 3 and p % 12 == 11 and roots != 1 else 0
            assert a-b-cube == (first[0]-first[1] if gcd(k, 6) == 1 else 0)
            if p**k <= LIMIT and (a or b):
                u = arb(p).log()
                terms.append((a, b, u / arb(p**k).sqrt(), (k*u)**2))
    assert samples == SAMPLES and 2**13 > LIMIT
    return terms


def completion(t):
    """Common conductor and gamma contribution for either degree-four pair."""
    eps = arb(2)**-52
    end = arb(128)

    def integrand(z, _analytic):
        # Meromorphic. Enclosures meeting a pole yield a nonfinite ball.
        return -(-z*z/(4*t)).expm1() / (2*(z/2).sinh())

    integral = acb.integral(integrand, eps, end).real
    omitted = eps**2/(8*t) + 2*(-end/2).exp()/(1-(-end).exp())
    J = integral + arb(0, omitted)
    real_form = -arb.const_euler() - (8*arb.pi()).log() + J

    # Check the same gamma integral in its original frequency variable.
    Y = arb(40)
    half = arb(1)/2
    log2pi = (2*arb.pi()).log()

    def spectral(z, _analytic):
        return (-t*z*z).exp()*((half+acb(0, 1)*z).digamma()-log2pi)

    integral = acb.integral(spectral, 0, Y).real
    # |Re psi(1/2+iy) - log(2*pi)| <= 4 + 10 y^2.
    bound = (-t*Y*Y).exp()*(4/(2*t*Y) + 10*(Y/(2*t) + 1/(4*t*t*Y)))
    frequency_form = 2*(t/arb.pi()).sqrt()*(integral + arb(0, bound))
    assert frequency_form.is_finite() and real_form.overlaps(frequency_form)
    return arb(76176).log() + 4*real_form.intersection(frequency_form)


def readings(t, terms):
    """Each pair has four local eigenvalues of modulus at most one."""
    base = completion(t)
    a, b = arb(0), arb(0)
    for left, right, weight, square in terms:
        pulse = -2*weight*(-square/(4*t)).exp()
        a += left*pulse
        b += right*pulse
    L = arb(LIMIT).log()
    slope = L/(2*t) - arb(1)/2
    assert L > 2 and slope > 0
    tail = 8*(L/2-L**2/(4*t)).exp()*(L/slope + 1/slope**2)
    scale = (4*arb.pi()*t).sqrt()
    left, right = (a + arb(0, tail))/scale, (b + arb(0, tail))/scale
    return (base/scale+left, base/scale+right, left+right, left-right)


def determinant(values, n, diff=False):
    def entry(k):
        return values[k]-values[k+1] if diff else values[k]
    return arb_mat([[entry(i+j) for i in range(n)] for j in range(n)]).det()


def moments(a):
    """Integer arithmetic in the slice u + v*N, N^2 = -3, indexed by n for n^(-iy)."""
    def norm2(z):
        return z[0]**2 + 3*z[1]**2
    square = {}
    for p, (u, v) in a.items():
        for q, (s, t) in a.items():
            x, y = square.get(p*q, (0, 0))
            square[p*q] = x + u*s - 3*v*t, y + u*t + v*s
    return sum(map(norm2, a.values())), sum(map(norm2, square.values()))


def check_grid(h, terms):
    rows = [readings(k*h, terms) for k in range(2, 2*SIZE+2)]
    plus, minus, raw, signed = map(list, zip(*rows))
    full = [a+b for a, b in zip(plus, minus)]
    print("h =", h, "Z at 2h, 3h, 4h", *full[:3])
    for name, values in [("L1 L4", plus), ("L2 L3", minus), ("F", full)]:
        for diff in (False, True):
            dets = [determinant(values, i, diff) for i in range(1, SIZE+1)]
            print(name, "first difference" if diff else "ordinary", *dets)
            assert all(d > 0 for d in dets)
    for name, values in [("signed quotient", signed), ("raw prime sum", raw)]:
        d = determinant(values, 2)
        print(name, "two by two determinant", d)
        assert d < 0


def main():
    ctx.prec = 128
    terms = coefficients()
    print("Twelve cubic root counts and local tests through exponent 12 passed.")
    paint = {p: {0: (1, 1), 1: (0, 0), 3: (-2, 0)}[r] for p, r in SAMPLES.items()}
    assert moments(paint) == (28, 1456)
    assert moments({2**k: (1, 0) for k in range(1, 5)}) == (4, 44)
    print("Moments for the twelve primes (28, 1456) and four powers of two (4, 44).")
    for h in (arb(1)/STEP, arb(2).sqrt()/STEP):
        check_grid(h, terms)


if __name__ == "__main__":
    main()
