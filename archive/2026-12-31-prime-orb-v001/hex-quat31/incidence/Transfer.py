"""Exact checks of the cosine transfer. No Lean or analytical estimates."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def value(n, z):
    """Evaluate the nonconstant cosine series at z = cos x."""
    a, t = F(1), z
    total = F(0)
    for k in range(1, n+1):
        total += (-1)**(k+1)*2*comb(2*n, n-k)*t
        a, t = t, 2*z*t-a
    return total / comb(2*n, n)


def main():
    coeff = {0: 1}
    tests = 0
    for n in range(1, 65):
        # Independent Laurent expansion by convolution with 2-z-z^{-1}.
        coeff = {j: 2*coeff.get(j, 0)-coeff.get(j-1, 0)-coeff.get(j+1, 0)
                 for j in range(-n, n+1)}
        den = comb(2*n, n)
        assert den >= 2**n
        assert coeff[0] == den
        assert all(coeff[j] == (-1)**abs(j)*comb(2*n, n-j) for j in coeff)
        assert sum(abs(v) for j,v in coeff.items() if j) == 4**n-den
        eps = F(1, den)
        points = [F(j, 32) for j in range(16, 33)]
        vals = [value(n, z) for z in points]
        for z, out in zip(points, vals):
            assert out == 1-(2-2*z)**n*eps
            assert 1-eps <= out <= 1
            tests += 1
        # Independent positive measures, allowing arbitrary cancellation.
        for k in range(1, 18):
            mu = [F((k*j+2)%13, 37) for j in range(17)]
            base = [F((k+j*j)%11, 29) for j in range(17)]
            s = sum((m-b)*v for m,b,v in zip(mu,base,vals))
            assert (1-eps)*sum(mu)-sum(base) <= s <= sum(mu)-(1-eps)*sum(base)
    print(f"PASS degrees 1..64, {tests} exact cosine points, {64*17} signed measure comparisons")


if __name__ == "__main__":
    main()
