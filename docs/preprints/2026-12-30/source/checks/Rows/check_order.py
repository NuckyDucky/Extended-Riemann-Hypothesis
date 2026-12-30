"""Test the swap formula by multiplication over the integer ring Z[sqrt(3)]."""
from fractions import Fraction
from itertools import product


# First 4 entries are real coefficients of 1,i,j,k and the last 4 multiply sqrt(3).
zero = (0,) * 8
unit = (1,) + (0,) * 7


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, n):
    return tuple(x * n for x in a)


def hamilton(a, b):
    w, x, y, z = a
    r, i, j, k = b
    return (w*r-x*i-y*j-z*k, w*i+x*r+y*k-z*j,
            w*j-x*k+y*r+z*i, w*k+x*j-y*i+z*r)


def multiply(a, b):
    bot = add(hamilton(a[:4], b[:4]), scale(hamilton(a[4:], b[4:]), 3))
    top = add(hamilton(a[4:], b[:4]), hamilton(a[:4], b[4:]))
    return bot + top


def scan(samples, t, L):
    coefficients = [unit] + [zero]*4
    for root, ordinate in samples:
        x = root * L
        y = x * (ordinate - t)
        if y.denominator != 1 or y % 2:
            raise ValueError("nonintegral stroke")
        y = int(y)
        p = (0, x, 0, 0, 0, 0, 0, 0)
        q = (0, 0, 0, abs(y)//2, 0, 0, y//2, 0)
        for stroke in (p, q, scale(p, -1), scale(q, -1)):
            for k in range(4, 0, -1):
                coefficients[k] = add(coefficients[k], multiply(coefficients[k-1], stroke))
    return coefficients


def fit(samples):
    mass = sum(x*x for x, z in samples)
    return mass, Fraction(sum(x*x*z for x, z in samples), mass)


def moments(samples, t):
    terms = [x*x*(z-t) for x, z in samples]
    return sum(terms), sum(abs(a) for a in terms)


def check(left, right):
    h, a = fit(left)
    j, b = fit(right)
    mid = (a+b)/2
    for t in [Fraction(0), mid]:
        L = 2 * t.denominator
        ab = scan(left + right, t, L)
        ba = scan(right + left, t, L)
        if ab[:4] != ba[:4] or ab[1] != zero:
            raise ArithmeticError("early coefficient")
        f, d = moments(left, t)
        g, e = moments(right, t)
        difference = add(ab[4], scale(ba[4], -1))
        target = 2 * L**4 * (f*e - d*g)
        if difference != (0, 0, 0, 0, 0, target, 0, 0):
            raise ArithmeticError("commutator")
        if t == mid:
            norm = target / (h*j*L**4)
            if norm != (a-b)*(d/h+e/j) or abs(norm) < (a-b)**2:
                raise ArithmeticError("midpoint")


if __name__ == "__main__":
    total = 0
    for roots in [(1, 2), (1, 2, 3), (1, 2, 1, 2)]:
        for values in product((-2, 0, 1, 3), repeat=len(roots)):
            row = list(zip(roots, values))
            cut = (len(roots)+1)//2
            check(row[:cut], row[cut:])
            check(row[:cut], row)
            total += 2
    print(f"{total} block pairs, each in both orders at zero and at the midpoint.")
    print("Exact quadratic, cubic and fourth-difference tests passed.")
