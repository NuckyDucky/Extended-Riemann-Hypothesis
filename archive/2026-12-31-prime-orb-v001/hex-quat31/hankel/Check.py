"""Exact quaternion grid checks. Python 3.10+ standard library, no files written."""
from fractions import Fraction as R
from itertools import product
from math import sqrt
import json


class Q(tuple):
    def __new__(cls, a=0, b=0, c=0, d=0):
        return tuple.__new__(cls, map(R, (a, b, c, d)))

    def __add__(x, y):
        return Q(*(a+b for a, b in zip(x, y)))

    def __neg__(x):
        return Q(*(-a for a in x))

    def __sub__(x, y):
        return x + (-y)

    def __mul__(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return Q(a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
                 a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)

    def bar(x):
        return Q(x[0], -x[1], -x[2], -x[3])

    def sq(x):
        return sum(a*a for a in x)

    def inv(x):
        return Q(*(a/x.sq() for a in x.bar()))

    def __pow__(x, n):
        assert n >= 0
        y = Q(1)
        while n:
            if n % 2:
                y = y*x
            x = x*x
            n //= 2
        return y


O, I = Q(), Q(1)


def inverse(m):
    n = len(m)
    a = [row + [Q(i == j) for j in range(n)] for i, row in enumerate(m)]
    for i in range(n):
        p = next((k for k in range(i, n) if a[k][i] != O), None)
        if p is None:
            raise ValueError("singular")
        a[i], a[p] = a[p], a[i]
        u = a[i][i].inv()
        a[i] = [u*v for v in a[i]]
        for k in range(n):
            if k != i:
                a[k] = [t-a[k][i]*v for t, v in zip(a[k], a[i])]
    return [row[n:] for row in a]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), O)


def hankel(f, r):
    return [f[i:i+r] for i in range(r)]


def schur(m):
    h = inverse([row[:-1] for row in m[:-1]])
    col = [row[-1] for row in m[:-1]]
    s = m[-1][-1] - dot(m[-1][:-1], [dot(row, col) for row in h])
    assert s.inv() == inverse(m)[-1][-1]
    return s


def twists(f):
    out = []
    for r in range(1, len(f)//2+1):
        out.append(schur(hankel(f[1:], r))*schur(hankel(f, r)).inv())
    return out


def twist(x, z):
    return (x-z)*x*(x-z).inv()


def untwist(y, prev):
    for z in reversed(prev):
        t = z-y.bar()
        y = t.inv()*y*t
    return y


def predicted(nodes):
    zs = []
    for x in nodes:
        for z in zs:
            x = twist(x, z)
        zs.append(x)
    return zs


def unmask(zs):
    return [untwist(y, zs[:i]) for i, y in enumerate(zs)]


def polyprod(f, g):
    p = [O]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            p[i+j] = p[i+j]+a*b
    return p


def companion(f):
    r = len(f)//2
    t = inverse(hankel(f, r))
    return [-dot(f[r:], col) for col in zip(*t)] + [I]


def rem(p, re, sq):
    a = p.copy()
    while len(a) > 2:
        h = a.pop()
        a[-1] = a[-1] + h*Q(2*re)
        a[-2] = a[-2] - h*Q(sq)
    return a


def exact_recover(f):
    """Grid factorization only for the test family with integer Re and squared norm <=25."""
    p = companion(f)
    g = polyprod(p, [a.bar() for a in p])
    assert all(a == Q(a[0]) for a in g)
    classes = [(u, v) for u, v in product(range(-5, 6), range(1, 26))
               if u*u <= v and rem(g, u, v) == [O, O]]
    assert len(classes) == len(f)//2
    nodes = []
    check = [I]
    for u, v in classes:
        b, a = rem(p, u, v)
        x = -(a.inv()*b)
        assert x[0] == u and x.sq() == v
        assert dot(p, [x**i for i in range(len(p))]) == O
        nodes.append(x)
        check = polyprod(check, [Q(v), Q(-2*u), I])
    assert g == check
    v = [[x**i for x in nodes] for i in range(len(nodes))]
    return {x: dot(row, f) for x, row in zip(nodes, inverse(v))}


def read(terms, start, count):
    return [sum((a*(q**k)*b for a, q, b in terms), O)
            for k in range(start, start+count)]


def left(terms):
    return [a*q*a.inv() for a, q, b in terms]


def opposite(terms):
    return [(b.bar(), q.bar(), a.bar()) for a, q, b in terms]


def exact_tests(terms):
    for n in (0, 5, 13):
        f = read(terms, n, 2*len(terms))
        assert exact_recover(f) == {a*q*a.inv(): a*(q**n)*b for a, q, b in terms}
        gauge = Q(2, 1, -3, 1)
        changed = [(a*gauge, gauge.inv()*q*gauge, gauge.inv()*b) for a, q, b in terms]
        assert any(s[1] != t[1] for s, t in zip(terms, changed))
        assert read(changed, n, 2*len(terms)) == f


def main():
    terms = [(Q(1, 0, 1, 1), Q(1, 4), Q(2, 1, 0, -1)),
             (Q(2, 1, 0, 1), Q(-1, 0, 3), Q(0, 1, 2)),
             (Q(0, 1, 1), Q(0, 0, 0, 2), Q(1, -2, 3, 1)),
             (Q(1, -1, 2), Q(0, 1), Q(1, 1, -1))]
    tied = [terms[0], (Q(0, 1), Q(-1, 0, 4), Q(1, 0, 1)),
            (Q(1, 0, 1), Q(4), Q(1, 1))]
    for group in (terms[:3], tied):
        for g in (group, opposite(group)):
            exact_tests(g)
    errors = []
    for group in (terms, opposite(terms)):
        l = left(group[:3])
        z = predicted(l)
        assert z[-1] != l[-1] and unmask(z) == l
        for r in (1, 2, 3):
            v = [[a*(q**i) for a, q, b in group[:r]] for i in range(r)]
            w = [[(q**i)*b for i in range(r)] for a, q, b in group[:r]]
            alpha = [row[-1] for row in inverse(v)]
            beta = inverse(w)[-1]
            assert alpha[-1].inv()*group[r-1][1]*alpha[-1] == z[r-1]
            for n in (0, 13):
                s = schur(hankel(read(group[:r], n, 2*r), r))
                assert s.inv() == sum((beta[i]*(group[i][1].inv()**n)*alpha[i]
                                       for i in range(r)), O)
        row = []
        for n in (4, 12, 24, 48):
            f = read(group, n, 6)
            est = twists(f)
            recovered = unmask(est)
            p = companion(f)
            # Bounds verified as rational squared inequalities, rounded only for display.
            a = (est[-1]-z[-1]).sq()
            b = (recovered[-1]-l[-1]).sq()
            c = dot(p, [l[-1]**i for i in range(4)]).sq()
            assert a < 10000*R(4, 10)**n
            assert b < 10000*R(10, 17)**n
            assert c < 10000*R(1, 4)**n
            row.append([n] + [float(f"{sqrt(x):.6g}") for x in (a, b, c)])
        errors.append(row)
    i, j = Q(0, 1), Q(0, 0, 1)
    assert i*j != j*i and twist(j, i) == -i
    singular = [(I, i, I), (I, j, I), (I, -i, I)]
    try:
        inverse(hankel(read(singular, 0, 6), 3))
    except ValueError:
        pass
    else:
        raise AssertionError("three nodes on one sphere must have rank at most two")
    print(json.dumps({"result": "PASS", "finite_recoveries": 12,
                      "columns": ["N", "pivot error", "axis error", "companion residual"],
                      "left": errors[0], "conjugated_right": errors[1]}, indent=2))


if __name__ == "__main__":
    main()
