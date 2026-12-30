"""Enclose the two completed readings of discriminant -23 at four heights.

Run with Python 3.10+ and no third-party packages. All interval operations
use integers, rounded out at a fixed denominator. The bounds in the paper
for the omitted series, the infinite tail, interpolation and variation in
height are included in the final tests. No floating point arithmetic.
"""
from fractions import Fraction as F
from math import factorial, isqrt, lcm

S = 10**64
T = 10**8
J = 287_133_985
RAD = 10
N = 24
BLOCKS, DEGREE = 64, 15
GRID = BLOCKS * DEGREE


def ceildiv(n, d):
    return -((-n)//d)


class I:
    """Interval [l/S,r/S] with signed integer endpoints."""
    __slots__ = ('l', 'r')

    def __init__(self, l, r):
        assert l <= r
        self.l, self.r = l, r

    @classmethod
    def rat(cls, x):
        x = F(x) * S
        return cls(x.numerator // x.denominator, ceildiv(x.numerator, x.denominator))

    def __neg__(self):
        return I(-self.r, -self.l)

    def __add__(self, b):
        return I(self.l+b.l, self.r+b.r)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        v = (self.l*b.l, self.l*b.r, self.r*b.l, self.r*b.r)
        return I(min(v)//S, ceildiv(max(v), S))

    def times(self, k):
        assert isinstance(k, int)
        return I(self.l*k, self.r*k) if k >= 0 else -self.times(-k)

    def div(self, k):
        assert isinstance(k, int) and k > 0
        return I(self.l//k, ceildiv(self.r, k))

    def inflate(self, n):
        return I(self.l-n, self.r+n)

    def print_bounds(self, decimals=13):
        d = 10**decimals
        def out(k):
            return ('-' if k < 0 else '') + str(abs(k)//d) + '.' + str(abs(k)%d).zfill(decimals)
        return '['+out((self.l*d)//S)+', '+out(ceildiv(self.r*d, S))+']'


ZERO, ONE = I.rat(0), I.rat(1)


def atan_inv(n):
    # Alternating Taylor series for arctan(1/n).
    def term(k):
        return F((-1)**k, (2*k+1)*n**(2*k+1))
    u = sum(term(k) for k in range(56))
    return I(I.rat(u).l, I.rat(u+term(56)).r)


def alpha():
    # Machin's identity, followed by a directed square-root enclosure.
    p = atan_inv(5).times(16) - atan_inv(239).times(4)
    k = isqrt(23*S*S)
    return I((2*p.l*S)//(k+1), ceildiv(2*p.r*S, k))


def series(x, kind):
    # Horner through degree 51. On [-1,1] the 52nd derivative has
    # modulus at most 3 for exp, sin and cos.
    assert -S <= x.l <= x.r <= S
    coeff = {'exp': (1,), 'cos': (1,0,-1,0), 'sin': (0,1,0,-1)}[kind]
    y = ZERO
    for n in reversed(range(52)):
        y = ONE.times(coeff[n%len(coeff)]) + (x*y).div(n+1)
    return y.inflate(ceildiv(3*S, factorial(52)))


def decay(x):
    y = series((-x).div(128), 'exp')
    for _ in range(7):
        y = y*y
    return y


def weights():
    # Exact integral weights on [0,15] at its sixteen integer nodes.
    d = DEGREE
    w = []
    for i in range(d+1):
        poly = [F(1)]
        for j in range(d+1):
            if j == i:
                continue
            a = [F(0)]*(len(poly)+1)
            for n, y in enumerate(poly):
                a[n] -= y*F(j, i-j)
                a[n+1] += y*F(1, i-j)
            poly = a
        w.append(sum(y*F(d**(n+1), n+1) for n, y in enumerate(poly)))
    for n in range(d+1):
        assert sum(y*i**n for i, y in enumerate(w)) == F(d**(n+1), n+1)
    den = lcm(*(x.denominator for x in w))
    return [int(x*den) for x in w], den*GRID


def forms():
    # Both forms dominate (a*a+b*b)/2.
    r, s = [0]*(N+1), [0]*(N+1)
    bound = isqrt(2*N)
    for a in range(-bound, bound+1):
        for b in range(-bound, bound+1):
            i, j = a*a+a*b+6*b*b, 2*a*a+a*b+3*b*b
            if 0 < i <= N:
                r[i] += 1
            if 0 < j <= N:
                s[j] += 1
    return [(r[i]+2*s[i], r[i]-s[i]) for i in range(1,N+1)]


def samples():
    coefs = forms()
    al = alpha()
    assert al.l*10 > 13*S
    up = series(I.rat(F(1, 2*GRID)), 'exp')
    e = ONE
    table = []
    for _ in range(4*GRID+1):
        q = decay(al*e*e)
        f, d = ZERO, ZERO
        for a, b in reversed(coefs):
            f, d = q*(f+ONE.times(a)), q*(d+ONE.times(b))
        table.append((e*f, e*d))
        e = e*up
    return table


def reading(table, t):
    angle = I.rat(t/GRID)
    c, s = series(angle, 'cos'), series(angle, 'sin')
    vals = []
    x, y = ONE, ZERO
    for f, d in table:
        vals.append((x*f, x*d))
        x, y = c*x-s*y, s*x+c*y
    w, den = weights()
    f = d = ZERO
    for start in range(0,4*GRID,DEGREE):
        for i, wi in enumerate(w):
            a, b = vals[start+i]
            f, d = f+a.times(wi), d+b.times(wi)
    # Bounds for the two omitted tails and the interpolation error
    # are together < 10^-12, as proved in the article.
    err = S//10**12
    pole = I.rat(F(3,2)/(t*t+F(1,4)))
    return (f.div(den)-pole).inflate(err), d.div(den).inflate(err)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    table = samples()
    readings = []
    for k in (J-RAD, J+RAD, 2*J, 3*J):
        f, d = reading(table, F(k, T))
        readings.append((f,d))
        print(f'{k}/{T}  F {f.print_bounds()}  D3 {d.print_bounds()}')
    (a,b), (c,d), (p,r), (q,v) = readings
    assert a.r < -S//10**9 and c.l > S//10**9
    assert min(b.l,d.l) > S//20
    # At heights >= 5 the two derivatives have modulus < 2.
    # Include movement across the full possible interval for each harmonic.
    for k, f, g in [(2,p,r), (3,q,v)]:
        t = 2*k*RAD*S//T
        x, y = f.inflate(t), g.inflate(t)
        print(f'harmonic {k}  F {x.print_bounds()}  D3 {y.print_bounds()}')
        assert x.r < -S//10**6
        assert y.r < -S//10**6 if k==2 else y.l > S//10**6
    print('PASS. Opposite signs for D3/F at the endpoints. Both factors')
    print('are nonzero on the doubled and tripled intervals.')


if __name__ == '__main__':
    main()
