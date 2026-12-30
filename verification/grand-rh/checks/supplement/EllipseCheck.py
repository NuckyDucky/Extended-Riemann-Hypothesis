"""Integer/rational finite certificate for Delta and Sym^3 Delta.

Run python -B EllipseCheck.py with assertions enabled. Only Python's standard library is needed.
"""
import csv
import hashlib
import json
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
L, N = 12, 162754
STEP, HEIGHT = 20, 78
KMAX = STEP*HEIGHT
R = 2*STEP                      # radius 1/R
S, OUT = 10**15, 10**9
E = 6*KMAX**2                   # cosine error on scale S
J, T = 8192, 7                  # quadrature, last cosh index
SHIFT = 40
PI_NUM = 3141592653589793
PI_LO = Q(PI_NUM, S)
PI_HI = PI_LO+Q(1, S)
EPS = Q(1, 10**15)
MID = 128
ALPHAS = (0, 18, 22, 23)        # hundredths
WIDTHS = (30, 20, 16)           # hundredths
TARGET = 72


def ceilq(q):
    return -((-q.numerator)//q.denominator)


def ceilroot(n):
    a = isqrt(n)
    return a + (a*a < n)


def log_series(y):
    u = (y-1)/(y+1)
    assert 0 <= u <= Q(1, 3)
    s = sum(2*u**k/k for k in range(1, 34, 2))
    return s, s + 2*u**35/(35*(1-u*u))


LOG2 = log_series(Q(2))


def log_bounds(x):
    # Return integer endpoints on scale S.
    x = Q(x)
    assert x >= 1
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    a, b = log_series(x)
    return ((a+e*LOG2[0])*S)//1, ceilq((b+e*LOG2[1])*S)


def constants():
    # Machin's identity with rational alternating bounds.
    def atan(m, k):
        return sum(Q((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(k))
    assert 16*atan(5, 14) - 4*atan(239, 5) > PI_LO
    assert 16*atan(5, 13) - 4*atan(239, 6) < PI_HI
    assert log_bounds(N)[1] < L*S < log_bounds(N+1)[0]
    assert (Q(L, STEP)**26/factorial(26)) < Q(1, S)
    assert L**2 < 2*R**2
    assert 2*Q(1, 2)**(13*L//2)/(L*Q(13, 2)**2*(1-Q(1, 2)**(2*L))) < EPS
    assert Q(7**44, factorial(44)) < Q(1, S)
    assert Q(15**66, factorial(66)) < Q(1, S)
    assert 2*Q(6**66, factorial(66)) < Q(1, S)
    assert L == 12 and PI_HI/6 < Q(21, 40)
    r = Q(21, 50)
    assert Q(max(ALPHAS), 100)*((1-r)**-2 + (1+r)**-2) < 1
    assert HEIGHT-2*(len(ALPHAS)-1) == TARGET


def taylor(den, degree, hyperbolic=False):
    """Floor S times the Taylor polynomial at num/den, even degree."""
    D = den**degree*factorial(degree)
    coeff = [D//(den**j*factorial(j)) for j in range(degree, -1, -2)]

    def evaluate(num):
        y = num*num if hyperbolic else -num*num
        p = 0
        for c in coeff:
            p = p*y+c
        v = S*p//D
        return v if hyperbolic else max(-S, min(S, v))
    return evaluate


def boundary():
    """Lower bounds along the horizontal and vertical sides of the rectangles."""
    denom = 2*MID*100
    cos = taylor(denom, 64)
    cosh = taylor(denom, 64, True)
    modulator = taylor(6*S*2*MID, 42)
    outputs = {}
    for a, width in zip(ALPHAS[1:], WIDTHS):
        xs, ys = [0]*51, [0]*126
        for i in range(1, 2*MID*L, 2):
            factor = (2*MID*L-i)*(100*S-2*a*modulator(i*PI_NUM))
            c = cos(125*i)
            d = cosh(50*i)
            for j in range(51):
                xs[j] += factor*c*(S*cosh(j*i)//d)
            h = S*cosh(width*i)//d
            for j in range(126):
                ys[j] += factor*cos(j*i)*h
        err = (Q(15*L, S) + Q(20*L, 24*MID**2) +
               Q(216, 8*100**2))
        def lower(vals):
            return ((Q(min(vals), 2*MID**2*L*100*S**3)-err)*OUT)//1
        xlo, ylo = lower(xs), lower(ys)
        assert min(xlo, ylo) > 0
        outputs[a] = dict(width=width, horizontal=xlo, vertical=ylo)
    return outputs


def tau_values():
    # Jacobi's product and A q dB/dq = 8 B q dA/dq for B=A^8.
    tri = [(j*(j+1)//2, (-1)**j*(2*j+1)) for j in range(1, isqrt(2*N)+1)]
    b = [1]
    for n in range(1, N):
        total = 0
        for k, v in tri:
            if k > n:
                break
            total += (9*k-n)*v*b[n-k]
        q, r = divmod(total, n)
        assert r == 0
        b.append(q)
    assert b[:5] == [1, -24, 252, -1472, 4830]
    return [0] + b


def primes():
    sieve = bytearray([1])*(N+1)
    for p in range(2, N+1):
        if sieve[p]:
            for j in range(p*p, N+1, p):
                sieve[j] = 0
            yield p


def cosines(l, u):
    # Taylor through degree 24 at upper log endpoint divided by STEP.
    assert 0 <= u-l <= 2*STEP and 0 <= l <= u <= L*S
    y = Q(u, STEP*S)**2
    c = Q(1)
    for j in range(12, 0, -1):
        c = 1-c*y/((2*j)*(2*j-1))
    v = min(S, max(-S, (c*S)//1))
    cs = [S, v]
    for k in range(2, KMAX+1):
        cs.append((2*v*cs[-1])//S - cs[-2])
    return cs


def prime_sums(tau):
    # Arrays enclose the signed finite term from above on scale S^2.
    # Third array has the extra factor -2 cos(pi log n / 6) in degree 4.
    sums = [[0]*(KMAX+1) for _ in range(3)]
    modulator = taylor(6*S*S, 42)
    powers = 0
    count = 0
    for p in primes():
        count += 1
        lo, hi = log_bounds(p)
        m, n = 1, p
        v, w = 2, tau[p]
        while n <= N:
            powers += 1
            assert w == tau[n]-(p**11*tau[n//(p*p)] if m > 1 else 0)
            assert w*w <= 4*n**11
            cs = cosines(m*lo, m*hi)
            r = isqrt(n*S*S)
            assert r*r <= n*S*S < (r+1)**2
            # Enclose S * 2 log p (1 - log n/L) / ((n+1) sqrt n).
            a = Q(2*lo*(L*S-m*hi), L*(n+1)*(r+1))
            b = Q(2*hi*(L*S-m*lo), L*(n+1)*r)
            assert 0 <= a <= b
            for arr, num, den in ((sums[0], -w, n**5),
                                  (sums[1], 2*n**11*w-w**3, n**16)):
                x, y = (a, b) if num >= 0 else (b, a)
                lower = (x*num/den)//1
                upper = ceilq(y*num/den)
                assert lower <= upper and (lower >= 0 or upper <= 0)
                error = E if lower >= 0 else -E
                for k, c in enumerate(cs):
                    z = c+error
                    arr[k] += (upper if z >= 0 else lower)*z
            # Here lower and upper are the degree-4 endpoints.
            f = -2*modulator(PI_NUM*m*hi)
            corners = [r*q for r in (lower, upper) for q in (f-90, f+90)]
            low, high = min(corners)//S, -((-max(corners))//S)
            arr = sums[2]
            if low < 0 < high:
                for k, c in enumerate(cs):
                    arr[k] += max(low*(c-E), high*(c+E))
            else:
                error = E if low >= 0 else -E
                for k, c in enumerate(cs):
                    z = c+error
                    arr[k] += (high if z >= 0 else low)*z
            v, w = w, tau[p]*w-p**11*v
            n *= p
            m += 1
    return sums, count, powers


def gamma(h, t, sign=1):
    # Upper bound on sign times G_h(t).
    x, y = Q(2*h+1, 4), t/2
    a = x+SHIFT
    b = a*a+y*y
    lg = (log_bounds(b/PI_LO**2)[1] if sign == 1 else
          -log_bounds(b/PI_HI**2)[0])
    digamma = Q(lg, 2*S) - sign*a/(2*b) + 1/(12*a*a)
    trigamma = 1/(a*a) + 1/a
    for j in range(SHIFT):
        r = x+j
        d = r*r+y*y
        digamma -= sign*r/d
        trigamma += sign*(r*r-y*y)/(d*d)
    return digamma + trigamma/(2*L) + EPS


def pair_moments():
    # Upper Taylor enclosure of cosh(i/(2J)), multiplied by D.
    D = (2*J)**44 * factorial(44)
    assert Q(L, 2)**2 < Q(45*46, 2)
    coeff = [D//((2*J)**(2*j)*factorial(2*j)) for j in range(22)]
    sums = [[0]*(T+1) for _ in ALPHAS]
    modulator = taylor(6*S*J, 42)
    for i in range(1, L*J+1):
        d = 0
        for c in reversed(coeff):
            d = d*i*i+c
        d += 2*(L*J)**44
        sech = S*D//d
        w = sech*(L*J-i)*(2*(R*J)**2-i*i)
        assert w >= 0
        c = modulator(i*PI_NUM)+4+(S+J-1)//J
        for a, row in zip(ALPHAS, sums):
            z = w*(100*S-2*a*c)
            assert z >= 0
            for j in range(T+1):
                row[j] += z
                z *= (i-1)**2
    denom = S*(L*J)*2*(R*J)**2*J*100*S
    return [[(2*q*OUT)//(denom*J**(2*j)*factorial(2*j))
             for j, q in enumerate(row)] for row in sums]


def ellipse_x(k, M):
    b, g = R*M, max(0, 2*k-1)
    assert 0 <= g <= b
    X = (b*S-ceilroot((b*b-g*g)*S*S))//(2*b)
    assert 0 <= 2*X <= S
    return X


def pair_lower(moments, X):
    p = 0
    for c in reversed(moments):
        p = c + p*X*X//(S*S)
    return p


def certify(degree, vals, signed, moments, writer):
    checks = [[] for _ in ALPHAS]
    simple = []
    count = 0
    base35 = []
    for k, v in enumerate(vals):
        t = Q(k, STEP)
        G = gamma(6, t)+(gamma(17, t) if degree == 4 else 0)
        gu, pu = ceilq(G*OUT), ceilq(Q(v*OUT, S*S))
        u = gu+pu
        assert u >= 0
        if k <= STEP*35:
            base35.append(pair_lower(moments[0], ellipse_x(k, 35))-u)
        row = [degree, k, str(t), gu, pu, u]
        upper = [u]
        if u >= moments[0][0] and degree == 4:
            count += 1
            # Uniform error for the four shifted gamma factors.
            g = sum(gamma(h, t+s*PI_LO/6, -1)+Q(1, S)
                    for h in (6, 17) for s in (-1, 1))
            g1, p1 = ceilq(g*OUT), ceilq(Q(signed[k]*OUT, S*S))
            row.extend([g1, p1])
            for i, a in enumerate(ALPHAS[1:], 1):
                if k <= (HEIGHT-2*i)*STEP:
                    q = u+ceilq(Q(a*(g1+p1), 100))
                    assert q >= 0
                    upper.append(q)
        else:
            row.extend(['', ''])
        def best(i, x):
            return max((pair_lower(moments[j], x)-w, ALPHAS[j])
                       for j, w in enumerate(upper[:i+1]))
        # Each of the first three stages certifies the horizontal bound
        # required everywhere within 5/4 of the next set of mesh heights.
        for i, width in enumerate(WIDTHS):
            if k <= (HEIGHT-2*i)*STEP:
                gap, a = best(i, width*S//100)
                checks[i].append((gap, k))
                row.extend([a, gap])
            else:
                row.extend(['', ''])
        gap0, a = best(len(ALPHAS)-1, 0)
        simple.append(gap0)
        row.extend([a, gap0])
        if k <= TARGET*STEP:
            x = ellipse_x(k, TARGET)
            gap, a = best(len(ALPHAS)-1, x)
            checks[-1].append((gap, k))
            row.extend([x, a, gap])
        else:
            row.extend(['']*3)
        writer.writerow(row)
    stages = []
    for i, test in enumerate(checks):
        gap, k = min(test)
        assert gap > 0, (degree, i, gap, k)
        stages.append(dict(top=HEIGHT-2*i, gap=gap, tightestK=k))
    assert min(base35) > 0
    first = next((i for i, g in enumerate(simple) if g <= 0), KMAX+1)
    assert first >= 21*STEP+1
    return dict(stages=stages, simpleThrough=str(Q(2*first-1, R)),
                simpleGap=min(simple[:first]), base35Gap=min(base35),
                shiftedRows=count)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run():
    constants()
    edges = boundary()
    moments = pair_moments()
    assert all(c > 0 for row in moments for c in row)
    tau = tau_values()
    sums, count, powers = prime_sums(tau)
    info = dict(L=L, N=N, primes=count, primePowers=powers, step=str(Q(1, STEP)),
                radius=str(Q(1, R)), topMeshHeight=HEIGHT, scale=S,
                cosineError=str(Q(E, S)), outputScale=OUT, pairMoments=moments,
                quadratureStep=str(Q(1, J)), gammaShift=SHIFT, degree={},
                alphasInHundredths=ALPHAS, boundary=edges, jointM=TARGET)
    table = ROOT/'EllipseCheck.csv'
    with table.open('w', newline='', encoding='ascii') as fp:
        writer = csv.writer(fp, lineterminator='\n')
        writer.writerow(['degree', 'k', 'height', 'gammaUpper', 'primeUpper',
                         'totalUpper', 'negativeShiftGammaUpper',
                         'negativeShiftPrimeUpper', 'alpha30', 'gap30',
                         'alpha20', 'gap20', 'alpha16', 'gap16',
                         'alphaSimple', 'simpleGap', 'XlowerScaled',
                         'alphaEllipse', 'gapEllipse'])
        for degree, vals in zip((2, 4), sums):
            info['degree'][degree] = certify(degree, vals, sums[2], moments, writer)
    info['scriptSHA256'] = digest(Path(__file__))
    info['tableSHA256'] = digest(table)
    receipt = json.dumps(info, indent=2)+'\n'
    (ROOT/'EllipseCheck.json').write_bytes(receipt.encode('ascii'))
    print(receipt, end='')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run()
