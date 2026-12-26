"""Independent small-cutoff check for the fourth-order strip test.

Run with python -B AltStrip.py. No project imports or input files.
The link from the sampled inequalities to zeros requires separate analysis.
"""
import json
from pathlib import Path
from fractions import Fraction as R
from math import factorial, isqrt

N = 4096
S = 10**15
H = 105
# Coefficients b_j (3/2)^j / (j-1)!, j = 1,...,4.
W = [R(15, 32), R(45, 64), R(27, 64), R(27, 256)]


def series(r):
    assert 0 <= r <= R(1, 2)
    return sum(r**k/k for k in range(1, 65))


LOG2 = series(R(1, 2))


def logarithm(x):
    x = R(x)
    assert x >= 1
    e = 0
    while x >= 2:
        x /= 2
        e += 1
    assert (1+e)*S < 65*2**64
    v = (S*(e*LOG2 + series(1-1/x))) // 1
    return R(v, S), R(v+2, S)


def tau_list():
    # q(Delta'/Delta) = 1 - 24 sum sigma(n) q^n.
    sigma = [0]*(N+1)
    for d in range(1, N+1):
        for j in range(d, N+1, d):
            sigma[j] += d
    tau = [0, 1]
    for n in range(2, N+1):
        w, r = divmod(-24*sum(sigma[k]*tau[n-k] for k in range(1, n)), n-1)
        assert r == 0
        tau.append(w)
    return tau


def rotations(l):
    x = l / 5
    assert 0 <= x <= R(5, 3)
    c = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(13))
    s = sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(12))
    a, b = (S*c)//1, (S*s)//1
    u, v = S, 0
    for k in range(H+1):
        yield u-8*k, u+8*k
        u, v = (a*u-b*v)//S, (a*v+b*u)//S


def prime_sums():
    tau = tau_list()
    totals = [[0]*(H+1) for _ in range(2)]
    count = 0
    for p in range(2, N+1):
        if any(p%d == 0 for d in range(2, isqrt(p)+1)):
            continue
        lp = logarithm(p)
        t, w = 2, tau[p]
        n = p
        while n <= N:
            count += 1
            assert w*w <= 4*n**11
            ln = logarithm(n)
            root = isqrt(n*S*S)
            factors = [lp[j]*sum(wt*ln[j]**i for i, wt in enumerate(W))*S/(root+1-j)
                       for j in (0, 1)]
            intervals = []
            for weight in (R(-w, n**7), R(2*n**11*w-w**3, n**18)):
                left, right = sorted(f*S*weight for f in factors)
                intervals.append((left//1, -((-right)//1)))
            for k, (cl, ch) in enumerate(rotations(ln[0])):
                for row, (l, h) in zip(totals, intervals):
                    row[k] += max(cl*l, cl*h, ch*l, ch*h)
            t, w = w, tau[p]*w-p**11*t
            n *= p
    return totals, count


def arch(x, t):
    # pi>3.14 is sufficient for this upper bound.
    ret = W[0]*(logarithm((x*x+t*t)/R(628,100)**2)[1]/2+1/x)
    for k in (1, 2, 3):
        ret += W[k]*factorial(k)*(x**(-k-1)+x**(-k)/k)
    return ret


def tail():
    L = logarithm(N)[1]
    start = sum(w*L**k for k, w in enumerate(W))
    integral = sum(w*factorial(k)*sum(L**j/factorial(j) for j in range(k+1))
                   for k, w in enumerate(W))
    return R(7, 5)*(start+integral)/N


def up(x):
    return -((-x*10**6)//1)


def run():
    assert R(5, 3)**25/factorial(25) < R(1, S)
    assert 32*H < S
    assert (2+R(13, N))*logarithm(2)[1] < R(7, 5)
    assert logarithm(N)[0] > 2
    assert R(225, 226)**4 > R(982, 1000)
    sums, count = prime_sums()
    print(f'N={N}, prime powers={count}, k=0..{H}, height=k/5')
    print('Degree  peak k   finite+gamma   tail    total   (upper millionths)')
    info=dict(N=N,primePowers=count,kMax=H,step="1/5",upperMillionths={})
    for degree, row in zip((2, 4), sums):
        values = []
        for k, b in enumerate(row):
            t = R(k, 5)
            value = R(b, S*S)+arch(R(15, 2), t)
            if degree == 4:
                value += arch(R(37, 2), t)
            values.append(value)
        peak = max(values)
        error = degree*tail()
        print(degree, values.index(peak), up(peak), up(error), up(peak+error))
        assert peak + error < R(19, 10)
        info['upperMillionths'][degree] = dict(k=values.index(peak), finiteGamma=up(peak), tail=up(error), total=up(peak+error))
    Path(__file__).with_suffix('.json').write_text(json.dumps(info,indent=2)+'\n',encoding='ascii')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    run()
