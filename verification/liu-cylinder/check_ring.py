"""Independent Hamilton and finite prime checks. Requires mpmath.

The finite prime example uses a broad illustrative Gaussian. The asymptotic
mesh and its rate are the subject of the Lean statements, not this sample.
"""
from math import isqrt, prod

from check_spire import add, diff, expq, i, j, mp, mul, norm, scale, y_circle


def ring(y, angle):
    r = mp.findroot(lambda r: y_circle(r) - y, mp.mpf("0.793"))
    a = r * mp.cot(r)
    radius = mp.sqrt(r*r - a*a)
    b, c = radius*mp.cos(angle), radius*mp.sin(angle)
    return scale(1/y, (a, a, b, c)), scale(1/y, (a, -a, c, -b))


def residual(lift, p, q):
    return max(norm(diff(p, expq(mul(lift, q)))),
               norm(diff(q, expq(mul(scale(-1, lift), p)))))


def signed(lift, p, q):
    # Apply a finite j probe to the unprojected pair, then difference log lengths.
    def read(l):
        return (mp.log(norm(expq(mul(scale(-1, l), p)))),
                -mp.log(norm(expq(mul(l, q)))))
    return diff(read(add(lift, j)), read(lift))


def check():
    mp.dps = 100
    x = mp.mpf("0.00000004749479070945369")
    y = mp.mpf("0.509892982511772")
    theta = mp.sqrt(2)/4
    Y = mp.sqrt(y*y+x*x)
    H = 2*mp.pi/(160*mp.log1p((x/y)**2))
    eps = mp.mpf("1e-78")
    worst = mp.zero
    for degrees in (0, 37, 90, 163, 215, 270):
        a = mp.radians(degrees)
        L = (mp.zero, y, x*mp.cos(a), x*mp.sin(a))
        u = add(scale(Y, i), L)
        inv = scale(1/norm(u)**2, (u[0], -u[1], -u[2], -u[3]))
        measured = 2*mp.pi/mp.log((norm(L)/y)**320)
        assert abs(measured/H-1) < eps
        for k in range(8):
            p, q = ring(Y, k*mp.pi/4)
            p, q = (mul(mul(u, z), inv) for z in (p, q))
            worst = max(worst, residual(L, p, q))
    assert worst < eps
    print("Fixed-reference H and selected x for delta=10^-7")
    print(mp.nstr(H, 24), mp.nstr(y*mp.sqrt(mp.expm1(2*mp.pi/(160*10**13))), 18))
    print("Vertical threshold delta for the archived H",
          mp.nstr(1/(3+mp.sqrt(9+H**2/10**12)), 16))
    print("Worst one-step residual over 48 tilted fixed states", mp.nstr(worst, 6))

    # Polynomial selector for the discriminant -23 example.
    primes = [p for p in range(29, 300) if all(p % d for d in range(2, isqrt(p)+1))]
    D = prod(t*t+23 for t in range(300))
    split = [D % p == 0 for p in primes]
    assert split == [pow(-23, (p-1)//2, p) == 1 for p in primes]
    weights = [(p-1)*mp.log(p)/p**2 * mp.exp(-mp.log(mp.mpf(p)/100)**2/2)
               / mp.sqrt(2*mp.pi) for p in primes]
    A = mp.fsum(weights)
    S = mp.fsum(w for w, flag in zip(weights, split) if flag)
    N = A-S
    lift = scale(y, i)
    worst = mp.zero
    for degrees in (0, 37, 90, 163):
        t = mp.radians(degrees)
        for offset in (mp.pi/2, mp.pi, mp.acos(1-theta)):
            u, v = [signed(lift, *ring(y, a)) for a in (t, t+offset)]
            z = (mp.zero, mp.zero)
            for flag, weight in zip(split, weights):
                z = add(z, scale(weight, v if flag else u))
            chord = norm(diff(u, v))**2
            loss = (A**2*norm(u)**2-norm(z)**2)/chord
            anchored = ((A+2)**2*norm(u)**2-norm(add(z, scale(2, u)))**2)/chord
            projection = mp.fsum(a*b for a, b in zip(z, diff(u, v)))/chord
            worst = max(worst, abs(loss-N*S), abs(anchored-(N+2)*S), abs(A/2-projection-S))
            if offset == mp.acos(1-theta):
                channel = mp.fsum(a*b for a, b in zip(z, u))/norm(u)**2
                worst = max(worst, abs(channel - (A-theta*S)))
    assert worst < eps
    print("Primes, split, worst error over twelve label pairs",
          len(primes), sum(split), mp.nstr(worst, 6))


if __name__ == "__main__":
    check()
