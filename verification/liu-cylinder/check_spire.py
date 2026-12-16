"""Independent check with a Taylor series in the Hamilton algebra. Requires mpmath."""
from mpmath import mp

mp.dps = 100
one = (mp.one, 0, 0, 0)
i, j, k = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)


def scale(s, x):
    return tuple(s * a for a in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def diff(x, y):
    return add(x, scale(-1, y))


def norm(x):
    return mp.sqrt(sum(a*a for a in x))


def mul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def expq(x):
    # Independent of the sine and cosine formula used in the construction.
    t = s = one
    for n in range(1, 256):
        t = scale(mp.one/n, mul(t, x))
        s = add(s, t)
        if norm(t) < mp.eps / 32:
            return s
    raise ArithmeticError("Taylor cutoff exceeded")


def step(y, p, q):
    return expq(mul(scale(y, i), q)), expq(mul(scale(-y, i), p))


def twice(y, p):
    return expq(mul(scale(y, i), expq(mul(scale(-y, i), p))))


def y_planar(u):
    return u / mp.cos(u) * mp.exp(-u * mp.tan(u))


def y_circle(r):
    return r / mp.sin(r) * mp.exp(-r * mp.cot(r))


def check():
    d = mp.findroot(lambda u: u - mp.cos(u), (mp.mpf('0.73'), mp.mpf('0.75')))
    y = y_planar(d)
    r = mp.findroot(lambda t: y_circle(t) - y, (mp.pi/4, mp.mpf('0.81')))
    a = r * mp.cot(r)
    radius = mp.sqrt(r*r - a*a)
    err = radial_error = signed_error = 0
    for m in range(16):
        b, c = radius * mp.cospi(mp.mpf(m)/8), radius * mp.sinpi(mp.mpf(m)/8)
        p = scale(1/y, (a, a, b, c))
        q = scale(1/y, (a, -a, c, -b))
        u, v = step(y, p, q)
        err = max(err, norm(diff(u, p)), norm(diff(v, q)))
        # Observe both flattened states. This can recover the radius only.
        p0, q0 = p[:2] + (0, 0), q[:2] + (0, 0)
        u0, v0 = step(y, p0, q0)
        for old, new in ((p0, u0), (q0, v0)):
            radial_error = max(radial_error, abs(mp.sqrt(norm(new)**2 - norm(old)**2) - radius/y))
        # Replay each finite probe from exactly the same full pair.
        for t in (mp.mpf('-0.5'), mp.mpf('0.001'), mp.one):
            L = add(scale(y, i), scale(t, j))
            du = mp.log(norm(expq(mul(L, q))) / norm(u)) / t
            dv = mp.log(norm(expq(mul(scale(-1, L), p))) / norm(v)) / t
            found_p = (p[0], p[0], dv, -du)
            found_q = (p[0], -p[0], -du, -dv)
            signed_error = max(signed_error, norm(diff(found_p, p)), norm(diff(found_q, q)))
    assert err < mp.mpf('1e-90')
    assert max(radial_error, signed_error) < mp.mpf('1e-90')
    print("Worst radius error and worst signed recovery error (16 directions, 3 probes)")
    print(*(mp.nstr(t, 10) for t in (radial_error, signed_error)))
    print("Dottie angle, Y, r, Re P, transverse radius, max residual over 16 directions")
    print(*(mp.nstr(t, 24) for t in (d, y, r, a/y, radius/y, err)))
    print("angle, Y, planar gain, transverse gain, max vector error")
    for u in (mp.mpf('0.65'), d, mp.pi/4, mp.mpf('0.82')):
        y = y_planar(u)
        p = scale(mp.exp(u*mp.tan(u)), (mp.cos(u), mp.sin(u), 0, 0))
        h = mp.mpf('1e-26')
        gp, gt = (u/mp.cos(u))**2, mp.tan(u)**2
        err = 0
        for w, g in ((one, gp), (i, gp), (j, gt), (k, gt)):
            slope = scale(1/(2*h), diff(twice(y, add(p, scale(h, w))),
                                       twice(y, diff(p, scale(h, w)))))
            err = max(err, norm(diff(slope, scale(g, w))))
        assert err < mp.mpf('1e-48')
        print(*(mp.nstr(t, 21) for t in (u, y, gp, gt, err)))


if __name__ == "__main__":
    check()
