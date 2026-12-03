"""Sample the unit Mellin log-determinant directly; subtract spire modes afterwards.

Python standard library only. Run with --rate 112 and --rate 128 to compare meshes.
Each JSON row stores the measured and predicted complex traces, in units of the
target mode at T=100, plus the relative complex discrepancy and its magnitude.
"""
import argparse
import cmath
from decimal import Decimal as D, getcontext
import json
import math
from pathlib import Path

getcontext().prec = 165
one, two = D(1), D(2)


def atan_series(x):
    term = total = x
    for n in range(1, 700):
        term *= -x*x
        updated = total + term/(2*n+1)
        if updated == total:
            return updated
        total = updated
    raise ArithmeticError("arctangent did not converge")


pi = 16*atan_series(one/5) - 4*atan_series(one/239)


def cis(angle):
    x = angle % (2*pi)
    if x > pi:
        x -= 2*pi
    if x < -pi:
        x += 2*pi
    c, s = one, x
    tc, ts = c, s
    for n in range(1, 200):
        tc *= -x*x/(2*n*(2*n-1))
        ts *= -x*x/(2*n*(2*n+1))
        v = c+tc, s+ts
        if v == (c, s):
            return v
        c, s = v
    raise ArithmeticError("sine and cosine did not converge")


def mul(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c


def div(z,w):
    a,b = z
    c,d = w
    den = c*c+d*d
    return (a*c+b*d)/den, (b*c-a*d)/den


def sub(z,w):
    return z[0]-w[0], z[1]-w[1]


def size(z):
    return (z[0]*z[0]+z[1]*z[1]).sqrt()


def upper_root(rank):
    sign = (-1)**rank
    x = pi*rank-D(".45")
    y = (2*x).ln()
    for _ in range(12):
        c,s = cis(x)
        ey = y.exp()
        ch,sh = (ey+1/ey)/2, (ey-1/ey)/2
        f = x-sign*c*ch, y+sign*s*sh
        der = one+sign*s*ch, sign*c*sh
        x,y = sub((x,y), div(f,der))
        if size(f) < D("1e-145"):
            return x,y
    raise ArithmeticError(f"Newton failed at rank {rank}")


def polar(z):
    x,y = z
    # Half-angle formula converges fast even for roots close to the real axis.
    return size(z).ln(), 2*atan_series(y/(size(z)+x))


def mode(log_modulus, argument, height):
    radius = (-log_modulus/2 + 2*height*argument).exp()
    c,s = cis(-argument/2-2*height*log_modulus)
    return radius*c,radius*s


def grid(rate):
    start, stop = -280, 6
    h = one/rate
    x, step = D(start).exp(), h.exp()
    w, wstep = 2*(-D(start)/2).exp(), (-h/2).exp()
    weights = []
    for _ in range((stop-start)*rate+1):
        e = (-2*x).exp()
        a = 4*x*x*e/(1+e)**2
        lg = (one+a).ln() if a >= D("1e-55") else a*(one-a/2+a*a/3)
        weights.append(h*w*lg)
        x *= step
        w *= wstep
    weights[0] /= 2
    weights[-1] /= 2
    return start,h,weights


def integral(T, quadrature):
    start,h,weights = quadrature
    ca,sa = cis(-2*T*h)
    c,s = cis(-2*T*start)
    re,im = D(0),D(0)
    for w in weights:
        re += w*c
        im += w*s
        c,s = c*ca-s*sa, s*ca+c*sa
    ey = (pi*T).exp()
    sine = (ey+1/ey)/(2*two.sqrt()), (ey-1/ey)/(2*two.sqrt())
    return mul(mul((one/(4*pi),T/pi),sine),(re,im))


def run(rate):
    roots = [upper_root(i) for i in range(1,5)]
    parameters = [polar(z) for z in roots]
    period = pi/parameters[0][0]
    base = [mode(*p,D(100)) for p in parameters]
    sampled = [[] for _ in roots]
    quadrature = grid(rate)
    for k in range(65):
        T = 100+period*k/64
        reading = integral(T,quadrature)
        for ix,param in enumerate(parameters):
            predicted = mode(*param,T)
            delta = sub(reading,predicted)
            err = div(delta,predicted)
            sampled[ix].append([*map(float,div(reading,base[ix])),
                                *map(float,div(predicted,base[ix])),
                                float(err[0]),float(err[1]),float(size(err))])
            reading = delta
    checks = []
    for root,rows in zip(roots,sampled):
        zs = [complex(*row[:2]) for row in rows]
        # The phase unwrap uses only successive measured values. Constant plotting
        # normalization cancels in every quotient. Target root never enters this fit.
        turns = sum(cmath.phase(b/a) for a,b in zip(zs,zs[1:]))
        ln_mod = -turns/(2*float(period))
        arg = math.log(abs(zs[-1]/zs[0]))/(2*float(period))
        recovered = cmath.exp(ln_mod+1j*arg)
        checks.append(dict(root=list(map(float,root)),fromResidual=[recovered.real,recovered.imag],
                           maxRelative=max(row[-1] for row in rows),maxPhaseStep=max(
                               abs(cmath.phase(b/a)) for a,b in zip(zs,zs[1:]))))
    result = dict(rate=rate,period=float(period),roots=checks,rows=sampled)
    path = Path(__file__).with_name(f"samples-{rate}.json")
    path.write_text(json.dumps(result,separators=(",",":")),encoding="utf-8")
    for rank,check in enumerate(checks,1):
        print(rank,check)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--rate",type=int,default=128)
    run(parser.parse_args().rate)
