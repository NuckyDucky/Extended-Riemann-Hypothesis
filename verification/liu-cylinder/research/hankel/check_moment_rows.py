"""Finite check of the four-coordinate formula against Liu's smooth weight.

Python 3.10+, standard library. Decimal comparisons are diagnostics.
For the direct weight comparison only, retain tents with full support inside
the integration range. The overlapping rows use every prime that can contribute.
"""

from decimal import Decimal as D, localcontext
from math import isqrt

ONE = D(1)
POWERS = (0, 2, 3, 4)


def split(n):
    prime = bytearray([1]) * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if prime[p]:
            prime[p*p:n+1:p] = bytes((n - p*p) // p + 1)
    # Principal form. Both signs of y give the same set after x -> -x.
    seen = set()
    for y in range(isqrt(4*n//23) + 1):
        for a in range(y % 2, isqrt(4*n-23*y*y) + 1, 2):
            p = (a*a+23*y*y)//4
            if p > 23 and prime[p]:
                seen.add(p)
    return sorted(seen)


def weight(y):
    if y <= 1:
        return ((y/4 - D(4)/3)*y + 3)*y
    return 4 - (y.ln() + D(25)/12)/y


def powers_integral(a, b, k):
    """Integral of Y^(k-1) over [a,b]."""
    if k == 0:
        return (b/a).ln()
    return (b**k - a**k)/k


def moments(row, x, y, r, b=0):
    """Store unaveraged coordinates. Scale each prime piece as a line."""
    raw = [D(0)] * 4
    if y <= x:
        return raw
    for p, lp in row:
        if p*r >= y or p <= r*x:
            continue
        for a, e, u, v in ((p*r, p, ONE/p, -r), (p, p/r, -r/p, ONE)):
            l, h = max(a, x), min(e, y)
            if l < h:
                for j, k in enumerate(POWERS):
                    raw[j] += lp * (u*powers_integral(l,h,1-k) +
                                    v*powers_integral(l,h,-k))
    return [x**k*(raw[j] - b*powers_integral(x,y,1-k))/x.sqrt()
            for j, k in enumerate(POWERS)]


def project(q, x, X, past):
    d = X/x
    value = q[0] if past else d**2*(6*q[1] - 8*d*q[2] + 3*d**2*q[3])
    return value/d.sqrt()


def antiderivative(z):
    """Integral of the density from zero to z."""
    return z*(6-4*z+z*z) if z <= 1 else 4-1/z


def mass(x, y):
    return [x**k * powers_integral(x,y,1-k) / x.sqrt() for k in POWERS]


def subtract(q, x, y, b):
    return [Y-b*X for Y,X in zip(q, mass(x,y))]


def minimax(cells, indices):
    """Compare the extremal pair, the feasible interval and the endpoint fit."""
    P = []
    Y, X = [D(0)]*4, [D(0)]*4
    for m,(x,y,q) in enumerate(cells):
        for k,u in enumerate(mass(x,y)):
            X[k] += u
            Y[k] += q[k]
            if k in indices:
                P.append((X[k],Y[k],m+1,POWERS[k]))
    opt,i,j = max((abs(w*v-z*u)/(w+u),i,j)
                  for i,(w,z,_,_) in enumerate(P)
                  for j,(u,v,_,_) in enumerate(P))
    xi,yi,ni,ki = P[i]
    xj,yj,nj,kj = P[j]
    slope = (yi+yj)/(xi+xj)
    lo = max((y-opt)/x for x,y,_,_ in P)
    hi = min((y+opt)/x for x,y,_,_ in P)
    cost = lambda b: max(abs(y-b*x) for x,y,_,_ in P)
    endpoint = Y[0]/X[0]
    tol = D('1e-44')
    assert abs(lo-hi) < tol and abs(slope-lo) < tol
    assert abs(cost(slope)-opt) < tol
    assert opt-tol <= cost(endpoint) <= 2*opt+tol
    return opt,cost(endpoint),slope,endpoint,(ni,ki),(nj,kj)


def overlap(s, r):
    """Complete cells including primes with only partial support in a row."""
    m = 4
    row = [(D(p),D(p).ln()) for p in split(int((8*m)**s/r))]
    cells = [(D(k**s),D((k+1)**s)) for k in range(m,8*m)]
    stored = [(x,y,moments(row,x,y,r)) for x,y in cells]
    for indices in ([0],[0,1],[0,1,2],[0,1,2,3]):
        a = minimax(stored[:3*m],indices)
        b = minimax(stored[m:],indices)
        # At the two fitted slopes, shared real area differs by at most 3 budgets.
        mu = sum(mass(x,y)[0] for x,y in cells[m:3*m])
        assert abs(a[2]-b[2])*mu <= 2*a[0]+b[0]+D('1e-44')
        for start,res in ((m,a),(2*m,b)):
            best,anch,_,_,i,j = res
            print(f'M={start}, axes={len(indices)}, best={best:.12g}, '
                  f'endpoint={anch:.12g}, pair (prefix length,k)={i},{j}')


def truncate(q, n):
    """Replace missing coordinates by the prescribed endpoint expansions."""
    if n == 1:
        return [q[0]]*4
    if n == 2:
        return q[:2] + [(3*q[1]-q[0])/2, 2*q[1]-q[0]]
    if n == 3:
        return q[:3] + [(q[0]-6*q[1]+8*q[2])/3]
    return q


def check(s, first, end, points, r):
    L, R = first**s, end**s
    row = [(D(p),D(p).ln()) for p in split(int(r*R)) if r*p >= L]
    assert row and all(L <= p*r and p/r <= R for p,_ in row)
    cells = [(D(m**s),D((m+1)**s)) for m in range(first,end)]
    stored = [(x,y,moments(row,x,y,r)) for x,y in cells]
    for b in (D(0), -r.ln()*(1-r)/6):
        gap = worst = D(0)
        for X in map(D, points):
            exact = X.sqrt()*sum(lp/p*(weight(X/(r*p)) -
                      (1+r)*weight(X/p) + r*weight(X*r/p)) for p,lp in row)
            exact -= b*X.sqrt()*(antiderivative(X/L)-antiderivative(X/R))
            estimate = corrected = D(0)
            for x,y,raw in stored:
                q = subtract(raw,x,y,b)
                val = project(q, x, X, x < X)
                estimate += val
                if X <= x:
                    d, h = X/x, (y/x).ln()
                    area = raw[0] + abs(b)*mass(x,y)[0]
                    for n in range(1,4):
                        delta = abs(val - project(truncate(q,n), x, X, False))
                        assert delta <= 68*d*d/d.sqrt()*h**n*area + D('1e-48')
                if x < X < y:
                    left = moments(row,x,X,r,b)
                    right = moments(row,X,y,r,b)
                    both = project(left,x,X,True) + project(right,X,X,False)
                    # Control the signed integral by the raw and centering masses.
                    h = (y/x).ln()
                    envelope = (raw[0]+abs(b)*mass(x,y)[0])/(X/x).sqrt()
                    assert abs(val-both) <= min(1,4*h**3)*envelope + D('1e-48')
                    if b == 0:
                        assert val >= both - D('1e-48')
                    val = both
                corrected += val
            assert abs(corrected-exact) < D('1e-47'), (X,corrected,exact)
            gap = max(gap,abs(estimate-exact))
            worst = max(worst,abs(corrected-exact))
        print(f's={s}, b={b:.6g}, primes={len(row)}, cells={len(cells)}, '
              f'queries={len(points)}, max after splitting={worst:.3E}, '
              f'max before splitting={gap:.8g}')


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec = 68
        r = D(15)/16
        overlap(3,r)
        check(3, 3, 32, [25, 59, 64, 101, 4096, 13970, 32768, 35000], r)
        check(6, 2, 6, [64, 101, 729, 1369, 2223, 4096, 45000], r)
        check(12, 1, 3, [1, 101, 4096, 12539, 531441], r)
