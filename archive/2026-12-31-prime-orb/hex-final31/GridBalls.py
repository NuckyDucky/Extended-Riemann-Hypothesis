"""Finite enclosures for UnitGrid31. Run with python-flint 0.9.0, assertions on.
The observation balls contain actual Mellin readings via relative_error_bound.
This is an enclosure experiment using the spectral theorem, not an independent
numerical integration of the Mellin function.
"""
from flint import arb, acb, ctx
import json
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions")
ctx.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 640
pi, I = arb.pi(), acb(0,1)

def level(t):
    th = (-t / t.sinh()).acos()
    x = t.cosh() * th.sin()
    return 2 * (th + x) - pi, x

def root(n):
    target = 2 * pi * (n+1)
    lo, hi = arb(1), arb(8)
    assert level(lo)[0] < target < level(hi)[0]
    for _ in range(ctx.prec - 75):
        m = (lo+hi)/2
        y = level(m)[0]
        if y < target:
            lo = m
        elif y > target:
            hi = m
        else:
            raise ArithmeticError("ambiguous bisection")
    assert level(lo)[0] < target < level(hi)[0]
    t = lo.union(hi)
    z = acb(level(t)[1], t)
    assert z.real > 0 and z.imag > 0
    return z

roots = [root(n) for n in range(6)]
def disk(r):
    b = arb(0,r.abs_upper())
    return acb(b,b)

def observation(T,n,digits):
    assert T >= 100
    modes = [((-arb(1)/2 - 2*I*T)*u.log()).exp() for u in roots[:n+1]]
    gap = 2*(roots[n].arg()-roots[n+1].arg())
    assert gap > 0
    c = (100+3*(n+1))*abs(roots[n]).sqrt()
    err = abs(modes[-1])*c*(T+2)*(-gap*T).exp()
    f = sum(modes) + disk(err)
    if digits is not None:
        f += disk(abs(f)*arb(10)**(-digits))
    return f

def determinant(a):
    # Ordinary row elimination preserves cancellations that a permutation
    # expansion loses in interval arithmetic. Stop if a pivot could be zero.
    out = acb(1)
    for k in range(len(a)):
        p = a[k][k]
        if not abs(p) > 0: return None
        out *= p
        for i in range(k+1, len(a)):
            c = a[i][k]/p
            for j in range(k+1, len(a)):
                a[i][j] -= c*a[k][j]
    return out

def recover(n,N,digits):
    samples = [observation(N+k,n,digits) for k in range(2*n+2)]
    def H(r,k):
        if not r: return acb(1)
        return determinant([[samples[k+i+j] for i in range(r)] for j in range(r)])
    a,b,c,d = H(n+1,1),H(n+1,0),H(n,1),H(n,0)
    if not all(y is not None and abs(y) > 0 for y in (a,b,c,d)): return None
    response = (a/b)/(c/d)
    center = 2*I*(pi*(n+1)).log()
    rotated = response*center.exp()
    if not (rotated.real > 0 or abs(rotated.imag) > 0): return None
    observed = ((rotated.log()-center)/(-2*I)).exp()
    error = abs(observed-roots[n]).abs_upper()
    if not error.is_finite(): return None
    # Conservative powers of ten, rechecked against the ball.
    k = int((-error.log()/arb(10).log()).lower().floor().unique_fmpz())
    assert error < arb(10)**(-k)
    return k

def run():
    cases = [(0,100),(1,100),(1,200),(2,400),(3,600),(4,800)]
    results=[]
    for n,N in cases:
        exponents={str(p):recover(n,N,p) for p in (None,16,40,80,160,320,480)}
        results.append(dict(n=n,start=N,tags=2*n+2,
            upper_root_approx=[x.str(16,radius=False) for x in (roots[n].real,roots[n].imag)],
            abs_error_below_ten_to_minus=exponents))
    print(json.dumps(dict(dps=ctx.dps,rows=results),indent=2))

if __name__ == '__main__': run()
