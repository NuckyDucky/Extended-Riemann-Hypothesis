"""Dyadic prime-gap readings for the splitting field of X^3-X-1.

See ../PairGap.md. The small-stage computation also checks the
eight-term Laguerre identity against the finite prime moments.
"""
from math import comb
from flint import arb, arb_series, ctx
from finite_w import data, local, primes, stencil
from all_w import coefficients


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def lifted(a, j):
    return sum(comb(j,k)*(-9)**k*4**(j-k)*a[k] for k in range(j+1))/256**j


def score(a, n):
    """b[j] holds moment 2j. Every odd moment is zero."""
    b = [lifted(a,j) for j in range(n+1)]
    pair = [sum(comb(2*j,2*k)*b[k]*b[j-k] for k in range(j+1)) for j in range(n+1)]
    return sum((-1)**j*comb(n,j)*y for j,y in enumerate(pair))


def rotate(a):
    """Apply the recurrence to the linear moment functional."""
    rows = [[1],[1,arb(-9)/2]]
    while len(rows) < len(a):
        u,v = rows[-2],rows[-1]
        out = [arb(0) for _ in range(1+len(v))]
        for i,x in enumerate(v):
            out[i] += 2*x
            out[i+1] -= 9*x
        for i,x in enumerate(u):
            out[i] -= x
        rows.append(out)
    return [sum(x*y for x,y in zip(row,a)) for row in rows]


def filtered(M, j):
    """M[l] is the prime sum of e^(-2t) t^l/l! times the log weight."""
    paint = [4,24,49,29,-29,-49,-24,-4]
    return sum(c*sum(comb(j+k,l)*(-3)**l*M[l] for l in range(j+k+1))
               for k,c in enumerate(paint))/1944


def buckets(stop, length):
    out = [[arb(0) for _ in range(length)] for _ in range(stop+1)]
    for p in primes(2**stop):
        f,mult = local(p)
        h = p**f
        if h > 2**stop:
            continue
        r,k = h,f
        logp = arb(p).log()
        while r <= 2**stop:
            row = out[(r-1).bit_length()]
            t = k*logp
            weight = mult*logp/(r*r)
            for l in range(length):
                row[l] += weight
                weight = weight*t/(l+1)
            r *= h
            k += f
    return out


def run(stop=24):
    require(4 <= stop <= 24, "choose a final stage from 4 through 24")
    ctx.prec,ctx.cap = 320,2*stop+6
    full = stencil(coefficients(stop,96,260),stop+1)
    require(0 < full[0] and full[0] < arb(13)/25, "weight sum")
    print("a_0",full[0].str(18),flush=True)
    u,gamma = data(stop)
    M = [arb(0) for _ in range(stop+4)]
    maximum = arb(-1)
    last = None
    checks = 0
    print("n | norm cutoff | dyadic reading | infinite reading at n | change",flush=True)
    for n,row in enumerate(buckets(stop,len(M))):
        M = [x+y for x,y in zip(M,row)]
        prime = arb_series(M)(u)/(3-2*u)
        require(min(gamma.prec,prime.prec) >= stop+4,"insufficient precision")
        a = stencil(gamma-prime,stop+1)
        g = score(a,n)
        target = score(full,n)
        require(g.is_finite() and 0 < g and g < 1,"dyadic threshold")
        require(target.is_finite() and 0 < target and target < 1,"infinite threshold")
        for j,w in enumerate(rotate(stencil(prime,stop+1))[4:]):
            direct = filtered(M,j)
            require(direct.overlaps(-w) and (direct+w).abs_upper() < arb(10)**-48,
                    ("prime transform mismatch",n,j))
            checks += 1
        if g.upper() > maximum:
            maximum = g.upper()
        if last is not None:
            require(g < last, ("strict decrease",n))
        change = (g-last).str(8) if last is not None else "-"
        print(n,2**n,g.str(12),target.str(12),change,flush=True)
        last = g
    print("largest upper",maximum.str(14),"prime transform checks",checks)


if __name__ == "__main__":
    run()
