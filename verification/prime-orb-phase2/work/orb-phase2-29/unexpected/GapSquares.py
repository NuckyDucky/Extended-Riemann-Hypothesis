"""Exact rational spot checks for GapSquares.md. No prime or zero data."""
from fractions import Fraction as Q
from math import ceil, prod, factorial, log, exp, sqrt

def arctan(x, n):
    return sum((-1)**i * x**(2*i+1)/(2*i+1) for i in range(n))

def inv_period(n):
    # Machin series, absolute pi error <= 20/(5**(2*n+1)).
    p = 16*arctan(Q(1,5),n)-4*arctan(Q(1,239),n)
    return 5/p

def weight(n, t, d):
    u = 2*prod(Q(2*i,2*i+1) for i in range(1,n+1))
    v = u
    for i in range(1,d+1):
        u *= Q(-t*t,2*i*(2*n+2*i+1))
        v += u
    return max(v,0)

def coeffs(n):
    return [inv_period(n+4)*weight(n,10*k,2*ceil(Q(7*n,10)))*(1 if k == 0 else 2)
            for k in range((7*n)//100+1)]

def test(n, items, weights):
    # Each item is the squared site and total mass of its +/- orbit.
    moments = [sum(s**j*w for s,w in items) for j in range(n+1)]
    J = (n+7)//8
    F = [factorial(2*i) for i in range(n+1)]
    G, choose = 0, 1
    for i in range(n+1):
        G += choose*sum((F[i]//(F[j]*F[i-j]))*moments[j]*moments[i-j] for j in range(i+1))
        choose = -choose*(n-i)//(i+1)
    H = sum(w*sum((-100*k*k)**j*moments[j]/F[j] for j in range(J+1))**2
            for k,w in enumerate(weights))
    rel = abs(G-H) / Q(15,16)**n
    assert H >= 0 and rel < 1
    return float(G),float(H),float(rel)

if __name__ == "__main__":
    print("n, sites, squares, full, A, abs difference / scale^n")
    for n in (20, 80, 160, 320):
        weights = coeffs(n)
        assert all(w>0 for w in weights)
        for typ,items in (
            ("real", [(Q(1,64),Q(1,2)), (Q(1,100),Q(1,2))]),
            ("nonreal", [(Q(1,64),Q(1,2)), (-Q(1,512),Q(1,2))]),
            ("signed", [(Q(1,64),Q(1)), (Q(1,100),Q(-1))])):
            print(n, typ, len(weights), *test(n,items,weights))
    print("Floating point diagnostic for bases vs",15/16)
    for c,D in ((.15*log(2),sqrt(5)/16),(.25*log(2),sqrt(13)/16)):
        print("perturbation",exp((D+.045)**2-c),exp(4*D*D-2*c))
    print("contour",1.16*exp(-.217))
    print("alias",sqrt((1-.378**2+.09**2)**2+(.18*.879)**2))
