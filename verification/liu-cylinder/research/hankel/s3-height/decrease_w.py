"""Verify the interval inputs for a long run of strict decreases.

Only the first 25 readings enumerate primes. The proof and scale split
are in Decrease.md. Direct comparisons use Arb balls. All sums over
bracket pairs use integer lower bounds.
"""
from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import comb, isqrt

from flint import arb, ctx
from dyadic_gap import lifted, require
from finite_w import data, stencil


D = 768
H = 4096
P = 10**26

def xcoord(v):
    # floor P * v / (8 sqrt(v^2+9D^2/4)).
    return isqrt((P*v)**2//(16*(4*v*v+9*D*D)))

def nodes(brackets):
    points = []
    strip = 0
    for l,r,f in brackets:
        if not 0 < l < r <= H*D:
            continue
        a,b = 4*l*l+9*D*D,4*r*r+9*D*D
        m = 1+(f==2)
        w = P*m*(4*D*D)*(4*l*l)*(a-8*D*D)**2//(2*b*a**3)
        x,y = xcoord(l),xcoord(r)+1
        points.append((x,y,w))
        points.append((-y,-x,w))
        if r >= H*D//2: strip += (P*m*4*D*D+a-1)//a
    points.sort()
    return points,strip

def band(pos, A, B, W, N, lo, hi, den):
    bottom = isqrt(P*P*lo//(N*den))+1
    top = isqrt(P*P*hi//(N*den))
    s = 0
    for x,y,w in pos:
        i = bisect_left(A,y+bottom)
        j = bisect_right(B,x+top)
        if j > i:
            s += 2*w*(W[j]-W[i])
    return s


CUTS = (1,2,4,6,8,12,16,24,32,48,64,80,96,128,160,192,256)


def low_pairs(brackets):
    pos,strip = nodes(brackets)
    require(10000*strip < 18*P, "outer half mass")
    require(100*sum(t[2] for t in pos) > 51*P, "low mass lower bound")
    require(all(100*x >= 11*P or 100*y <= -11*P for x,y,_ in pos), "central gap")
    A = [x for x,y,w in pos]
    # The prefix maximum handles overlapping or nested root brackets.
    B = list(accumulate((y for x,y,w in pos),max))
    W = list(accumulate((w for x,y,w in pos),initial=0))
    # Round down once at N=4096. Each later doubling increases this power.
    unit = 32*4096
    weights = [(a,b,a*((unit-b)**4096*P//unit**4096))
               for a,b in zip(CUTS,CUTS[1:])]
    minima = [None,None]
    for k in range(12,67):
        N = 2**k
        # First use the single wide band where its lower bound suffices.
        if k in range(15,59):
            s = band(pos,A,B,W,N,1,3,2)
            numerator = s
            denominator = 10*N*P**2
            require(5*(unit-48)**4096 > unit**4096,"wide band factor")
        else:
            numerator = sum(c*band(pos,A,B,W,N,a,b,32) for a,b,c in weights)
            denominator = 32*N*P**3
        if k == 12:
            require(numerator*10**6 > denominator,"initial lower bound")
        if k <= 58:
            require(numerator*10**26 > 4*denominator,("small scale",k))
        else:
            require(numerator*10**30 > 64*denominator,("large scale",k))
        group = int(k>58)
        margin = numerator*10**32//denominator
        if minima[group] is None or margin < minima[group][0]:
            minima[group] = (margin,k)
    print("signed low nodes",len(pos),"floors x 10^32 with exponents",minima,flush=True)


def shifted_transform(n):
    """Exponential generating coefficients in v=t-n log 2."""
    u,_ = data(n)
    t = n*arb(2).log()
    v = (u*t).exp()/(3-2*u)
    table = []
    for _ in range(n+4):
        require(v.prec >= n+4,"power-series precision")
        a = stencil(v,n+1)
        table.append([lifted(a,j) for j in range(n+1)])
        v = v*u
    return table


def price(n):
    table = shifted_transform(n)
    r = [36*sum(abs(x) for x in col)/2**n for col in zip(*table)]
    b = [(arb(209)/400)/64**k for k in range(n+1)]
    return sum(comb(n,j)*comb(2*j,2*i)*(2*b[j-i]+r[j-i])*r[i]
               for j in range(n+1) for i in range(j+1))


def small_steps():
    ctx.cap = 220
    ctx.prec = 256
    costs = [price(n) for n in range(24,101)]
    for n in range(24,100):
        lower = (arb(51)/100)**2/2*(arb(11)/50)**2*(arb(15)/16)**n
        require(costs[n-24]+costs[n-23]+arb(10)**-25 < lower,("step",n))
    print("cutoff costs at 24,25,100",*(x.str(10) for x in (costs[0],costs[1],costs[-1])),
          flush=True)


def budgets():
    from fractions import Fraction as F
    from math import factorial
    L, U, Louter = F(13,25), F(1,400), F(18,10000)
    r = F(1,49*H**6)
    require((1<<66)*4*r == F(1,784), "phase scale")
    angle = F(1,1500)+F(32,15)*8*F(1,28)
    cosine = 1-angle**2/2
    require(F(784,783) < F(5,4)*cosine, "angle bound")
    require((1-4*r-F(1,32)) > F(19,20)*(1+4*r)**2, "outer decay rate")
    require(64*F(19,20)-F(1,784) > 60, "large horizontal gap")
    require((F(1,16)+4*r)/20**20 < F(7,10**28), "outer pair")
    require(sum(F(3**i, factorial(i)) for i in range(11)) > 20, "exp(3) lower")
    gap = (F(9,H**2+9)-F(9,4*H**2))/16
    require(gap**2*2**58 > 64,"outer separation")
    outer = (2*L*U+U*U)*F(7,10**28)
    early = outer+F(5,4)*(2*L*U+4*U*U)*r
    late = outer+F(5,4)*(Louter*U+U*U)*r
    require(early < F(2,10**26),"early high contribution")
    require(late < F(61,10**30),"late high contribution")

    def tail(n):
        # n rounded down to a multiple of 5 only in the decaying factor.
        return 4*(F(7*n,6)+F(25,9))*F(1,8)**(n//5)*F(77,64)**n

    require(F(26,25)*F(2,3)*F(77,64) < 1,"cost ratio")
    require(2*(2*F(209,400)+F(1,250))*tail(100) < F(1,10**7), "middle cutoff")
    require(2*(2*F(209,400)+F(1,250))*tail(4096) < F(1,10**300),
            "late cutoff")
    print("exact phase, high mass and cutoff budgets passed",flush=True)


def verify(brackets):
    from variation_w import high_mass
    require(all(0 < l < r and (r <= H*D or l >= H*D) and f in (0,1,2)
                for l,r,f in brackets), "unclassified or straddling bracket")
    require(sum(1+(f==2) for l,r,f in brackets if r <= H*D) == 27566,
            "unexpected low count")
    high_mass(brackets)
    budgets()
    low_pairs(brackets)
    small_steps()
    print("strict decreases for 24 <= n <= 2^66",flush=True)


if __name__ == "__main__":
    from dyadic_gap import run as direct
    from quartic_w import run as count
    direct()
    verify(count(H,12,4096))
