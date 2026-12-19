"""Exact interpolation bounds for the splitting field of X^3-X-1.

All comparisons use integers or Arb balls. See Variation.md for the analytic
proof and the definitions of the normalized coordinates.
"""
from bisect import bisect_left
from collections import defaultdict
from math import prod
from pathlib import Path
import json
from flint import arb, ctx

H = 4096
D = 768
Q = 4*D*D
S = Q*H*H
PREC = 10**25
BINS = 32
SETS = 64
COUNT = 313
HEIGHT_DIGITS = 1200
MULT = 4096
MASS = 2500          # in millionths, including the factor 1.001


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def up(a,b):
    """The ceiling of a/b for nonnegative integers."""
    require(a >= 0 and b > 0, "invalid rational bound")
    return (a+b-1)//b


def coord(z):
    return 9*D*D+4*z*z


def high_mass(brackets):
    """Bound 1.001 times the sum of gamma^-2 above H. Count standard twice."""
    ctx.prec = 192
    a = H//4
    s = arb(a)+arb(1)/2
    e = 6*(arb(2)**(1-s)+arb(2)**(2-s)/(s-2))
    require(e < arb(10)**-100, "Euler tail")
    B = (1/s+1/(s-1)+3*arb(23).log()/2-3*(2*arb.pi()).log()+
         3*s.digamma()+arb(0,e.upper()))
    inside = [(r,1+(f==2)) for l,r,f in brackets if 0 <= l and r <= H*D]
    low = sum(m*(D*D*PREC//((D*a)**2+r*r)) for r,m in inside)
    rem = B/(2*a)-arb(low)/PREC
    # Re 1/(a^2-(v+i*gamma)^2) >= .999/(a^2+gamma^2).
    bound = rem*1001/999*(1+(arb(a)/H)**2)
    require(0 < bound and bound*10**6 < MASS, "excess high mass")
    print("known low terms with multiplicity",sum(m for _,m in inside),
          "weighted high mass",bound.str(12),flush=True)


def selections(brackets, base):
    """Deterministically spread the later knots. No optimization is needed."""
    pool = [(a,b,f) for a,b,f in sorted(brackets)
            if a > 0 and coord(b)*100 <= 92*S and (f == 2 or b < D*80)]
    require(len(base)==COUNT and set(base)<=set(brackets), "unverified knot")
    p = [a+b for a,b,f in pool]
    require(p == sorted(p), "unordered pool")
    u = [a+b for a,b,f in base]
    for j in range(SETS):
        t = 2*j+1-SETS
        result = []
        for i,(a,b,f) in enumerate(base):
            if a < 120*D:
                result.append((a,b,f))
                continue
            gap = u[i]-u[i-1]
            if i+1 == len(u):
                val = u[i]+(gap*(t-SETS)*12)//(200*SETS)
            else:
                gap = min(gap,u[i+1]-u[i])
                val = u[i]+(gap*t*12)//(100*SETS)
            k = bisect_left(p,val)
            h = min(range(max(0,k-1),min(k+1,len(p))),
                    key=lambda z: abs(p[z]-val))
            result.append(pool[h])
        require(all(v[1]<w[0] for v,w in zip(result,result[1:])), "overlapping knots")
        yield result

def outward(b,k):
    """Upper bound for the nonnegative integer power (b/k)^MULT times PREC."""
    value = PREC
    x = up(PREC*b,k)
    n = MULT
    while n:
        if n%2:
            value = up(value*x,PREC)
        n //= 2
        if n:
            x = up(x*x,PREC)
    return value


def prepare(v):
    """Barycentric coefficients, inverse weights, and the full remainder."""
    lower = [coord(a) for a,b,f in v]
    upper = [coord(b) for a,b,f in v]
    require(min(lower)>9*D*D and max(upper)*100 <= 92*S, "node outside range")
    require(prod(x-Q for x in lower)>Q**COUNT*10**HEIGHT_DIGITS, "interpolation remainder")
    coefficients = []
    weights = []
    for i,(_,_,f) in enumerate(v):
        x,y = lower[i],upper[i]
        numerator = x**i*y**(COUNT-i-1)
        denominator = prod(x-t for t in upper[:i])*prod(t-y for t in lower[i+1:])
        stretch = outward((H*H+1)*x,H*H*(x-Q))
        coefficients.append(up(stretch*numerator,denominator))
        weights.append(up(PREC*y*4*x**3,
                          (1+(f==2))*Q*(4*x-9*Q)*(x-2*Q)**2))
    return v,lower,upper,coefficients,weights


def contribution(table,j,totals):
    """Upper bound for each coefficient with j/BINS <= t <= (j+1)/BINS."""
    v,lower,upper,coefficients,_ = table
    denom = 100*S*BINS
    d = [denom-99*a*j for a in lower]
    # Cancel the omitted factor before bounding the logarithmic derivative.
    ratios = [up(PREC*b*100*BINS,c) for b,c in zip(upper,d)]
    total = sum(ratios)
    product = PREC
    for c in d:
        product = up(product*c,denom)
    for i,key in enumerate(v):
        A = total-ratios[i]+up(PREC*MULT,H*H)
        P = up(product*denom,d[i])
        # The quotient term is a positive combination of normalized monomials.
        # Past k=12 the ratio is at most (13/12)*.92 < 1.
        best = A
        power = PREC
        for k in range(1,13):
            power = up(power*upper[i]*(j+1),S*BINS)
            value = up((A*(j+1)+PREC*k*BINS)*power,PREC*(j+1))
            best = max(best,value)
        totals[key] += up(coefficients[i]*P*best,PREC**2)


def verify(brackets,base):
    high_mass(brackets)
    tables = [prepare(v) for v in selections(brackets,base)]
    inverse = {key:w for v,_,_,_,weights in tables for key,w in zip(v,weights)}
    losses = []
    for j in range(BINS):
        totals = defaultdict(int)
        for table in tables:
            contribution(table,j,totals)
        leverage = sum(y*y*inverse[k] for k,y in totals.items())
        losses.append(up(MASS*(j+1)**3*leverage,
                         H**2*BINS**3*SETS**2*PREC**3))
    print(COUNT,"nodes per set,",SETS,"sets,",len(inverse),"distinct brackets")
    print("worst loss (millionths)",max(losses),"in bin",losses.index(max(losses)))
    require(max(losses) <= 800000,"insufficient margin")
    print("sign changes <=",COUNT-1,"outside-root budget",MULT)
    print("separate uniform height exponent",HEIGHT_DIGITS)


if __name__ == "__main__":
    from quartic_w import run
    base = list(map(tuple,json.loads(Path(__file__).with_name("knots.json").read_bytes())))
    verify(run(H,12,4096),base)
