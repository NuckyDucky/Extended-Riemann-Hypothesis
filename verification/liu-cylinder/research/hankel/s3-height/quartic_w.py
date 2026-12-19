"""Finite checks for the S3 field, using interval signs and prime-power sums.

Run in this directory with python-flint 0.9.0. All certificate comparisons
use Arb enclosures or integers. No lists of zeros are read.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from math import lcm

from flint import acb, arb, ctx
from all_w import eta_coefficients
from finite_w import local, primes


def kernel_nodes(factor, height, q, bits):
    """Symmetric logarithmic trapezoid. Step h=2*pi*q/m."""
    ctx.prec = bits
    pi = arb.pi()
    # The alias denominator is exp(pi/h)-1 = exp(m/(2*q))-1.
    b = (height+1)*(4 if factor == 2 else 2)
    m = 1 << (q*(b+96)).bit_length()
    h = 2*pi*q/m
    # All factors include the full Mellin normalization.
    p, a, k = [(2, arb(3)/4,600), (2, arb(1)/30,600), (1,arb(1)/2,6)][factor]
    alias = 40000*(arb(height)/2).exp()/(arb(m)/(2*q)).expm1()
    eta = eta_coefficients(2*b+200) if factor == 2 else []
    data = [arb(0)]*m
    err = alias
    threshold = b//2+48
    n = 0
    while True:
        u = h*n
        E = (u*p).exp()
        if a*E > threshold:
            break
        # Choose J with a conservative bound for the first omitted term.
        cap = threshold/(a*E)
        if p == 2:
            cap = cap.sqrt()
        J = int(cap.upper().ceil().unique_fmpz())
        if not a*(J+1)**p*E > threshold:
            raise ArithmeticError("invalid truncation index")
        if factor == 0:
            r = pi*E
            g = arb(0)
            for j in range(1,J+1):
                v = r*(j*j)
                g += (4*v*v-6*v)*(-v).exp()
            value = 2*(u/2).exp()*g
        elif factor == 1:
            r = -pi*E/23
            g = arb(0)
            for j in range(1,J+1):
                ch = pow(j,11,23)
                if ch:
                    g += (j if ch == 1 else -j)*(r*(j*j)).exp()
            value = 2*(3*u/2).exp()*g
        else:
            if J > 2*b+200:
                raise ArithmeticError("eta coefficients exhausted")
            r = -2*pi*E/arb(23).sqrt()
            g = arb(0)
            base = r.exp()
            powers = {0:arb(1),1:base}
            previous = 0
            for j,c in reversed(eta[:bisect_right(eta,(J,J+1))]):
                if previous:
                    gap = previous-j
                    if gap not in powers:
                        powers[gap] = base**gap
                    g *= powers[gap]
                g += c
                previous = j
            # The first eta term is q with coefficient one.
            if previous != 1:
                raise ArithmeticError("eta expansion failed")
            value = (u/2).exp()*g*base
        if 2*n >= m:
            raise ArithmeticError("increase transform length")
        data[n] = h*value
        if n:
            data[m-n] = data[n]
        n += 1
    # Last saved sample is n-1. Include the first omitted sample
    # explicitly before using the integral bound on the rest.
    err += h*(2*n-1)*k*arb(-threshold).exp()
    err += 2*k*(-a*E).exp()*(h+1/(p*a*E))
    return data, err.upper(), n


def sample_off_grid(data,n,q,num,den):
    """One extra real part. Restart powers at multiples of 32 to control widths."""
    phase = (arb(2)*q*num)/(den*len(data))
    z = acb(phase).exp_pi_i()
    y = data[0]
    for lo in range(1,n,32):
        v = acb(phase*lo).exp_pi_i()
        for j in range(lo,min(lo+32,n)):
            y += 2*data[j]*v.real
            v *= z
    return y


# These interior samples witness short excursions between equal signs.
# All values and signs are recomputed.
EXTRA = {0: [], 1: [(1814,9,64)], 2: [(315,282,768), (924,31,768), (1849,362,768),
                                     (1944,425,768), (2028,286,768),
                                     (2076,548,768), (2258,151,768), (2464,614,768),
                                     (2509,475,768), (2640,474,768), (2947,85,768),
                                     (2971,362,768), (3079,213,768)]}


def signs(factor, height, q, bits):
    """Retain consecutive opposite signs, each enclosing a distinct root."""
    data, e, n = kernel_nodes(factor, height, q, bits)
    if not (e.is_finite() and e > 0):
        raise ArithmeticError('invalid analytic error bound')
    if 2*q*height >= len(data):
        raise ArithmeticError("insufficient mesh range")
    values = acb.dft(data)
    # Express all endpoints in a single finer denominator.
    fine = lcm(q,768)
    samples = [(fine//q*j,values[j].real) for j in range(q*height+1)]
    for t,a,b in EXTRA[factor]:
        if t+1 <= height:
            num, rem = divmod((t*b+a)*fine,b)
            if rem:
                raise ValueError("extra abscissa not on the fine grid")
            # Recheck the same trigonometric polynomial at a regular point.
            left = (num*q)//fine
            adjacent = sample_off_grid(data,n,q,left,q)
            if not adjacent.overlaps(values[left].real):
                raise ArithmeticError("trigonometric evaluation disagrees with DFT")
            if num*q % fine:
                samples.append((num,sample_off_grid(data,n,q,num,fine)))
    brackets = []
    previous = None
    undecided = 0
    for j,x in sorted(samples,key=lambda row:row[0]):
        s = 1 if x > e else (-1 if x < -e else 0)
        if j == 0 and not s:
            raise ArithmeticError("center not separated from zero")
        if s == 0:
            undecided += 1
        else:
            if previous and previous[1] != s:
                brackets.append((previous[0],j))
            previous = (j,s)
    print("factor",factor,"DFT",len(data),"positive nodes",n-1,"error",e.str(8),
          "unresolved",undecided,"positive brackets",len(brackets),flush=True)
    return [(-r,-l) for l,r in reversed(brackets)]+brackets


def traces(p, j):
    """Traces on inertia invariants in the trivial, sign and standard factors."""
    if p == 23:
        return (1,0,1)
    f, _ = local(p)
    if j % f == 0:
        return (1,1,2)
    return (1,-1,0) if f == 2 else (1,1,-1)


def right_edge(t):
    s = acb(arb(3)/2,t)
    pi = arb.pi()

    def arch(z):
        return (1/z+1/(z-1)+((z/2).digamma()-pi.log())/2,
                ((23/pi).log()+((z+1)/2).digamma())/2,
                (arb(23).sqrt()/(2*pi)).log()+z.digamma())

    return [(u-v/2).real for u,v in zip(arch(s),arch(s+1))]


def prime_readings(T, cutoff):
    """D_f(t) at integers t, with a dyadic Chebyshev bound for the tail."""
    ctx.prec = 128
    a = [right_edge(t) for t in range(T+1)]
    stop = 16*cutoff
    after = [arb(0) for _ in range(3)]
    for p in primes(stop):
        logp = arb(p).log()
        n, j = p, 1
        while n <= stop:
            v = arb(n)
            w = logp*(1-1/(2*v))/(v*v.sqrt())
            angle = j*logp
            tr = traces(p,j)
            if n <= cutoff:
                for t in range(T+1):
                    y = w*(angle*t).cos()
                    for f in range(3):
                        a[t][f] -= tr[f]*y
            else:
                for f in range(3):
                    after[f] += abs(tr[f])*w
            n *= p
            j += 1
    tail = arb(4).log()/(arb(stop).sqrt()*(1-1/arb(2).sqrt()))
    bounds = [(a_f+(2 if f==2 else 1)*tail).upper() for f,a_f in enumerate(after)]
    print("prime tails",*(v.str(8) for v in bounds),flush=True)
    return [[x+arb(0,bounds[f]) for f,x in enumerate(row)] for row in a]


def deficits(D, brackets, q, radius=16):
    starts = [l for l,r in brackets]
    worst = arb(-1000000)
    limiting = None
    for t, upper in enumerate(D):
        lo = bisect_left(starts,(t-radius)*q)
        hi = bisect_right(starts,(t+radius)*q)
        for l,r in brackets[lo:hi]:
            y = (arb(max(abs(q*t-l),abs(q*t-r)))/q)**2
            upper -= 3/((1+y)*(4+y))
        if not upper.is_finite():
            raise ArithmeticError(('nonfinite residual',t))
        if upper < 0:
            raise ArithmeticError(("negative residual",t,upper))
        if worst < upper.upper():
            worst = upper.upper()
            limiting = t
    return worst,limiting


def run(T, q, cutoff, pad=16):
    if min(T,q,pad,cutoff) < 1 or cutoff < 2:
        raise ValueError("positive indices and cutoff at least 2 required")
    D = prime_readings(T,cutoff)
    all_pairs = []
    for f in range(3):
        bits = (T+pad)*(3 if f==2 else 2)+148
        pairs = signs(f,T+pad,q,bits)
        all_pairs.extend((l,r,f) for l,r in pairs if l >= 0)
        ctx.prec = 128
        e,j = deficits([row[f] for row in D],pairs,lcm(q,768))
        print("factor",f,"max upper",e.str(12),"at",j,flush=True)
        if not e < arb(16)/15:
            raise ArithmeticError(("off-axis threshold",f,e))
        if not e < arb(48)/85:
            raise ArithmeticError(("unaccounted zeros possible",f,e))
        else:
            inside = sum(l >= 0 and 2*r <= lcm(q,768)*(2*T+1) for l,r in pairs)
            edge = sum(2*l < lcm(q,768)*(2*T+1) < 2*r for l,r in pairs)
            print("every zero through T+1/2 accounted for, positive brackets inside",inside,
                  "straddling",edge,flush=True)
    return sorted(all_pairs)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--height",type=int,default=4096)
    p.add_argument("--denominator",type=int,default=12)
    p.add_argument("--cutoff",type=int,default=4096)
    args = p.parse_args()
    run(args.height,args.denominator,args.cutoff)
