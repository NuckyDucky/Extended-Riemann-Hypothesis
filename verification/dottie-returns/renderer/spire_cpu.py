"""Directed cap returns at the exact binary64 sample. No huge exponent towers."""
import math
from flint import acb,arb,ctx

def strand(L,bits,steps):
    # E=0 is the cap in log coordinates. Include a square of returning inputs.
    # Use a box smaller than exp(-bits*0.70). Track a bound for the scalar
    # derivative along this arc by adding log |L| + Re E.
    eps=arb(2)**(-bits+12)
    E=acb(arb(0,eps),arb(0,eps))
    logL=abs(L).log()
    lm=arb(0)
    for k in range(steps):
        if E.real < -bits-20:
            # |L|<8 ensures the next exponent is strictly inside the box.
            if lm+logL+E.real < 0:
                return k+1
            return 0
        if E.real > 700:
            # Determine the sign of the next real coordinate using only
            # the direction. A positive result may require a much larger
            # phase precision on the following step.
            if E.imag.rad()>1:return -1
            s,c=E.imag.sin_cos()
            h=L.real*c-L.imag*s
            if h < -arb('1e-100') and lm+2*logL < 1000000:
                # h*exp(a) < -1e-100 exp(a) for a>700 dominates
                # a + 1e6, ensuring both contraction and reinjection.
                return k+2
            if E.real > bits or not (h>0):
                return 0 if h>0 and E.real>5000 else -1
        if E.real.abs_upper()>bits+800 or E.imag.abs_upper()>arb(2)**bits:return -1
        lm=lm+logL+E.real
        E=L*E.exp()
        L=-L
        if not E.is_finite():return -1
    return 0

def pair(x,y,depth=4096,steps=128):
    # Arcs must use the SAME radius for composition. Retry both together.
    if not 0.01<math.hypot(x,y)<7.99:return 0,0
    for bits in (192,1152,4096):
        if bits>depth:break
        with ctx.workprec(bits):
            L=acb(x,y)
            a=strand(L,bits,steps)
            b=strand(-L,bits,steps)
        if min(a,b)>=0:break
    return a,b

def join(a,b):
    # Return multiple only. The minimal paired period may divide it.
    if min(a,b)<=0:return 0
    if a%2 and b%2:return a if a==b else a+b
    if a%2:return b
    if b%2:return a
    return math.lcm(a,b)

def solve_many(block):
    out=[]
    for i,x,y,depth in block:
        a,b=pair(x,y,depth)
        out.append((i,a,b,join(a,b)))
    return out
