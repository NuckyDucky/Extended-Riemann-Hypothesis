"""Minimal attracting periods from strict, first, contractive cap returns."""
from flint import arb, acb, ctx
from spire_cpu import strand, join
import math

def first(K,bits,n):
    # strand() has already checked strict reinjection and contraction.
    rad = arb(2)**(12-bits)
    E = acb(arb(0,rad),arb(0,rad))
    for step in range(1,n):
        if E.real > 700:
            # |K exp E| > 0.01 exp(700), outside the box. The only
            # shortcut sanctioned here finishes on the following step.
            if step==n-1:
                return True
            if E.real > bits:
                return False
        E = K*E.exp()
        if not E.is_finite() or not (abs(E.real)>rad or abs(E.imag)>rad):
            return False
        K = -K
    return True

def minimal(x,y,a,b):
    if min(a,b)<=0 or max(a,b)>129 or not 0.01<math.hypot(x,y)<7.99:
        return 0
    for bits in (192,1152,4096):
        with ctx.workprec(bits):
            L=acb(float(x),float(y))
            if strand(L,bits,128)!=a or strand(-L,bits,128)!=b:
                continue
            if not first(L,bits,a) or not first(-L,bits,b):
                continue
            if a%2==b%2:
                return join(a,b)
            # After the odd transient the two paths follow the same
            # even loop with an odd offset. An odd shift swaps slots.
            odd,even=(a,b) if a%2 else (b,a)
            return even//2 if 2*(odd%even)==even else even
    return 0

def refine_batch(rows):
    from spire_cpu import solve_many
    return [(i,a,b,m,minimal(row[1],row[2],a,b) if m else 0)
            for row,(i,a,b,m) in zip(rows,solve_many(rows))]

def block(rows):
    return [minimal(x,y,a,b) for x,y,a,b in rows]
