"""Threshold checks using the independently enumerated coefficients of Sharper.py."""
import json
from fractions import Fraction
from Sharper import by_completed_squares
maxD = 12736
a = [0] + [by_completed_squares(n) for n in range(1, maxD+1)]
tests = {}
for C, m, q, D in [(2,1,2,8),(3,1,3,8),(4,3,16,52),(5,3,25,maxD)]:
    # For X >= D check sqrt(24/23)/3 + 2/(3 sqrt(D)) <= sqrt(m/q).
    # Equivalently, 24/23 + 4/D + 4 sqrt(24/(23D)) <= 9m/q.
    t = Fraction(9*m,q) - Fraction(24,23) - Fraction(4,D)
    assert t > 0 and t*t >= Fraction(384,23*D)
    best = Fraction(0)
    hits = []
    for c in range(C,129):
        v=[0]*c
        L=0
        for n in range(1,D+1):
            if c==128:
                L+=abs(a[n])
            else:
                r=n%c
                old=v[r]
                v[r]+=a[n]
                L+=abs(v[r])-abs(old)
            if q*L*L>m*c*c*n:
                raise ArithmeticError((C,n,c,L))
            if q*L*L==m*c*c*n:
                hits.append((c,n))
    tests[C] = dict(constant_squared=str(Fraction(m,q)),D=D,counts=(129-C)*D,
                    equality=hits)
print(json.dumps(tests,indent=2))
