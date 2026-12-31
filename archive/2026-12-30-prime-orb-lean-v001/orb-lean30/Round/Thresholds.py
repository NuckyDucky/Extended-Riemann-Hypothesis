"""Numerical stress check of the finite logarithmic inequalities.
Inspect scales by their logs. This check is independent of the Lean proof."""
from math import log, exp, log1p

def plus(x, y):
    return max(x, y) + log1p(exp(-abs(x-y)))

def evaluate(J, Q, xi):
    A = 2*J+102
    R = max(10,4*Q,-log(Q),log((2*J)**2),(8/xi)**2,(10+2*log(A))*2/xi)
    M, L, U, N, D = J*R,(2*J+98)*R,A*R,3*J*R,-32*J*R
    T = M+49*R+log(M)/2-log(U)
    E = log(8*M)-T
    charge = exp(log(2*Q)+U-N)
    # Log theta^2 cancels log L. The remaining energy is (1+charge)*log m.
    energy = M*(1+charge)
    margins = {
      'prime' : L-Q,
      'gap' : -U-2*(log(9)+N+Q)-2*R-log(2)-D,
      'energy' : 2*M-energy,
      'events' : 8*M-energy-plus(log(2)+N+log(2*R/Q)+U,0),
      'error' : E-plus(log(U)-L,U+log(U)-L+log(Q)-N),
      'slack' : R-M-log(2)-E,
      'count' : 100*M-N,
      'trim' : log(Q)-N-log(2)-D-log(2),
      'buffer' : D-R+100*M,
      'loss' : -3*M-N-log(2)-D,
      'power' : (xi-49)*R-log(2)-(E+M)}
    assert all(z>0 for z in margins.values())
    return margins

lo = {}
tests = 0
for j in [128,129,320,100000,999999]:
    for Q in [1e-80,1e-9,log(2),log(3),log(10**6),1e3]:
        for xi in [1e-3,0.01,0.1,0.5,1,5,10,25]:
            for key,val in evaluate(j,Q,xi).items():
                lo[key]=min(lo.get(key,val),val)
            tests += 1
print(tests,'parameter combinations checked by finite floating-point calculations.')
print('Smallest margins in log coordinates, for regression checks only.')
for key, val in lo.items():
    print(key, format(val,'.8g'))

