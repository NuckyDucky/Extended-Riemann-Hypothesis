"""Cylinder readings for the S3 field x^3 - x - 1 (disc -23) on real primes.
Frobenius class: sign chi_s(p) = (-23/p); if -1 -> transposition (1 root);
if +1 -> identity iff x^p = x mod (f, p) (3 roots), else 3-cycle (0 roots).
chi_rho (corner-plane trace) = 2, 0, -1 for identity, transposition, 3-cycle.
S_chi(Y) = sqrt(Y) sum_{Y e^-h < p <= Y} chi(p) (p-1) log p / p^2; report Var for chi = rho, sign."""
import numpy as np, math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2*10**8
s = np.ones(N+1, bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
p = np.nonzero(s)[0].astype(np.int64); p = p[(p != 23) & (p != 2)]
# Legendre (-23/p) via Euler's criterion, vectorized modular exponentiation
def powmod(base, e, m):
    r = np.ones_like(m); b = base % m; e = e.copy()
    while np.any(e > 0):
        odd = (e & 1) == 1
        r = np.where(odd, (r * b) % m, r)
        b = (b * b) % m; e >>= 1
    return r
leg = powmod((-23) % p, (p-1)//2, p); sign = np.where(leg == 1, 1, -1)
# x^p mod (x^3 - x - 1, p) for sign = +1 primes: polynomials c0 + c1 x + c2 x^2, with x^3 = x + 1
def polmul(A, B, m):
    a0,a1,a2 = A; b0,b1,b2 = B
    d0 = a0*b0 % m; d1 = (a0*b1 + a1*b0) % m; d2 = (a0*b2 + a1*b1 + a2*b0) % m
    d3 = (a1*b2 + a2*b1) % m; d4 = a2*b2 % m
    # x^3 = x + 1, x^4 = x^2 + x
    return ((d0 + d3) % m, (d1 + d3 + d4) % m, (d2 + d4) % m)
idx = np.nonzero(sign == 1)[0]; m = p[idx]
R = (np.ones_like(m), np.zeros_like(m), np.zeros_like(m)); B = (np.zeros_like(m), np.ones_like(m), np.zeros_like(m))
e = m.copy()
while np.any(e > 0):
    odd = (e & 1) == 1
    RB = polmul(R, B, m); R = tuple(np.where(odd, RB[k], R[k]) for k in range(3))
    B = polmul(B, B, m); e >>= 1
split = (R[0] == 0) & (R[1] == 1) & (R[2] == 0)
rho = np.where(sign == -1, 0, -1).astype(float); rho[idx[split]] = 2
pf = p.astype(float); w = (pf-1)*np.log(pf)/pf**2
print(f"primes {len(p)}: identity {np.mean(rho==2):.4f} (1/6={1/6:.4f}), transposition {np.mean(rho==0):.4f} (1/2), 3-cycle {np.mean(rho==-1):.4f} (1/3)")
C = {k: np.concatenate([[0.0], np.cumsum(v*w)]) for k, v in [('rho', rho), ('sign', sign.astype(float))]}
rng = np.random.default_rng(7)
Ys = np.exp(rng.uniform(math.log(2e7), math.log(N), 150000))
for h in [1/64, 1/16, 1/4, 1.0, 2.0]:
    hi = np.searchsorted(pf, Ys, side='right'); lo = np.searchsorted(pf, Ys*math.exp(-h), side='right')
    out = []
    for k in ['rho', 'sign']:
        S = np.sqrt(Ys)*(C[k][hi] - C[k][lo]); out.append((k, S.mean(), S.var()))
    print(f"h={h:7.4f}  " + "  ".join(f"{k}: mean {mu:+.4f} Var {v:.4f}" for k, mu, v in out))
