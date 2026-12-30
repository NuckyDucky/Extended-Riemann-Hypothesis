"""Test Liu-bridge proposals P1/P9 on the cylinder's short Mertens sample (rational field).
E_h(Y) = sqrt(Y) * (sum_{Y e^-h < p <= Y} (p-1) log p / p^2 - h).
P1 (entropy = log-length, Brownian): Var(E_h) should grow ~ linearly in h (Poisson regime),
     Goldston-Montgomery predicts ~ h*log(Y) for tiny h and h*log(1/h)-type saturation beyond.
P9 (Gaussian moments): kurtosis E(E-mean)^4 / Var^2 should approach 3."""
import numpy as np, math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2*10**8
s = np.ones(N+1, dtype=bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
p = np.nonzero(s)[0].astype(np.float64)
C = np.concatenate([[0.0], np.cumsum((p-1)*np.log(p)/p**2)])
S = lambda Y: C[np.searchsorted(p, Y, side='right')]
rng = np.random.default_rng(1)
for lo, hi in [(1e6, 1e7), (2e7, N)]:
    Ys = np.exp(rng.uniform(math.log(lo), math.log(hi), 200000))
    print(f"Y in [{lo:.0e},{hi:.0e}]  mean log Y = {np.log(Ys).mean():.2f}")
    for h in [1/256, 1/64, 1/16, 1/4, 1.0, 2.0]:
        E = np.sqrt(Ys) * (S(Ys) - S(Ys*math.exp(-h)) - h)
        e = E - E.mean(); v = (e**2).mean(); k = (e**4).mean()/v**2
        print(f"  h={h:8.5f}  mean {E.mean():+.4f}  Var {v:8.5f}  Var/h {v/h:8.3f}  Var/(h*logY) {v/(h*np.log(Ys).mean()):6.3f}  kurtosis {k:5.2f}")
