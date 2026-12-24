"""Segmented-sieve version of brownian_test.py near Y ~ 1e10 (rational field).
Var and kurtosis of E_h(Y) = sqrt(Y)(sum_{Y e^-h < p <= Y} (p-1)log p/p^2 - h) for h <= 1/4."""
import numpy as np, math, sys
Y0, Y1 = float(sys.argv[1]), float(sys.argv[2]); H = 0.25
lo, hi = int(Y0*math.exp(-H)) - 1, int(Y1) + 1
base_n = int(math.isqrt(hi)) + 1
bs = np.ones(base_n+1, bool); bs[:2] = False
for i in range(2, int(base_n**0.5)+1):
    if bs[i]: bs[i*i::i] = False
base = np.nonzero(bs)[0]
seg = 10**8; ps = []; ws = []
for a in range(lo, hi, seg):
    b = min(a+seg, hi); s = np.ones(b-a, bool)
    for q in base:
        st = max(q*q, ((a+q-1)//q)*q)
        if st >= b: continue
        s[st-a::q] = False
    pr = (np.nonzero(s)[0] + a).astype(np.float64)
    ps.append(pr); ws.append((pr-1)*np.log(pr)/pr**2)
p = np.concatenate(ps); C = np.concatenate([[0.0], np.cumsum(np.concatenate(ws))])
S = lambda Y: C[np.searchsorted(p, Y, side='right')]
rng = np.random.default_rng(2)
Ys = np.exp(rng.uniform(math.log(Y0), math.log(Y1), 300000))
print(f"Y in [{Y0:.2e},{Y1:.2e}], log Y = {math.log(Y0):.2f}, primes sieved = {len(p)}")
for h in [1/1024, 1/256, 1/64, 1/16, 1/8, 1/4]:
    E = np.sqrt(Ys)*(S(Ys) - S(Ys*math.exp(-h)) - h)
    e = E - E.mean(); v = (e**2).mean(); k = (e**4).mean()/v**2
    print(f"  h={h:9.6f}  mean {E.mean():+.4f}  Var {v:8.5f}  Var/(h logY) {v/(h*math.log(Y0)):6.3f}  kurtosis {k:5.2f}")
