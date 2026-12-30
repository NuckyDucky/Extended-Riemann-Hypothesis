"""Integrated sample over a paint window [log Y0 - 2 log b, log Y0 + 2 log b] (rational field, h=1/4).
By PaintExchange.integral_exchange this is sum_p dLog(p)*overlap_p - L*h; net <= it + mesh*W."""
import numpy as np, math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2*10**8
h, bb = 0.25, 3.0
s = np.ones(N+1, dtype=bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
p = np.nonzero(s)[0].astype(np.float64)
lp = np.log(p); w = (p-1)*lp/p**2
L = 4*math.log(bb)
out = []
for Y0 in np.exp(np.linspace(math.log(1e4*bb**2*math.e**h), math.log(N/bb**2), 400)):
    a, b = math.log(Y0) - L/2, math.log(Y0) + L/2   # in log Y; window of prime p is [log p, log p + h]
    ov = np.clip(np.minimum(b, lp+h) - np.maximum(a, lp), 0, None)
    I = np.sum(w*ov) - L*h
    out.append((Y0, I, I*math.sqrt(Y0)))
o = np.array(out)
print(f"b={bb} L={L:.3f} h={h}  windows={len(o)}")
for lo, hi in [(1e5,1e6),(1e6,1e7),(1e7,2.3e7)]:
    m = (o[:,0]>=lo)&(o[:,0]<hi)
    if m.any():
        r = o[m,2]
        print(f"Y0 in [{lo:.0e},{hi:.0e}): sqrt(Y0)*Int  mean {r.mean():+.3f} max {r.max():+.3f} min {r.min():+.3f} frac>0 {np.mean(r>0):.2f}")
