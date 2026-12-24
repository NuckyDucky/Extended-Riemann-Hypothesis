"""GRH/LI prediction of the cylinder's character variances on Q(zeta_5), compared with the data.
S_chi(Y) = sqrt(Y) * sum_{Y e^-h < p <= Y} conj(chi)(p) (p-1) log p / p^2.
Explicit formula + GRH (rho = 1/2 + i gamma) + linear independence of the gammas:
  Var S_chi(h) = sum_gamma (1 + e^h - 2 e^{h/2} cos(h gamma)) / (1/4 + gamma^2)
over zeros of L(s, chi) with |gamma| <= T, plus a tail ((1+e^h)/pi) (log(5T/2pi) + 1)/T.
Then adjacent d^2 = (V1+V2)/4, opposite d^2 = V1/2 (FourPointGap.covariance_gap_pos_iff)."""
import numpy as np, math, csv
def load(f):
    rows = [(float(r[0]), float(r[1])) for r in csv.reader(open(f))]
    on = [t for (x, t) in rows if abs(x - 0.5) < 1e-6]   # drop trivial zeros (e.g. s = 0)
    return np.array(on)
g1 = load('../wolfram/zeros_mod5_chi2.csv')   # complex character (order 4)
g2 = load('../wolfram/zeros_mod5_chi3.csv')   # quadratic character
T = 300.0
def V(gs, h):
    main = np.sum((1 + math.exp(h) - 2*math.exp(h/2)*np.cos(h*gs)) / (0.25 + gs**2))
    tail = (1 + math.exp(h))/math.pi * (math.log(5*T/(2*math.pi)) + 1)/T
    return main + tail
measured = {  # from gap_z4.out, range 2e7..2e8 (V1, V2, normalized gap)
    1/64: (0.0693, 0.0733, -0.0238), 1/16: (0.1892, 0.1922, -0.0345),
    1/4: (0.4323, 0.4355, -0.0163), 1.0: (0.8252, 0.5119, +0.0600)}
print(f"zeros used: complex {len(g1)}, quadratic {len(g2)} (|gamma| <= {T:.0f})")
print(f"lowest complex-chi ordinates: {np.sort(np.abs(g1))[:4]}")
print(f"lowest quadratic ordinates:   {np.sort(np.abs(g2))[:4]}")
print(" h        V1 pred  V1 data   V2 pred  V2 data   gap pred  gap data")
for h in [1/64, 1/16, 1/4, 1.0, 2.0, 4.0]:
    v1, v2 = V(g1, h), V(g2, h)
    a, o = math.sqrt((v1+v2)/4), math.sqrt(v1/2)
    m = measured.get(h)
    ms = f"{m[0]:8.4f} {'':9}{m[1]:8.4f} {'':9}{m[2]:+.4f}" if m else ""
    print(f" {h:6.4f}  {v1:8.4f} {(m[0] if m else float('nan')):8.4f}  {v2:8.4f} {(m[1] if m else float('nan')):8.4f}  {(o-a)/a:+8.4f}  {(m[2] if m else float('nan')):+8.4f}")
