"""Four-point gap test #1: the cylinder's covariance geometry on the cyclic quartic Q(zeta_5).
Classes g in Gal = (Z/5)^x = <2> ~ Z/4, ordered around the square by the generator: 1,2,4,3.
E_g(Y) = sqrt(Y) * ( sum_{Y e^-h < p <= Y, p = g mod 5} (p-1) log p / p^2 - h/4 ).
d(g,g') = sqrt(Var(E_g - E_g')). Gap for the diagonal pairing (0,2),(1,3) on the square:
  gap = d02 + d13 - max(d01 + d23, d03 + d12).
Character prediction: d(opposite)^2 = V1/2, d(adjacent)^2 = (V1+V2)/4, so gap > 0 iff V1 > V2,
where V1 = Var of a complex (order 4) character reading, V2 = Var of the quadratic one."""
import numpy as np, math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2*10**8
s = np.ones(N+1, bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
p = np.nonzero(s)[0]; p = p[p != 5]
w = (p-1)*np.log(p)/p.astype(float)**2
order = [1, 2, 4, 3]
cum = {g: np.concatenate([[0.0], np.cumsum(np.where(p % 5 == g, w, 0.0))]) for g in order}
pf = p.astype(float)
rng = np.random.default_rng(5)
chi1 = {1: 1, 2: 1j, 4: -1, 3: -1j}          # order-4 character, chi1(2) = i
chi2 = {g: chi1[g]**2 for g in order}         # quadratic (Legendre mod 5)
for lo, hi in [(1e6, 1e7), (2e7, N)]:
    Ys = np.exp(rng.uniform(math.log(lo), math.log(hi), 100000))
    print(f"Y in [{lo:.0e},{hi:.0e}]")
    for h in [1/64, 1/16, 1/4, 1.0]:
        idx_hi = np.searchsorted(pf, Ys, side='right'); idx_lo = np.searchsorted(pf, Ys*math.exp(-h), side='right')
        E = {g: np.sqrt(Ys)*(cum[g][idx_hi] - cum[g][idx_lo] - h/4) for g in order}
        M = np.array([E[g] - E[g].mean() for g in order])
        d = np.array([[math.sqrt(np.mean((M[i]-M[j])**2)) for j in range(4)] for i in range(4)])
        gap = d[0,2] + d[1,3] - max(d[0,1] + d[2,3], d[0,3] + d[1,2])
        side = (d[0,1]+d[1,2]+d[2,3]+d[0,3])/4
        V1 = np.mean(np.abs(sum(np.conj(chi1[g])*M[i] for i, g in enumerate(order)))**2)
        V2 = np.mean(np.abs(sum(np.conj(chi2[g])*M[i] for i, g in enumerate(order)))**2)
        print(f"  h={h:7.4f}  adj {side:.4f}  diag {(d[0,2]+d[1,3])/2:.4f}  gap {gap:+.4f}  gap/(2*side) {gap/(2*side):+.4f}"
              f"  V1 {V1:.4f}  V2 {V2:.4f}  (sqrt2-1 = 0.4142)")
