"""Pointwise explicit-formula test of the S3 cylinder readings (x^3 - x - 1, disc -23).
For a self-dual character chi with zeros 1/2 + i gamma (GRH) and Frobenius-Schur indicator nu,
  S_chi(Y) = sqrt(Y) sum_{Ye^-h < p <= Y} chi(p)(p-1)log p/p^2
          ~ - nu (e^{h/2} - 1)  -  sum_gamma Y^{i gamma} (1 - e^{h/2} e^{-i h gamma}) / (i gamma - 1/2).
The first term is the prime-square correction (chi(p^2) averages to nu = 1 for real reps);
the second is the zero sum, truncated at |gamma| <= T.  Compare per sampled Y, not only in variance."""
import numpy as np, math, csv, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2*10**8
T = 150.0
# --- rebuild readings (same code path as s3_readings.py) ---
src = open('s3_readings.py').read()
body = src.split("N = int(sys.argv[1]) if len(sys.argv) > 1 else 2*10**8")[1].split("print(f\"primes")[0]
exec(body)
pf = p.astype(float); w = (pf-1)*np.log(pf)/pf**2
C = {'rho': np.concatenate([[0.0], np.cumsum(rho*w)]), 'sign': np.concatenate([[0.0], np.cumsum(sign*w)])}
q = [float(r[1]) for r in csv.reader(open('../wolfram/zeros_mod23_quad.csv')) if abs(float(r[0]) - 0.5) < 1e-6]
g_sign = np.array([t for t in q if abs(t) <= T])
g_pos = np.array([float(r[0]) for r in csv.reader(open('../wolfram/artin23_zeros.csv'))]); g_pos = g_pos[g_pos <= T]  # Wolfram W5b (adaptive precision)
g_rho = np.concatenate([g_pos, -g_pos])          # self-dual: zeros symmetric about the real axis
print(f"zeros used (|gamma| <= {T:.0f}): sign {len(g_sign)}, rho {len(g_rho)}")
rng = np.random.default_rng(11)
Ys = np.exp(rng.uniform(math.log(2e7), math.log(N), 4000))
def pred(gs, h, Y, nu):
    z = 1j*gs - 0.5
    coef = (1 - math.exp(h/2)*np.exp(-1j*h*gs)) / z
    return -nu*(math.exp(h/2) - 1) - np.real(np.exp(1j*np.outer(np.log(Y), gs)) @ coef)
print(" h      chi    corr(data,pred)  RMS data  RMS(data-pred)   mean data  mean pred")
for h in [1/16, 1/4, 1.0, 2.0]:
    hi = np.searchsorted(pf, Ys, side='right'); lo = np.searchsorted(pf, Ys*math.exp(-h), side='right')
    for k, gs in [('sign', g_sign), ('rho', g_rho)]:
        S = np.sqrt(Ys)*(C[k][hi] - C[k][lo]); P = pred(gs, h, Ys, 1.0)
        r = np.corrcoef(S, P)[0, 1]
        print(f" {h:6.4f} {k:5s}  {r:+.4f}          {np.sqrt(np.mean(S**2)):.4f}    {np.sqrt(np.mean((S-P)**2)):.4f}         {S.mean():+.4f}   {P.mean():+.4f}")
