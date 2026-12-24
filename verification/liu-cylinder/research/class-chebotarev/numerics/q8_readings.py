"""GPU (torch, CUDA) Frobenius readings for the Q8 field  f = x^8 - 12x^6 + 36x^4 - 36x^2 + 9.
Frobenius g_p: identity iff x^p = x mod (f,p); the central involution -1 iff x^(p^2) = x but not x^p = x;
otherwise one of the six elements of order 4.  2-dim (quaternionic) character: chi = 2, -2, 0.
Frobenius-Schur indicator nu = avg chi(g^2) = -1, so the prime-square term of the explicit formula gives
mean S_chi -> +(e^{h/2}-1) when L(1/2, rho) != 0, and each zero at s = 1/2 subtracts 2(e^{h/2}-1)."""
import numpy as np, torch, math, sys, time
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**8
dev = 'cuda'
t0 = time.time()
s = np.ones(N+1, bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
p = np.nonzero(s)[0].astype(np.int64); p = p[p > 3]
F = [ -9, 0, 36, 0, -36, 0, 12, 0 ]            # x^8 = sum F[k] x^k
def polmulmod(A, B, m):
    # A, B: (8, n) int64 tensors of coefficients mod m (n primes); returns A*B mod (f, m)
    n = A.shape[1]; C = torch.zeros(15, n, dtype=torch.int64, device=dev)
    for i in range(8):
        C[i:i+8] = (C[i:i+8] + A[i] * B) % m
    for d in range(14, 7, -1):                  # reduce x^d = x^(d-8) * x^8
        c = C[d]
        for k in range(8):
            if F[k]: C[d-8+k] = (C[d-8+k] + c * (F[k] % 1)) if False else (C[d-8+k] + c * F[k]) % m
        C[d] = 0
    return C[:8] % m
def xpow(e, m):
    n = m.shape[0]
    R = torch.zeros(8, n, dtype=torch.int64, device=dev); R[0] = 1
    B = torch.zeros(8, n, dtype=torch.int64, device=dev); B[1] = 1
    e = e.clone()
    while bool((e > 0).any()):
        odd = (e & 1) == 1
        RB = polmulmod(R, B, m); R = torch.where(odd, RB, R)
        B = polmulmod(B, B, m); e = e >> 1
    return R
X = torch.zeros(8, 1, dtype=torch.int64, device=dev); X[1] = 1
chi = np.zeros(len(p))
CH = 2_000_000
for a in range(0, len(p), CH):
    m = torch.tensor(p[a:a+CH], device=dev)
    R1 = xpow(m, m); one = (R1 == X).all(0)
    R2 = xpow(m * m, m); two = (R2 == X).all(0)   # p^2 < 1e16 fits in int64
    c = torch.where(one, 2, torch.where(two, -2, 0))
    chi[a:a+CH] = c.cpu().numpy()
print(f"{len(p)} primes up to {N:.0e} in {time.time()-t0:.0f}s: identity {np.mean(chi==2):.4f} (1/8), "
      f"central -1 {np.mean(chi==-2):.4f} (1/8), order 4 {np.mean(chi==0):.4f} (3/4)")
pf = p.astype(float); w = (pf-1)*np.log(pf)/pf**2
C = np.concatenate([[0.0], np.cumsum(chi*w)])
rng = np.random.default_rng(5)
Ys = np.exp(rng.uniform(math.log(N/10), math.log(N), 200000))
print(" h       mean S_chi   SE      no central zero +(e^{h/2}-1)   central zero -(e^{h/2}-1)   Var")
for h in [1/16, 1/4, 1.0, 2.0]:
    hi = np.searchsorted(pf, Ys, side='right'); lo = np.searchsorted(pf, Ys*math.exp(-h), side='right')
    S = np.sqrt(Ys)*(C[hi] - C[lo]); b = math.exp(h/2) - 1
    print(f" {h:6.4f}  {S.mean():+9.4f}  {S.std()/math.sqrt(len(S)/50):.4f}        {+b:+.4f}                        {-b:+.4f}        {S.var():.3f}")
# decade-by-decade means: a structural offset stays fixed, a low zero's term cos(gamma log Y) drifts
print(" decade-binned mean of S_chi at h = 1 (prime-square prediction +0.6487)")
Yd = np.exp(rng.uniform(math.log(N/1000), math.log(N), 600000)); h = 1.0
hi = np.searchsorted(pf, Yd, side='right'); lo = np.searchsorted(pf, Yd*math.exp(-h), side='right')
S = np.sqrt(Yd)*(C[hi] - C[lo])
edges = np.exp(np.linspace(math.log(N/1000), math.log(N), 13))
for a, b in zip(edges[:-1], edges[1:]):
    sel = (Yd >= a) & (Yd < b)
    print(f"  Y in [{a:.2e}, {b:.2e}):  mean {S[sel].mean():+.3f}")
