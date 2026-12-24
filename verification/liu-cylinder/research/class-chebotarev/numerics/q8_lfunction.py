"""L(s, rho) for Dedekind's quaternion field K: f = x^8 - 12x^6 + 36x^4 - 36x^2 + 9 (Q8, totally real,
d_K = 2^24 3^6, biquadratic subfield Q(sqrt2, sqrt3)); rho = 2-dim quaternionic rep.
Conductor N = 2^24 3^6 / (8*12*24) square-rooted = 2304. Totally real => rho(c) = I => gamma factor Gamma_R(s)^2.
Lambda(s) = (sqrt(N)/pi)^s Gamma(s/2)^2 L(s) = eps Lambda(1-s), eps = W(rho) = +-1 (symplectic).
Theta: Lambda(s) = int_1^oo Theta(t) (t^s + eps t^{1-s}) dt/t, Theta(t) = sum a_n 4 K_0(2 n t / Q), Q = sqrt(N)/pi.
a_p = 2, -2, 0 for Frobenius 1, -1, order 4; a_2 = a_3 = 0 (inertia contains -1); det rho = 1."""
import mpmath as mp, sys
mp.mp.dps = 30
NMAX = 700
f = [9, 0, -36, 0, 36, 0, -12, 0, 1]
def frob_char(p):
    # x^p and x^(p^2) mod (f, p) with schoolbook polynomial arithmetic
    def mulmod(A, B):
        C = [0]*15
        for i, a in enumerate(A):
            if a:
                for j, b in enumerate(B): C[i+j] = (C[i+j] + a*b) % p
        for d in range(14, 7, -1):
            c = C[d]
            if c:
                for k in range(9): C[d-8+k] = (C[d-8+k] - c*f[k]) % p
        return C[:8]
    def xpow(e):
        R = [1]+[0]*7; B = [0,1]+[0]*6
        while e:
            if e & 1: R = mulmod(R, B)
            B = mulmod(B, B); e >>= 1
        return R
    X = [0,1]+[0]*6
    if xpow(p) == X: return 2
    if xpow(p*p) == X: return -2
    return 0
def primes(n):
    s = [True]*(n+1); s[0]=s[1]=False
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = [False]*len(s[i*i::i])
    return [i for i in range(n+1) if s[i]]
ap = {p: (0 if p in (2, 3) else frob_char(p)) for p in primes(NMAX)}
a = [0]*(NMAX+1); a[1] = 1
pk = {}
for p, c in ap.items():
    seq = [1, c]; q = p*p
    while q <= NMAX:
        seq.append(c*seq[-1] - (0 if p in (2, 3) else 1)*seq[-2]); q *= p
    pk[p] = seq
for n in range(2, NMAX+1):
    m, v = n, 1
    for p in pk:
        if p*p > m: break
        if m % p == 0:
            k = 0
            while m % p == 0: m //= p; k += 1
            v *= pk[p][k]
    if m > 1: v *= pk[m][1]
    a[n] = v
N = 2304; Q = mp.sqrt(N)/mp.pi
def G(s, n):  # int_1^oo 4 K0(2 n t/Q) t^(s-1) dt
    return mp.quad(lambda t: 4*mp.besselk(0, 2*n*t/Q)*t**(s-1), [1, 2, 6, mp.inf])
def Lam(s, eps, nmax=200):
    return sum(a[n]*(G(s, n) + eps*G(1-s, n)) for n in range(1, nmax+1) if a[n])
L2 = mp.nprod(lambda k: 1, [1, 1])  # placeholder
direct = sum(mp.mpf(a[n])/n**2 for n in range(1, NMAX+1))
lam2 = Q**2 * mp.gamma(1)**2 * direct
print(f"a_n check: a_5={a[5]} a_7={a[7]} a_23={a[23]} a_25={a[25]} ; sum_n<=700 a_n/n^2 = {mp.nstr(direct, 10)}")
for eps in (+1, -1):  # root-number test
    print(f"eps = {eps:+d}: AFE Lambda(2) = {mp.nstr(Lam(2, eps), 12)}   vs  Q^2 L(2) (series to 700) = {mp.nstr(lam2, 12)}")
print(f"Lambda(1/2) with eps=+1: {mp.nstr(Lam(mp.mpf(1)/2, 1), 12)}")

print(f"L(1/2, rho) = {mp.nstr(Lam(mp.mpf(1)/2, 1)/(mp.sqrt(Q)*mp.gamma(mp.mpf(1)/4)**2), 10)}")
# Low zeros, fast: with eps = +1, Lambda(1/2 + i tau) = 2 int_0^oo Theta(e^x) e^{x/2} cos(tau x) dx.
# Theta is tabulated once in double precision (scipy k0); cancellation ~ e^{-pi tau/2} limits this to tau <~ 12.
import numpy as np
from scipy.special import k0
Qf = float(Q); an = np.array(a[1:NMAX+1], float); ns = np.arange(1, NMAX+1)
x = np.linspace(0, 7.0, 140001); Th = np.zeros_like(x)
for n, c in zip(ns, an):
    if c: Th += c*4*k0(2*n*np.exp(x)/Qf)
wgt = Th*np.exp(x/2); dx = x[1]-x[0]
simp = np.ones_like(x); simp[1:-1:2] = 4; simp[2:-1:2] = 2; simp *= dx/3
lam = lambda tau: 2*np.sum(simp*wgt*np.cos(tau*x))
print(f"fast Lambda(1/2) = {lam(0.0):.6f} (mpmath value above should agree)")
taus = np.arange(0.02, 12.0, 0.02); vals = np.array([lam(t)*np.exp(np.pi*t/2) for t in taus])
zs = []
for i in range(len(taus)-1):
    if vals[i]*vals[i+1] < 0:
        lo, hi = taus[i], taus[i+1]
        for _ in range(50):
            mid = (lo+hi)/2
            if (lam(lo)*np.exp(np.pi*lo/2))*(lam(mid)*np.exp(np.pi*mid/2)) <= 0: hi = mid
            else: lo = mid
        zs.append((lo+hi)/2)
print("zeros of L(1/2+it, rho), 0 < t < 12:", [round(z, 4) for z in zs])
