"""Zeros of the Artin L-function L(s, rho) of the S3 field x^3 - x - 1 (disc -23).
rho = 2-dim standard rep = S3 acting on the cylinder's triangle of corner marks.
a_p = 2, 0, -1 if x^3-x-1 has 3, 1, 0 roots mod p (p != 23); a_23 = 1.
Hecke recursion a_{p^{k+1}} = a_p a_{p^k} - chi(p) a_{p^{k-1}}, chi = (-23/.).
Lambda(s) = (sqrt23/2pi)^s Gamma(s) L(s) = Lambda(1-s) (weight-1 form eta(z)eta(23z)).
Smoothed approximate functional equation (self-dual, root number 1):
Lambda(s) = sum_n a_n [ x_n^{-s} Gamma(s, x_n) + x_n^{-(1-s)} Gamma(1-s, x_n) ],  x_n = 2 pi n / sqrt23.
Lambda(1/2 + it) is real; zeros = sign changes."""
import mpmath as mp, numpy as np, sys
mp.mp.dps = 25
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
TMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 60
def roots_mod(p): return sum(1 for x in range(p) if (x*x*x - x - 1) % p == 0)
def legendre_m23(p):
    if p == 23: return 0
    return 1 if pow(-23 % p, (p-1)//2, p) == 1 else -1 if p != 2 else (1 if (-23) % 8 == 1 else -1)
sieve = np.ones(NMAX+1, bool); sieve[:2] = False
for i in range(2, int(NMAX**0.5)+1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
a = [0]*(NMAX+1); a[1] = 1
apk = {}
for p in primes:
    p = int(p)
    if p == 23: ap, ch = 1, 0
    else:
        r = roots_mod(p); ap = {3: 2, 1: 0, 0: -1}[r]; ch = legendre_m23(p)
    seq = [1, ap]; q = p*p
    while q <= NMAX:
        seq.append(ap*seq[-1] - ch*seq[-2]); q *= p
    apk[p] = seq
for n in range(2, NMAX+1):
    m, val = n, 1
    for p in primes:
        p = int(p)
        if p*p > m: break
        if m % p == 0:
            k = 0
            while m % p == 0: m//=p; k+=1
            val *= apk[p][k]
    if m > 1: val *= apk[m][1]
    a[n] = val
# validate: Euler product / Dirichlet series vs AFE at s = 2
s2 = mp.mpf(2)
direct = mp.nsum(lambda n: a[int(n)]/n**2, [1, NMAX]) if False else sum(mp.mpf(a[n])/n**2 for n in range(1, NMAX+1))
X = [2*mp.pi*n/mp.sqrt(23) for n in range(NMAX+1)]
def Lam(s):
    return sum(a[n]*(X[n]**(-s)*mp.gammainc(s, X[n]) + X[n]**(-(1-s))*mp.gammainc(1-s, X[n])) for n in range(1, NMAX+1) if a[n] != 0)
afe2 = Lam(s2) / ((mp.sqrt(23)/(2*mp.pi))**s2 * mp.gamma(s2))
print(f"check L(2): Dirichlet series {mp.nstr(direct,12)}  AFE {mp.nstr(afe2,12)}")
# scan the critical line
ts = np.arange(0.05, TMAX, 0.05); vals = []
for t in ts:
    v = Lam(mp.mpc(0.5, t)); vals.append(float(mp.re(v)*mp.exp(mp.pi*t/2)))
    if abs(float(mp.im(v))) > 1e-8*max(1e-30, abs(float(mp.re(v)))) + 1e-20 and t < 0.2:
        print("warning: imaginary part not small", t, v)
zeros = []
for i in range(len(ts)-1):
    if vals[i] == 0 or vals[i]*vals[i+1] < 0:
        z = mp.findroot(lambda t: mp.re(Lam(mp.mpc(0.5, t))), (ts[i], ts[i+1]), solver='anderson')
        zeros.append(float(z))
print(f"zeros of L(s,rho) on Re s = 1/2 with 0 < t < {TMAX}: {len(zeros)}")
print("first:", [round(z, 6) for z in zeros[:8]])
np.savetxt('artin23_zeros.txt', np.array(zeros))
