"""Pointwise check of the Q8 cylinder readings against the 13 lowest zeros of L(s, rho) (t < 12, q8_lfunction.py).
Prediction (GRH): S(Y) = +(e^{h/2}-1) [nu = -1, no central zero, W = +1]  -  sum_gamma Y^{i gamma}(1 - e^{h/2} e^{-i h gamma})/(i gamma - 1/2),
with gamma over +- the 13 ordinates. The tail above t = 12 is left out, so the residual RMS should be about
sqrt((1+e^h)/pi * (2(log(T/2pi)+1) + log 2304)/T) = 1.04 at h = 1."""
import sys, math, numpy as np
sys.argv = ['q8_readings.py', sys.argv[1] if len(sys.argv) > 1 else '1000000000']
exec(open('q8_readings.py').read().split('pf = p.astype(float)')[0])
g = np.array([1.5045, 2.7601, 3.6201, 4.6863, 5.3718, 6.3606, 7.0389, 7.8824, 8.6043, 9.4251, 9.9854, 10.9754, 11.3772])
g = np.concatenate([g, -g])
pf = p.astype(float); w = (pf-1)*np.log(pf)/pf**2
C = np.concatenate([[0.0], np.cumsum(chi*w)])
rng = np.random.default_rng(9); N = int(sys.argv[1])
Y = np.exp(rng.uniform(math.log(N/1000), math.log(N), 300000)); h = 1.0
hi = np.searchsorted(pf, Y, side='right'); lo = np.searchsorted(pf, Y*math.exp(-h), side='right')
S = np.sqrt(Y)*(C[hi] - C[lo])
coef = (1 - math.exp(h/2)*np.exp(-1j*h*g))/(1j*g - 0.5)
P = (math.exp(h/2) - 1) - np.real(np.exp(1j*np.outer(np.log(Y), g)) @ coef)
print(f"h = 1: corr(data, pred) = {np.corrcoef(S, P)[0,1]:+.3f}; RMS data {np.sqrt(np.mean(S**2)):.3f}; RMS residual {np.sqrt(np.mean((S-P)**2)):.3f} (tail estimate 1.04)")
edges = np.exp(np.linspace(math.log(N/1000), math.log(N), 13))
print(" quarter-decade bin             mean data   mean pred (13 zeros)")
for a_, b_ in zip(edges[:-1], edges[1:]):
    s = (Y >= a_) & (Y < b_)
    print(f"  [{a_:.2e}, {b_:.2e})   {S[s].mean():+7.3f}     {P[s].mean():+7.3f}")
print(f" three-decade average: data {S.mean():+.3f}, pred {P.mean():+.3f}; prime-square term alone +{math.exp(.5)-1:.3f}")
