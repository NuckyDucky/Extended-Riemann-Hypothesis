"""Top-down data for the one-J cap (rational field, g = 1).
sample(Y) = sum_{Y e^-h < p <= Y} (p-1) log p / p^2 - h   (dLog from OpenAI Primes, mass = 1 over Q)
E(Y) = sqrt(Y) * sample(Y). The cap needs the positive cylinder volume P of the
sample to be small; P <= X^(-1/2) * b * 4 log b * sup E+ (see CAP-PAINT.md).
Predicted prime-square bias: E ~ -2(e^(h/2)-1) on average."""
import numpy as np, math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2*10**8
h = 0.25
s = np.ones(N+1, dtype=bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
p = np.nonzero(s)[0].astype(np.float64)
w = (p-1)*np.log(p)/p**2
C = np.concatenate([[0.0], np.cumsum(w)])
def S(Y):  # sum over p <= Y
    return C[np.searchsorted(p, Y, side='right')]
Ys = np.exp(np.linspace(math.log(1e4), math.log(N), 20000))
samp = S(Ys) - S(Ys*math.exp(-h)) - h
E = np.sqrt(Ys)*samp
print(f"N={N:.3g} h={h} primes={len(p)}")
print(f"predicted square bias {-2*(math.exp(h/2)-1):+.4f}")
for lo, hi in [(1e4,1e5),(1e5,1e6),(1e6,1e7),(1e7,1e8),(1e8,N)]:
    m = (Ys>=lo)&(Ys<hi)
    if m.sum()==0: continue
    e = E[m]; lg = np.log(Ys[m])
    print(f"Y in [{lo:.0e},{hi:.0e}): mean E {e.mean():+.4f}  max E {e.max():+.4f}  min E {e.min():+.4f}  "
          f"frac>0 {np.mean(e>0):.3f}  max E/log^2Y {np.max(e/lg**2):+.5f}  pos-vol/neg-vol {np.sum(np.maximum(e,0))/np.sum(np.maximum(-e,0)):.3f}")
