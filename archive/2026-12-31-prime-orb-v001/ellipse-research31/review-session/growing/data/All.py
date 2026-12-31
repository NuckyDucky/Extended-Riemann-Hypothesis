"""Real Mellin integral, with the left end of the discrete sum done exactly
for the first K-1 Taylor terms. One thread. Run independently of Verify.py.
"""
from pathlib import Path
from math import factorial
import hashlib
import json
from flint import arb, acb, arb_series, ctx, __version__

if not __debug__:
    raise RuntimeError("Enable Python assertions")
ctx.dps = 700
ctx.threads = 1
m, L, B, K, Tmax = 1000, 6, 7, 145, 320
h = arb(1)/m
pi = arb.pi()
ctx.cap = K

# cosh(sqrt(t))^2 = (1+cosh(2 sqrt(t)))/2
base = [arb(1)] + [arb(2**(2*j-1))/factorial(2*j) for j in range(1,K)]
series = arb_series(base)
coeff = (series+arb_series([0,1])).log()-series.log()
assert coeff[0]==0 and coeff[1].contains(1)
assert coeff[2].contains(arb(-3)/2) and coeff[3].contains(2)
for j in range(1,K):
    assert abs(coeff[j]) < 4**j

# alpha_j=2*j-1/2. The finite geometric-tail terms are
# c_j exp(-L alpha_j + 2 i T L) / (exp(h alpha_j - 2 i T h)-1).
terms = []
for j in range(1,K):
    alpha = arb(2*j)-arb(1)/2
    terms.append((coeff[j]*(-L*alpha).exp(),(h*alpha).exp()))

def left_tail(T):
    shift = acb(0,-2*h*T).exp()
    phase = acb(0,2*T*L).exp()
    return phase*sum((u/(v*shift-1) for u,v in terms),acb(0))

sums = [left_tail(T) for T in range(Tmax+1)]
for k in range(-m*L,m*B+1):
    y = h*k
    x = y.exp()
    z = x/x.cosh()
    step = acb(0,-2*y).exp()
    f = acb((z*z).log1p()*(-y/2).exp())
    for T in range(Tmax+1):
        sums[T] += f
        f *= step

alpha = arb(2*K)-arb(1)/2
left = 4**K*(-alpha*L).exp()/(alpha*(1-4*arb(-2*L).exp()))
R = arb(B).exp()
right = (2*R+1)*(-2*R).exp()
strip_base = 16/((pi*m/2).exp()-1)
def emit(T,z):
    strip = strip_base*(arb(T)/2).exp()
    e = arb(0,(strip+left+right).abs_upper())
    s = acb(arb(1)/4,T)
    f = (2*s*(pi*s).sin()/pi)*(h*z+acb(e,e))
    assert f.is_finite() and abs(f)>0
    value = [f.real.str(640,more=True),f.imag.str(640,more=True)]
    ff = acb(*value)
    assert ff.contains(f)
    assert ff.rad()<arb(10)**(-155)
    if T<=153:
        assert ff.rad()<arb(10)**(-340)
    return dict(T=T,value=value,rel=(ff.rad()/abs(ff)).str(10))

rows = [emit(t,z) for t,z in enumerate(sums)]
data = dict(source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            m=m,L=L,B=B,K=K,ctx_dps=ctx.dps,flint=__version__,
            readings=rows)
out = Path(__file__).with_name("All.json")
out.write_text(json.dumps(data,indent=2)+"\n",encoding="ascii")
print(out,len(rows),hashlib.sha256(out.read_bytes()).hexdigest())

