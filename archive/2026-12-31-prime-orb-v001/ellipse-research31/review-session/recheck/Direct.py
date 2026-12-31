"""Uniform low-height guard for the second-root optimization.
Pure real-axis Mellin quadrature. No spectrum, upper root or model error inputs.
The certificate follows the independent quadrature proof in ../quadrature.
"""
from pathlib import Path
from flint import arb,acb,ctx
import hashlib,json
assert __debug__
ctx.dps=224
d=Path(__file__).resolve().parent
pi=arb.pi()
m,L,B,Tmax=351,315,6,153
h=arb(1)/m
# Evaluate F at every integer T from zero through 153. Horner in exp(-2 i y).
sums=[acb(0) for _ in range(Tmax+1)]
for k in range(-m*L,m*B+1):
    y=h*k
    t=y.exp()
    p=acb(0,-2*y).exp()
    base=((t/t.cosh())**2).log1p()*(-y/2).exp()
    v=acb(base)
    for j in range(Tmax+1):
        sums[j]+=v
        v*=p
r=arb(B).exp()
left=arb(2)/3*(-arb(3)*L/2).exp()
right=(2*r+1)*(-2*r).exp()
def emit(T,z):
    strip=16*(arb(T)/2).exp()/((pi*m/2).exp()-1)
    e=arb(0,(left+right+strip).abs_upper())
    s=acb(arb(1)/4,T)
    f=(2*s*(pi*s).sin()/pi)*(h*z+acb(e,e))
    v=[f.real.str(208,more=True),f.imag.str(208,more=True)]
    ff=acb(*v)
    assert ff.contains(f) and abs(ff)>0 and ff.rad()<abs(ff)*arb(10)**(-60)
    return dict(T=T,value=v,rel=(ff.rad()/abs(ff)).str(7))
print(json.dumps(dict(source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    m=m,L=L,B=B,ctx_dps=ctx.dps,readings=[emit(t,z) for t,z in enumerate(sums)]),indent=2))
