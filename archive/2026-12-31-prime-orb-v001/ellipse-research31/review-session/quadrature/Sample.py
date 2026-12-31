"""Real-axis samples only. No spectral data or recovery code is imported."""
from pathlib import Path
import json
import sys
from time import perf_counter
import flint
from flint import arb, acb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")
ctx.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 208
m = int(sys.argv[2]) if len(sys.argv) > 2 else 300
a = int(sys.argv[3]) if len(sys.argv) > 3 else 270
b = 6
heights = list(range(100,104))
assert m > 0 and a > 0
start = perf_counter()
h = arb(1)/m
pi = arb.pi()
sums = [acb(0) for _ in heights]
for j in range(-a*m,b*m+1):
    y = h*j
    x = y.exp()
    w = x / x.cosh()
    g = (w*w).log1p() * (-y/2).exp()
    step = acb(0,-2*y).exp()
    value = acb(0,-200*y).exp() * g
    for k in range(4):
        sums[k] += value
        value *= step

def ball(z):
    # Outward-rounded real and imaginary decimal balls, safe to reload.
    out = [z.real.str(ctx.dps),z.imag.str(ctx.dps)]
    assert acb(*out).contains(z)
    return out

def upper(u):
    return u.abs_upper().str(18)

def reading(T, finite):
    R = arb(b).exp()
    left = arb(2)/3 * (-3*arb(a)/2).exp()
    right = (2*R+1)*(-2*R).exp()
    strip = 16*(arb(T)/2).exp()/((pi*m/2).exp()-1)
    e = (left + right + strip).abs_upper()
    delta = arb(0,e)
    s = acb(arb(1)/4,T)
    scale = 2*s*(pi*s).sin()/pi
    val = scale * (h*finite + acb(delta,delta))
    enc = ball(val)
    final = acb(*enc)
    assert final.is_finite() and abs(final)>0
    rel = final.rad()/abs(final)
    assert rel < arb(10)**-60
    print(T,final.str(15),"relative radius",upper(rel))
    return dict(T=T, value=enc, relative_radius=upper(rel),
                bound_before_scale=dict(arithmetic=upper((h*finite).rad()),
                 strip=upper(strip), left=upper(left), right=upper(right)),
                abs_scale=upper(abs(scale)))

data = dict(python_flint=flint.__version__,dps=ctx.dps,m=m,a=a,b=b,
            count=(a+b)*m+1, readings=[reading(T,S) for T,S in zip(heights,sums)])
data['seconds'] = round(perf_counter()-start,3)
out = Path(__file__).with_name(f"Samples{m}.json")
out.write_text(json.dumps(data,indent=2)+"\n",encoding='ascii')
print(out, data['seconds'], 'seconds')

