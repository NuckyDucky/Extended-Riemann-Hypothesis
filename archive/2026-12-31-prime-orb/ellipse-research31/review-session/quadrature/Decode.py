"""Compute UnitGrid31 ratios from saved real-axis quadratures, no root input."""
from pathlib import Path
import json
from flint import arb, acb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")
ctx.dps = 280
path = Path(__file__).resolve().parent
I = acb(0,1)

def decode(F,n):
    def H(r,k):
        if not r:
            return acb(1)
        if r == 1:
            return F[k]
        assert r == 2
        return F[k]*F[k+2]-F[k+1]*F[k+1]
    blocks = [H(n+1,1),H(n+1,0),H(n,1),H(n,0)]
    assert all(z.is_finite() and abs(z)>0 for z in blocks)
    a,b,c,d = blocks
    node = (a/b)/(c/d)
    center = 2*I*(arb.pi()*(n+1)).log()
    raw = node*center.exp()
    assert raw.real>0 or abs(raw.imag)>0
    answer = ((raw.log(analytic=True)-center)/(-2*I)).exp()
    assert answer.is_finite()
    print("  index",n,answer.str(26),"radius",answer.rad().str(10))
    return dict(value=ball(answer),node=ball(node),
                log_argument=ball(raw),blocks=[ball(z) for z in blocks])

def ball(z):
    out = [z.real.str(ctx.dps,more=True), z.imag.str(ctx.dps,more=True)]
    assert acb(*out).contains(z)
    return out

def read(m):
    data = json.loads((path/f"Samples{m}.json").read_text(encoding="ascii"))
    assert data["m"] == m
    assert [d['T'] for d in data['readings']] == list(range(100,104))
    return [acb(*d['value']) for d in data['readings']]

def inflate(z,p):
    dx = arb(0,(abs(z)*arb(10)**(-p)).abs_upper())
    return z+acb(dx,dx)

def run():
    low, high = read(300),read(360)
    assert all(x.contains(y) for x,y in zip(low,high))
    assert all(z.rad() < abs(z)*arb(10)**-89 for z in low)
    assert all(z.rad() < abs(z)*arb(10)**-128 for z in high)
    results = {}
    for m, F in [(300,low),(360,high)]:
        print("Grid",m)
        rows = []
        for n,p in [(0,16),(1,40)]:
            samples = F[:2*n+2]
            clean = decode(samples,n)
            noisy = decode([inflate(z,p) for z in samples],n)
            rows.append(dict(index=n,N=100,clean=clean,relative_noise_exponent=p,noisy=noisy))
        results[str(m)] = rows
    (path/"Decoded.json").write_text(json.dumps(results,indent=2)+"\n",encoding="ascii")
if __name__ == '__main__':
    run()

