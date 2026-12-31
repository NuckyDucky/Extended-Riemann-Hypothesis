"""Positive vectors giving identical first and second harmonics.
The defining coefficients solve the exact real system. Arb verifies that the
system is nonsingular, both vectors are positive and the third harmonic differs.
"""
from flint import arb,arb_mat,ctx
from pathlib import Path
import runpy,json,sys,hashlib
if not __debug__:raise RuntimeError('Assertions must be on')
src=Path(__file__).with_name('PrimeExample.py')
ns=runpy.run_path(str(src))
def test(dps):
    ctx.dps=dps
    info=ns['primes']()
    weights={p:ns['weight'](p) for p in info}
    theta={p:2*arb.pi()*(p/arb(12000).sqrt()).log()/(3*(arb(500)/24).log()) for p in info}
    pts=[p for p,s in info.items() if s['slot']=='a' and s['twice'][0]]
    assert pts==[127,139,193,397,487]
    assert all(info[p]['twice'][1]==0 for p in pts)
    mat=arb_mat([[ns['legs'](info,p,0)*getattr(k*theta[p],h)() for p in pts]
                   for k in (1,2) for h in ('cos','sin')]+[[1]*5])
    assert mat.det()>arb('0.00733')
    q=mat.solve(arb_mat([[0],[0],[0],[0],[1]]))
    v={p:q[i,0] for i,p in enumerate(pts)}
    assert sum(v.values()).contains(1)
    blocks=ns['partitions'](info,False)
    lo={p:w-v.get(p,arb(0))/100 for p,w in weights.items()}
    hi={p:w+v.get(p,arb(0))/100 for p,w in weights.items()}
    for a in (lo,hi):assert all(x>0 for x in a.values())
    assert (sum(hi.values())-sum(lo.values())).overlaps(arb(1)/50)
    left=ns['measurements'](info,blocks,theta,lo)
    right=ns['measurements'](info,blocks,theta,hi)
    for key,val in left.items():
        if key!=('a',0,3):assert val.overlaps(right[key])
    third=abs(left['a',0,3]-right['a',0,3])
    assert third>0
    for a,z in ((lo,left),(hi,right)):
        out,_=ns['decode'](info,blocks,theta,z)
        assert all(out[p].overlaps(a[p]) and abs(out[p]-a[p])<arb(10)**(22-dps) for p in info)
    return dict(dps=dps,primes=pts,det=str(mat.det()),q=[str(v[p]) for p in pts],
                min_weight=str(min(min(lo.values()),min(hi.values()))),lower=str(sum(lo.values())),
                upper=str(sum(hi.values())),third=str(third))
if __name__=='__main__':
    a,b=test(62),test(107)
    for k in ('det','min_weight','lower','upper','third'):
        assert arb(a[k]).overlaps(arb(b[k]))
        print(k,b[k][:30])
    blob=(json.dumps([a,b],indent=2)+'\n').encode()
    path=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:
        if path.exists() and path.stat().st_nlink!=1:raise ValueError(path)
        path.write_bytes(blob)
    assert path.read_bytes()==blob
    print(hashlib.sha256(blob).hexdigest())
