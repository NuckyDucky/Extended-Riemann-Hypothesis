"""Generate three hidden removals and two equal-radius non-sites, outside Blind.py."""
from pathlib import Path
import hashlib,json,sys
sys.dont_write_bytecode=True
from flint import acb, arb, ctx, __version__
from Blind import estimate
assert __debug__
ctx.dps=int(sys.argv[1])
ctx.threads=1
assert ctx.dps in (640,760)
base=Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
src=base.parent/'data'/'All.json'
assert sha(src)=="0994d52583a25ad3d824fa9d65974a8f5d23b9ad9dd1f247d685635c710b4278"
data=json.loads(src.read_text(encoding="ascii"))
assert data['source']==sha(src.with_suffix('.py'))
assert [d['T'] for d in data['readings']]==list(range(321))
f=[acb(*d['value']) for d in data["readings"]]
I=acb(0,1)

def site(level):
    def geometry(y):
        a=(-y/y.sinh()).acos()
        x=y.cosh()*a.sin()
        return x+a-arb.pi()*(level+arb(3)/2),x
    lo,hi=arb(1),arb(5)
    for _ in range(ctx.prec-90):
        mid=(lo+hi)/2
        v=geometry(mid)[0]
        if v<0: lo=mid
        elif v>0: hi=mid
        else: raise ArithmeticError("ambiguous sign")
    assert geometry(lo)[0]<0<geometry(hi)[0]
    t=lo.union(hi)
    q=(2*I*acb(geometry(t)[1],t).log(analytic=True)).exp()
    assert q.rad()<arb("1e-590")
    return q

def stream(zero):
    return [(2+I)*(x-(f[k-1]/zero if k else acb(0)))+
        (10**6*acb(k+1,1-k) if k in (0,1,5,11) else acb(0))
        for k,x in enumerate(f)]

cases=[("A",site(2)),("B",-site(0)),("C",site(0)),("D",site(1)),("E",-site(2))]
out=[]
for case,q in cases:
    values=stream(q)
    for M in (203,320):
        row=estimate(values[:M+1])
        print(case,M,[x['label'] for x in row['leading']],row['label'],row['gram_defect'])
        out.append(dict(case=case,**row))
result=dict(files={f:sha(base/f) for f in ("Cases.py","Blind.py","../data/All.json")},
    flint=__version__,dps=ctx.dps,trials=out)
(base/f"Run{ctx.dps}.json").write_text(json.dumps(result,indent=2)+"\n",encoding="ascii")

