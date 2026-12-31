"""First full quaternion cancellation. python -B Full.py with python-flint 0.9.0."""
from flint import arb,arb_mat,ctx
from pathlib import Path
from FirstFailure import upper
import json,sys
if not __debug__: raise RuntimeError("Assertions required")
J=23432169134926
N=382168939937893
def run(dps,steps):
    ctx.dps=dps
    a,b=1/arb.pi(),1/arb(1).exp()
    k=(a+b)/(b-a)
    ids=[0,15,J,N-1]
    t={i:2*(b-a)*abs(upper(i,steps)[0]).log() for i in ids+[N,14,16,J-1,J+1]}
    x={i:v-t[0] for i,v in t.items()}
    x[0]=arb(0)
    def v(z):return [z.cos(),z.sin(),(k*z).cos(),(k*z).sin()]
    rows=[v(x[i]) for i in ids]
    def solve(m,y):
        M=arb_mat(m)
        assert abs(M.det())>0
        return list(M.solve(arb_mat([[b] for b in y])).entries())
    A,C,B,h=solve([[p,r,s,-1] for p,q,r,s in rows],[-q for p,q,r,s in rows])
    D=[A,arb(1),C,B]
    DD=sum(z*z for z in D)
    def f(z):return sum(p*q for p,q in zip(D,v(z)))
    def g(z):return z.cos()-A*z.sin()+k*(B*(k*z).cos()-C*(k*z).sin())
    def j(z):return -z.sin()-A*z.cos()-k*k*(C*(k*z).cos()+B*(k*z).sin())
    assert arb('8.25e-17')<h<arb('8.26e-17')
    assert arb('3.28')<x[N-1]<x[N]<arb('3.331') and f(x[N])<0
    for i in ids:assert f(x[i]).overlaps(h)
    for i,l,r in [(15,240,300),(J,3010,3090)]:
        assert arb(l)/1000<x[i-1]<x[i]<x[i+1]<arb(r)/1000
        for n in (i-1,i+1):assert f(x[n])-h>arb('2.9e-28')
    # Inclusive intervals. Strict convexity plus the two nearest discrete
    # neighbours excludes all remaining points in each convex interval.
    for lo,hi,F in [(0,50,g),(50,240,lambda z:f(z)-h),(240,300,j),
                    (300,3010,lambda z:f(z)-h),(3010,3090,j),
                    (3090,3280,lambda z:f(z)-h),(3280,3331,lambda z:-g(z))]:
        for i in range(lo,hi):
            z=arb(i).union(arb(i+1))/1000
            assert F(z)>0,(i,F(z))
    proj=solve(list(map(list,zip(*rows))),[h*z/DD for z in D])
    null=solve(list(map(list,zip(*(r+[1] for r in rows+[v(x[N])])))),[0,0,0,0,1])
    for weights in (proj,null):
        assert all(z>0 for z in weights) and sum(weights).contains(1)
    E=h*h/(2*DD)
    assert arb('3.25305566e-33')<E<arb('3.25305568e-33')
    return dict(dps=dps,steps=steps,first=N+1,indices=ids+[N],D=list(map(str,D)),h=str(h),
        energy=str(E),projection=list(map(str,proj)),null=list(map(str,null)),
        neighbors=[str(f(x[i])-h) for i in (14,16,J-1,J+1,N)],cells=3331)
if __name__=='__main__':
    a,b=run(95,210),run(155,345)
    for key in ['h','energy','D','projection','null','neighbors']:
        def seq(y):return y if isinstance(y,list) else [y]
        assert all(arb(u).overlaps(arb(w)) for u,w in zip(seq(a[key]),seq(b[key])))
    path=Path(__file__).with_suffix('.json')
    out=(json.dumps([a,b],indent=2)+'\n').encode()
    if '--write' in sys.argv:
        assert not path.exists()
        path.write_bytes(out)
    assert path.read_bytes()==out
    print(b['first'],b['energy'][:33],[float(arb(v)) for v in b['null']])
