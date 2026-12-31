"""Equal-weight complete-prefix experiment with an unknown causal calibration."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import hashlib, json
from flint import __version__, acb, arb, acb_mat, acb_poly, ctx
assert __debug__
here = Path(__file__).resolve().parent
base = here.parent
sys.path.insert(0,str(base))
from Causal import prep, adj, F
ctx.threads = 1
ctx.dps = int(sys.argv[1]) if len(sys.argv)>1 else 640
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
pins = {
    "Unit.py":"e0a81f9d47e0862c5bbc4d0f63be1f461c23499242aeadedfb638cf91fc58b4b",
    "Causal.py":"9ee2f86a40f676d4e3224cf16ef6cf678b4e1c5958f93932beae66d4d7ad533a",
    "data/All.json":"0994d52583a25ad3d824fa9d65974a8f5d23b9ad9dd1f247d685635c710b4278",
}
assert all(sha(base/name)==h for name,h in pins.items())
assert len(F)==321 and ctx.dps in (640,760)
I = acb(0,1)
def serial(z):
    pair = [z.real.str(120,more=True),z.imag.str(120,more=True)]
    assert acb(*pair).contains(z)
    return pair

def measure(source,gain,lag,edited):
    out=[]
    for k,f in enumerate(source):
        b=acb(10**6*(k+1),10**6*(1-k)) if k in edited else acb(0)
        out.append(gain*f + (lag*source[k-1] if k else acb(0)) + b)
    return out

def estimate(data,r):
    """Only the measurement vector and degree enter. No calibration or reference."""
    M=len(data)-1
    X=acb_mat([[data[k-r+j] if k-r+j>=0 else acb(0) for j in range(r)] for k in range(M+1)])
    v=acb_mat([[-z] for z in data])
    T,b,eye=prep(X,v)
    W=X*T
    gram=adj(W)*W
    defect=max(sum(abs(x) for x in row).abs_upper() for row in (gram-eye).tolist())
    assert defect<arb(".001")
    p=X*b-v
    y=gram.solve(-adj(W)*p,algorithm='precond')
    Q=acb_poly([acb(1)]+(b+T*y).entries()[::-1])
    P=acb_poly((p+W*y).entries())
    direct=Q*acb_poly(data)
    assert all(direct[k].overlaps(P[k]) for k in range(M+1))
    if r==2:
        # Closed formula independent of the original fitter's polynomial solver.
        disc=Q[1]**2-4*Q[2]
        assert abs(disc)>0 and abs(Q[2])>0
        h=disc.sqrt(analytic=True)
        roots=[(-Q[1]+s*h)/(2*Q[2]) for s in (-1,1)]
    else:
        roots=Q.roots(tol=arb(10)**-153,maxprec=ctx.prec*2)
    assert len(roots)==r
    assert all(Q(t).contains(0) and abs(Q.derivative()(t))>0 for t in roots)
    assert all(abs(t-u)>0 for k,t in enumerate(roots) for u in roots[:k])
    inner,outer=arb(2)/5,arb(1)/2
    def means(R):
        assert all(abs(t)<R or R<abs(t) for t in roots)
        inside=[t for t in roots if abs(t)<R]
        # Inner and outer means along each circle by residues of K/q and K.
        mk=P[0]+sum((P(t)/(t*Q.derivative()(t)) for t in inside),acb(0))
        mq=sum((P(t)/Q.derivative()(t) for t in inside),acb(0))
        return mk,mq,inside
    i0,i1,small=means(inner)
    o0,o1,big=means(outer)
    assert len(small)==1 and len(big)==2
    t=next(w for w in big if inner<abs(w))
    J0,J1=i0-o0,i1-o1
    assert abs(J0)>0 and abs(J1)>0
    z=J0/J1
    assert z.overlaps(1/t)
    C=2*I*(2*arb.pi()).log()
    rotated=z*C.exp()
    assert rotated.real>0
    phase=((rotated.log(analytic=True)-C)/(-2*I)).exp()
    naive=1/(J0**2)
    return dict(M=M,r=r,defect=defect.str(13),head=serial(data[0]),K_in=serial(i0),K_out=serial(o0),
          qK_in=serial(i1),qK_out=serial(o1),jump_K=serial(J0),jump_qK=serial(J1),
          response=serial(z),isolated_pole=serial(t),phase=serial(phase),
          naive=serial(naive))

def reference():
    # Independent bracket, only called once all fits are complete.
    def x(t):
        return t.cosh()*(1-(t/t.sinh())**2).sqrt()
    def test(t):
        return x(t)+(t/t.sinh()).asin()-2*arb.pi()
    lo,hi=arb(2),arb(3)
    for _ in range(560):
        mid=(lo+hi)/2
        if test(mid)<0:lo=mid
        elif test(mid)>0:hi=mid
        else:raise ArithmeticError("inconclusive bracket")
    assert test(lo)<0<test(hi)
    h=lo.union(hi)
    u=acb(x(h),h)
    assert (u.cos()-u).contains(0)
    return u

def score(row,U):
    v=acb(*row['phase'])
    w=acb(*row['naive'])
    dist,wrong=abs(v-U),abs(w-U)
    f=abs(v.cos()-v)
    df=abs(-v.sin()-1)
    assert 0<f and 0<df and dist>0
    radius=arb("1.001")*f/df
    assert radius<arb("1e-5") and dist<radius
    assert f+(abs(v.imag)+radius).cosh()*radius**2/2 < df*radius
    if row['stream']!='clean':
        assert wrong>1 and abs(w.cos()-w)>arb('.1')
    row.update(phase_error=dist.str(19),naive_error=wrong.str(19),
               cosine_residual=f.str(19),naive_residual=abs(w.cos()-w).str(19),
               unique_cosine_radius=radius.str(19))

def main():
    cases = {
        'clean':(1,0,()),
        'gain':(2+I,0,()),
        'lag_and_edits':(2+I,1-I,(0,1,5,11))
    }
    streams = {name:measure(F,*args) for name,args in cases.items()}
    rows = []
    for M,r in [(100,2),(203,2),(320,2),(203,10),(320,10)]:
        subset={}
        for name,data in streams.items():
            trial=estimate(data[:M+1],r)
            trial['stream']=name
            rows.append(trial)
            subset[name]=trial
        for key,scale in [('response',1),('phase',1),('jump_K',2+I),('jump_qK',2+I),('naive',1/(2+I)**2)]:
            assert (scale*acb(*subset['clean'][key])).overlaps(acb(*subset['gain'][key]))
    u=reference()
    for row in rows:
        score(row,u)
        print(row['M'],row['r'],row['stream'],row['phase_error'],row['naive_error'])
    output=dict(dps=ctx.dps,flint=__version__,script=sha(Path(__file__)),inputs=pins,
        target=serial(u),trials=rows)
    (here/f"Results{ctx.dps}.json").write_text(json.dumps(output,indent=2)+"\n",encoding="ascii")
if __name__=='__main__':
    main()

