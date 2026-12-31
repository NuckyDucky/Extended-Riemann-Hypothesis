"""Order one radius diagnostics using all 154 independent quadrature enclosures."""
from Prefix import arb,acb,ctx,I,eps,sha,source,F,refs,json,Path,show,up
if not __debug__:raise RuntimeError
def rows(V,R):
    num=acb(0); den=arb(0)
    J=arb(0)
    out={}
    for H in range(1,len(V)):
        x,y=V[H-1],V[H]
        w=R**(-2*(H-1))
        num+=w*y*x.conjugate()
        den+=w*abs(x)**2
        u=num/den
        g=y-u*x
        # Recompute the positive sum, avoiding a nearly equal difference.
        if H in [23,24,49,50,74,75,99,100,124,125,152,153]:
            J=sum(abs(V[k+1]-u*V[k])**2/R**(2*k) for k in range(H))
            dJ=w*abs(g)**2/(1-w*abs(x)**2/den)
            out[H]=(g,J,dJ)
    return out
def decode(a):
    C=2*I*(2*arb.pi()).log()
    arg=a*C.exp()
    assert arg.real>0
    return ((arg.log(analytic=True)-C)/(-2*I)).exp()
def test(tau,target):
    R=(target.arg()*2).exp() if tau=='critical' else arb(tau).exp()
    actual=rows(F,R)
    noise=[]
    for x in F:
        rad=arb(0,(eps*abs(x)).abs_upper())
        noise.append(x+acb(rad,rad))
    stressed=rows(noise,R)
    at=[]
    for H in (24,50,75,100,125,153):
        z=actual[H][0]/actual[H-1][0]
        y=decode(z)
        e=stressed[H][0]/stressed[H-1][0]
        yh=decode(e)
        J=actual[H][1]
        dJ=actual[H][2]
        assert dJ.overlaps(J-actual[H-1][1])
        at.append(dict(H=H,J=show(J),J_over_H=show(J/H),increment=show(dJ),
                       radial_from_increment_ratio=show(R*(dJ/actual[H-1][2]).sqrt()),
                       radial_from_energy_ratio=show(R*(J/actual[H-1][1]).sqrt()),
                       error=show(abs(y-target)),stress_error_bound=up(abs(yh-target))))
    return dict(logR=tau,rows=at)
def entrypoint():
    target=acb(*next(row['reference'] for row in json.loads(refs.read_text()) if row['index']==1))
    first=acb(*next(row['reference'] for row in json.loads(refs.read_text()) if row['index']==0))
    zs=[(-2*I*u.log()).exp() for u in (first,target)]
    predicted=abs(zs[0]-zs[1])**2/abs(target)
    results=[test(tau,target) for tau in ['0','0.6','0.8','critical','0.9','1.0']]
    print(json.dumps(dict(dps=ctx.dps,script=sha(Path(__file__)),source=sha(source),
         inputs=sha(refs),critical_logR=show(target.arg()*2),critical_R=show(abs(zs[1])),
         critical_slope=show(predicted),sweeps=results),indent=2))
if __name__=='__main__':entrypoint()
