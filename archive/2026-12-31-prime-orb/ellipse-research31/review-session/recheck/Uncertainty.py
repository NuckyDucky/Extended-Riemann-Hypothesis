"""Separate numerical radius, deterministic finite-window error and sensitivity.
The true Mellin data and decoded values are enclosed without target root input.
The final check uses the root equation and a separate reference enclosure."""
from pathlib import Path
from flint import acb,arb,ctx
import json,sys,hashlib
assert __debug__
ctx.dps=int(sys.argv[1]) if len(sys.argv)>1 else 340
p=Path(__file__).resolve().parent
q=p.parent/'quadrature'
files=[q/'Samples360.json',q/'Samples480.json',q/'Errors.json']
load=lambda f:json.loads(f.read_text(encoding='ascii'))
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
obs={int(v['T']):acb(*v['value']) for file in files[:2] for v in load(file)['readings']}
I=acb(0,1)
C=2*I*(2*arb.pi()).log()
def ratio(v):
    x,y,z,t=v
    return (x/y)*(y*t-z*z)/(x*z-y*y)
def decode(Z):
    arg=Z*C.exp()
    assert abs(arg.imag)>0 or arg.real>0
    return ((arg.log(analytic=True)-C)/(-2*I)).exp()
def upper(t):
    k=int((-t.log()/arb(10).log()).lower().floor().unique_fmpz())
    assert t<arb(10)**(-k)
    return dict(enclosure=t.str(11),below_ten_to_minus=k)
def least_digits(F,limit,all_tags):
    x,y,z,t=F
    Z=ratio(F); Y=decode(Z)
    a=x*z/(x*z-y*y)
    b=y*t/(y*t-z*z)
    margin=arb.pi()-abs((Z*C.exp()).arg())
    def bound(d):
        eps=arb(10)**(-d)
        if all_tags:
            E=[abs(v)+abs(1-v) for v in (a,b)]
            B=[(2*eps+eps**2)*v for v in E]
            if not all(v<1 for v in B): return None
            if not margin>2*eps.asin()+sum(v.asin() for v in B): return None
            L=eps*sum(abs(v) for v in (1-a,b+2*a-3,2-2*b-a,b))
            Q=eps**2*sum(E)+sum(v*v/(2*(1-v)) for v in B)+eps**2/(1-eps)
        else:
            L=eps*abs(b)
            if not L<1 or not margin>L.asin(): return None
            Q=L*L/(2*(1-L))
        D=(L+Q)/2
        loss=abs(Y)*(Q+D**2*D.exp())/2
        size=abs(Y)*L/2
        return size-loss,size+loss
    for d in range(1,161):
        w=bound(d)
        if w and w[1]<limit:
            prev=bound(d-1)
            assert prev and prev[0]>limit
            return dict(digits=d,upper=w[1].str(12),previous_lower=prev[0].str(12))
    raise ArithmeticError
def trial(N):
    F=[obs[N+k] for k in range(4)]
    x,y,z,t=F
    Z=ratio(F)
    Y=decode(Z)
    assert abs(Y)>6
    radii=[f.rad()/abs(f) for f in F]
    # Sum safely dominates the maximum. For these samples the ball comparisons
    # are strict and determine the actual largest individual relative radius.
    r=max(radii,key=float)
    assert all(k is r or r>k for k in radii)
    a=x*z/(x*z-y*y)
    b=y*t/(y*t-z*z)
    eps=arb(10)**-40
    # Common factor and a geometric error progression with the same tolerance.
    c=1+eps/2
    beta=eps/2
    logerrors=[(arb(j)-arb(3)/2)*beta for j in range(4)]
    assert all(abs(g.expm1())<eps for g in logerrors)
    assert ratio([c*f for f in F]).overlaps(Z)
    assert ratio([f*g.exp() for f,g in zip(F,logerrors)]).overlaps(Z*beta.exp())
    smooth=2*abs(Y)*abs((beta/4).sin())
    # An independent complex error vector tests the curvature identity.
    b0,b1,b2,b3=[acb(eps*arb(str(r)),eps*arb(str(i))) for r,i in [(0.4,-0.2),(-0.25,0.1),(0.4,0.18),(-0.3,-0.6)]]
    r0=b2-2*b1+b0
    r1=b3-2*b2+b1
    num=1+(1-b)*(-r1).expm1()
    den=1+(1-a)*(-r0).expm1()
    if abs(den)>0:
        adjusted=Z*(b3-b2).exp()*num/den
        direct=ratio([f*k.exp() for f,k in zip(F,(b0,b1,b2,b3))])
        assert adjusted.overlaps(direct)
    # A posteriori disk for a solution of cos u = ± u centered on the result.
    # The sign is fixed by which residual is smaller on this disk.
    sgn=1 if abs(Y.cos()-Y)<abs(Y.cos()+Y) else -1
    R=abs(Y.cos()-sgn*Y)
    der=abs(-Y.sin()-sgn)
    assert der>0
    eta=R/der
    rad=eta*(1+8*eta)
    assert rad<arb("1e-6")
    err2=(abs(Y.imag)+rad).cosh()*rad**2/2
    assert R+err2<der*rad
    return dict(start=N,input_rel_radius_max=upper(r),estimate_radius=upper(Y.rad()),
              center=[Y.real.str(18),Y.imag.str(18)],
              residual_sign=sgn,rouche_upper=rad.str(14),
              common_gain_displacement='0',geometric_displacement=smooth.str(14),
              last_relative_gain=abs(b).str(14),absolute_gain=abs(x/(x*z-y*y)).str(14)),Y,rad
trials=[trial(N) for N in (100,141,142,143,200,205,206,208,209)]
target=acb(*next(r['reference'] for r in load(files[2]) if r['index']==1))
for row,Y,rad in trials:
    bias=abs(Y-target)
    assert bias<rad and bias>0
    F=[obs[row['start']+k] for k in range(4)]
    row['all_four_budget']=least_digits(F,bias,True)
    row['last_budget']=least_digits(F,bias,False)
    row.update(intrinsic_bias=bias.str(17),radius_divided_by_bias=upper(Y.rad()/bias))
print(json.dumps(dict(precision=ctx.dps,source=sha(Path(__file__)),
  inputs={f.name:sha(f) for f in files},rows=[z[0] for z in trials]),indent=2))
