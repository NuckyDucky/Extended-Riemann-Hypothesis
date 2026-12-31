"""Reproduce the two analytic calibration tests on the complete unit-radius prefix.
Run without -O. Uses saved Mellin quadrature balls. References enter scoring only.
"""
from pathlib import Path
from math import factorial, prod
import hashlib
import json
import sys

here=Path(__file__).resolve().parent
base=here.parent
work=here.parents[3]
sys.path.insert(0,str(work/'orb-integrated30/oldpy'))
from flint import acb_mat,arb,acb,acb_poly,ctx,__version__

if not __debug__:
    raise RuntimeError('Assertions must remain enabled')
ctx.threads=1
ctx.dps=int(sys.argv[1]) if len(sys.argv)>1 else 640
assert ctx.dps>=640
data=base/'data'/'All.json'
reference=base.parent/'quadrature'/'Errors.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text(encoding='utf-8-sig'))
def serialize(z):
    values=[z.real.str(115),z.imag.str(115)]
    assert acb(*values).contains(z)
    return values
def real(x):
    text=x.str(24)
    assert arb(text).contains(x)
    return text

assert sha(data)=='0994d52583a25ad3d824fa9d65974a8f5d23b9ad9dd1f247d685635c710b4278'
source=load(data)
assert source['source']==sha(data.with_suffix('.py'))
assert [row['T'] for row in source['readings']]==list(range(321))
F=[acb(*row['value']) for row in source['readings']]
pi=arb.pi()
I=acb(0,1)

def first_pole():
    """Fixture for the erased-pole experiment only. Same level equation as GridBalls.root(0)."""
    def level(y):
        psi=(-y/y.sinh()).acos()
        x=y.cosh()*psi.sin()
        return 2*(psi+x)-pi,x
    lo,hi=arb(1),arb(8)
    for _ in range(ctx.prec-75):
        mid=(lo+hi)/2
        v=level(mid)[0]
        if v<2*pi:lo=mid
        elif v>2*pi:hi=mid
        else:raise ArithmeticError('First-root bracket ambiguous')
    assert level(lo)[0]<2*pi<level(hi)[0]
    t=lo.union(hi)
    u0=acb(level(t)[1],t)
    q0=(2*I*u0.log()).exp()
    assert abs(q0)<arb('.3') and q0.rad()<arb('1e-550')
    return q0

def nm(H):return max(sum(abs(z) for z in row).abs_upper() for row in H.tolist())
def adj(H):return H.conjugate().transpose()

def fit(f):
    # Ascending-order method from ../review/Independent.py, here R=1.
    # Only the transformed coefficient sequence enters the fit.
    m,r=len(f)-1,6
    A=acb_mat([[f[k-j] if k>=j else acb(0) for j in range(1,r+1)] for k in range(m+1)])
    b=acb_mat([[-v] for v in f])
    eye=acb_mat([[int(k==j) for k in range(r)] for j in range(r)])
    U=A.mid()
    c=(adj(U)*U).mid().solve((adj(U)*b.mid()).mid(),algorithm='approx').mid()
    trial=acb_poly([1]+c.entries())
    t=sorted([v.mid() for v in trial.roots(tol=arb('1e-240'),maxprec=ctx.prec*2)],key=lambda x:float(abs(x)))
    assert len(t)==r
    # Midpoint trial directions need no trust. The inverse-defect test below certifies them.
    dirs=[prod((acb_poly([1,-1/z]) for j,z in enumerate(t) if i!=j),start=acb_poly([1])) for i in range(r)]
    B=acb_mat([[poly[i] for poly in dirs] for i in range(r)]).mid()
    scales=[max(abs(z).abs_upper() for z in row) for row in (A*B).transpose().tolist()]
    B=acb_mat([[B[i,j]/scales[j] for j in range(r)] for i in range(r)]).mid()
    V=A*B
    H=adj(V)*V
    W=H.mid().solve(eye,algorithm='approx').mid()
    defect=nm(eye-W*H)
    assert defect<arb('.01')
    grad=adj(V)*(A*c-b)
    radius=(nm(W*grad)/(1-defect)).abs_upper()
    err=arb(0,radius)
    y=acb_mat([[acb(err,err)] for _ in range(r)])
    Q=acb_poly([1]+(c+B*y).entries())
    P=acb_poly((A*c-b+V*y).entries())
    # On each radius-rad circle the linear part dominates the constant and Taylor remainder.
    rad=arb('1e-130')
    poles=[]
    for z in t:
        ball=z+acb(arb(0,rad),arb(0,rad))
        assert abs(Q(z))+abs(Q.derivative().derivative()(ball))*rad**2/2 < abs(Q.derivative()(z))*rad
        poles.append(ball)
    assert all(abs(a)<abs(b) for a,b in zip(poles,poles[1:]))
    return P,Q,poles,defect,radius

def invert(g,w):
    lo,hi=arb('1.25'),arb(12)
    assert g(lo)<w<g(hi)
    for _ in range(344):
        mid=(lo+hi)/2
        if g(mid)<w:lo=mid
        elif g(mid)>w:hi=mid
        else:break
    assert g(lo)<w<g(hi) and hi-lo<arb('1e-96')
    return lo.union(hi)

def decode(P,Q,q):
    """Neither a root index nor any calibration data are arguments."""
    phi=-abs(q).log()/2
    assert 0<phi<pi/2
    cot=phi.cos()/phi.sin()
    g=lambda y:y.cosh()/y*(1-(y/y.sinh())**2).sqrt()
    y=invert(g,cot)
    x=y*cot
    j=int((x/pi).floor().unique_fmpz())
    assert (j+arb(1)/2)*pi<x<(j+1)*pi
    radial=acb(x,y)
    L=invert(lambda w:(w*phi.sin()).sinh()/w,arb(1))
    C=acb(0,2*L.log())
    rotated=C.exp()/q
    assert rotated.real>0 or abs(rotated.imag)>0
    phase=((rotated.log(analytic=True)-C)/(-2*I)).exp()
    amp=-P(q)/(q*Q.derivative()(q))
    assert abs(amp)>0
    return j,radial,phase,1/amp**2

def test(name,a0,a1,M):
    measured=[a0*F[k]+(a1*F[k-1] if k else acb(0))+arb(1)/factorial(k) for k in range(M+1)]
    P,Q,poles,defect,radius=fit(measured)
    # Decode both leading nodes first, then find the original second root by its inferred strip.
    candidates=[decode(P,Q,q) for q in poles[:2]]
    labels=[row[0] for row in candidates]
    assert labels.count(1)==1
    slot=labels.index(1)
    j,radial,phase,jump=candidates[slot]
    ratio=jump/phase
    assert ratio.real>0 or abs(ratio.imag)>0
    blend=phase*(acb(1,-4*M)*ratio.log(analytic=True)/(16*M*M+1)).exp()
    return dict(model=name,M=M,first_two_labels=labels,slot=slot,index=j,
        defect=real(defect),correction_bound=real(radius),
        pole=serialize(poles[slot]),estimates={k:serialize(v) for k,v in
        dict(radial=radial,phase=phase,jump=jump,blend=blend).items()})

rows=[test('2+iq',acb(2),I,m) for m in (153,203,320)]
q0=first_pole()
rows.extend(test('1-q/q0',acb(1),-1/q0,m) for m in (153,203,320))
# Only scoring accesses an independently bracketed second root.
assert sha(reference)=='5e6c3379445a39c061ed17f9a178e5db970711ec182ddb8610afbec37b3166c1'
ref=acb(*next(row['reference'] for row in load(reference) if row['index']==1))
for row in rows:
    row['errors']={key:real(abs(acb(*z)-ref)) for key,z in row['estimates'].items()}
    assert row['first_two_labels']==([0,1] if row['model']=='2+iq' else [1,2])
    assert all(arb(x)>0 for x in row['errors'].values())
    assert arb(row['errors']['phase'])<arb('1e-30')
    assert arb(row['errors']['radial'])<arb('1e-30')
    assert arb(row['errors']['blend'])>arb('.008') and arb(row['errors']['jump'])>5
print(json.dumps(dict(script=sha(Path(__file__)),data=sha(data),reference=sha(reference),
    flint=__version__,digits=ctx.dps,degree=6,R=1,B='exp(q)',q0=serialize(q0),rows=rows),indent=2))
