"""Second root. The quadrature is the only input used by the decoder.
Run after the quadrature. The reference target is loaded after all decisions."""
from pathlib import Path
import hashlib, json, sys
from flint import arb,acb,ctx
assert __debug__
ctx.dps=int(sys.argv[1]) if len(sys.argv)>1 else 220
p=Path(__file__).resolve().parent
q=p.parent/'quadrature'
read=lambda file: json.loads(file.read_text(encoding='ascii'))
sha=lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
inputs={file.name:sha(file) for file in [q/'Samples360.json',q/'Samples480.json']}
F={int(i['T']):acb(*i['value']) for m in (360,480) for i in read(q/('Samples%d.json'%m))['readings']}
eps=arb(10)**-40
I=acb(0,1)
center=2*I*(2*arb.pi()).log()
def decode(z):
    arg=z*center.exp()
    assert arg.real>0 or abs(arg.imag)>0
    return ((arg.log(analytic=True)-center)/(-2*I)).exp()
def relative_zero_radius(x,y,z):
    # Choose the sign with larger |a+y|, so |a−y| is the smaller numerator.
    a=(x*z).sqrt()
    if abs(a-y)>abs(a+y): a=-a
    assert abs(a+y)>abs(a-y)
    # Product form avoids dividing nearly coincident roots by each other.
    return abs(x*z-y*y)/(abs(a+y)*(abs(a)+abs(y)))
def measure(N):
    x,y,z,t=[F[N+k] for k in range(4)]
    D=x*z-y*y
    residual=t-z*z/y
    small=abs(residual/t)
    assert small>0 and abs(D)>0
    gain=abs(x/D)
    Z=(x/D)*residual
    Y=decode(Z)
    num=relative_zero_radius(y,z,t)
    den=relative_zero_radius(x,y,z)
    for w in [num,den,small]: assert w<eps or w>eps
    rho=eps/small
    row=dict(N=N,abs_shift_gain=gain.str(12),relative_residual=small.str(12),
           relative_shift_radius=rho.str(12),zeroable_from_last=bool(small<eps),
           numerator_budget=num.str(12),numerator_zeroable=bool(num<eps),
           denominator_budget=den.str(12),denominator_zeroable=bool(den<eps))
    # Directly feed a permissible complex perturbation into the fourth tag.
    if rho<1:
        eta=-rho*residual
        assert abs(eta).overlaps(eps*abs(t))
        perturbed=(y*(t+eta)-z*z)*x/(D*y)
        assert perturbed.overlaps(Z*(1-rho))
        Y1=decode(perturbed)
        dist=abs(Y1-Y)
        assert dist.overlaps(2*abs(Y)*abs(((-rho).log1p()/4).sin()))
        row.update(exhibited_root_shift=dist.str(12))
    else:
        assert abs(residual)<eps*abs(t)
        assert (y*(t-residual)-z*z).contains(0)
    return row,Y
samples=[measure(N) for N in (100,141,142,143,*range(200,210))]
assert [r['N'] for r,_ in samples if r['zeroable_from_last']]==[209]
assert [r['N'] for r,_ in samples if r['numerator_zeroable']]==[206,207,208,209]
assert [r['N'] for r,_ in samples if r['denominator_zeroable']]==[207,208,209]
target=acb(*next(r['reference'] for r in read(q/'Errors.json') if r['index']==1))
assert target.real>5 and target.imag>2
for r,Y in samples:
    err=abs(Y-target)
    assert err>0
    r['clean_error']=err.str(12)
print(json.dumps(dict(inputs=inputs,source=sha(Path(__file__)),dps=ctx.dps,
       relative_tolerance="1e-40",rows=[row for row,Y in samples]),indent=2))
