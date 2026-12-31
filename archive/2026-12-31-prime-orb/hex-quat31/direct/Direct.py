"""Independent Mellin experiment. No reference roots, poles, or spectral data.
python -B Direct.py [working_digits=235] [inverse_step=168] [height=100] [ranks=5]
Uses python-flint 0.9.0. See Integral.md for the explicit error proof.
"""
from flint import arb, acb, ctx
import json, sys
from math import factorial
from fractions import Fraction
if not __debug__: raise RuntimeError("Enable assertions")
def setting(i,d): return int(sys.argv[i]) if len(sys.argv)>i else d
ctx.dps=setting(1,235)
m,N,r=setting(2,168),setting(3,100),setting(4,5)
assert m>0 and N>=0 and r>0
fast=setting(5,0)
A=14 if fast else 2*m-30
B=9 if fast else 6
assert A>0
pi, I=arb.pi(),acb(0,1)
e=arb(1).exp()
offsets=(arb(0),1/pi,1/e)
left=(arb(-3*A)/2).exp()*2/3
right=4*(arb(3)*B/2-2*e**B).exp()/(2*e**B-arb(3)/2)

def coeff(j):
    u=arb(j)/m
    x=u.exp()
    return (-u/2).exp()*((x/x.cosh())**2).log1p()

weights=[coeff(j) for j in range(-A*m,B*m+1)]

def log_series(n,added):
    # Log of cosh(sqrt(y))^2 + added*y, by formal differentiation.
    a=[Fraction(1)]+[Fraction(2**(2*j-1),factorial(2*j)) for j in range(1,n+1)]
    a[1]+=added
    l=[Fraction(0)]
    for j in range(1,n+1):
        l.append(a[j]-sum((k*l[k]*a[j-k] for k in range(1,j)),Fraction(0))/j)
    return l

def real_frac(t): return arb(t.numerator)/t.denominator

if fast:
    J=(ctx.dps+9)//10
    coeffs=list(map(real_frac,[a-b for a,b in zip(log_series(J,1),log_series(J,0))]))
    power=2*(J+1)-arb(1)/2
    left=arb(4)**(J+1)*(-A*power).exp()/(power*(1-4*arb(-2*A).exp()))

def integrate(t):
    s=acb(arb(1)/4,t)
    step=(-2*I*t/m).exp()
    # Balanced evaluation avoids a long chain of rotation-dependent
    # overestimates in rectangular complex balls.
    v=weights
    while len(v)>1:
        v=[v[j]+step*v[j+1] for j in range(0,len(v)-1,2)]+(v[-1:] if len(v)%2 else [])
        step=step*step
    integral=(2*I*t*A).exp()*v[0]/m
    if fast:
        # Exact geometric tail of each retained Taylor monomial.
        for j in range(1,J+1):
            p=2*j-2*s
            integral+=coeffs[j]*(-A*p).exp()/(((p/m).exp()-1)*m)
    error=left+right+26*t.exp()/((pi*m).exp()-1)
    rad=arb(0,error.abs_upper())
    result=(integral+acb(rad,rad))*2*s*(pi*s).sin()/pi
    assert result.is_finite() and abs(result)>0
    return result

def pivot(values,n):
    a=[[values[i+j] for i in range(n+1)] for j in range(n+1)]
    for k in range(n+1):
        q=a[k][k]
        assert abs(q)>0
        for i in range(k+1,n+1):
            d=a[i][k]/q
            for j in range(k+1,n+1): a[i][j]-=d*a[k][j]
    return q

def score(y):
    return abs(y-(y+arb(1)/2).floor())

def estimate(n,channels):
    plain=channels[0]
    d=pivot(plain,n)
    z=pivot(plain[1:],n)/d
    w=[pivot(a,n)/d for a in channels[1:]]
    assert z.real>0 or z.real<0
    ell=z.log() if z.real>0 else (-z).log()+I*pi
    assert all(x.real>0 or abs(x.imag)>0 for x in w)
    scores=[]
    for k in range(-N,N+1):
        p=[score((x.arg()-a*(ell.imag+2*pi*k))/(2*pi)) for x,a in zip(w,offsets[1:])]
        scores.append((p[0].max(p[1]),k))
    winner,k=min(scores,key=lambda a:float(a[0].upper()))
    assert all(winner<c for c,j in scores if k!=j)
    u=((ell+2*pi*I*k)/(-2*I)).exp()
    paint=[((z.imag*v.real)**2+(z.real*v.imag)**2)/(abs(z)**2*abs(v)**2) for v in w]
    assert all(b>0 for b in paint)
    return dict(index=n,tags=6*n+4,selected_lift=k,score_turns=winner.str(14),
        root_estimate=[u.real.str(ctx.dps),u.imag.str(ctx.dps)],
        odd_energy=[x.str(14) for x in paint])

def enclose(z): return [z.real.str(ctx.dps),z.imag.str(ctx.dps)]
if __name__=='__main__':
    channels=[[integrate(arb(N+k)+a) for k in range(2*r-int(j>0 and fast!=2))] for j,a in enumerate(offsets)]
    print(json.dumps(dict(dps=ctx.dps,inverse_step=m,A=A,B=B,N=N,terms=len(weights),
        taylor_terms=J if fast else 0,
        observations=[[enclose(x) for x in v] for v in channels],
        estimates=[estimate(n,channels) for n in range(r)]),indent=2))

