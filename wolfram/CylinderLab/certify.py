"""Independent completed class-factor test. Exact rational heights, ball arithmetic."""
import json, math
from pathlib import Path
from flint import arb,acb,ctx
ctx.prec=384
N=136
alpha=2*arb.pi()/arb(23).sqrt()
q=(-alpha).exp()
# Folded Re s in [-2,3], t>=1. Both forms >= (x^2+y^2)/2.
# Each count <= 16n, integral <= 5 exp(-alpha n)/n.
tail=(240*q**(N+1)/(1-q)).upper()
c=[0]*(N+1)
R=math.isqrt(2*N)
for y in range(-R,R+1):
    for x in range(-R,R+1):
        a,b=x*x+x*y+6*y*y,2*x*x+x*y+3*y*y
        if 0<a<=N:c[a]+=1
        if 0<b<=N:c[b]-=1
rows=[(acb(alpha*i),acb(alpha*i).log(),v) for i,v in enumerate(c) if v]
def val(s,line=False):
    z=acb(0)
    for x,l,v in rows:
        a=x.gamma_upper(s)*(-s*l).exp()
        z+=v*(a.real if line else (a+x.gamma_upper(1-s)*((s-1)*l).exp())/2)
    return z+acb(arb(0,tail),arb(0,tail))
def signs():
    brackets=[]
    for u in Path('frequencies.txt').read_text().splitlines():
        e=arb(u)
        def sign(t):
            f=val(acb(arb(1)/2,t),True).real
            if f>0:return 1
            if f<0:return -1
            raise ValueError(f)
        for k in [10,9,8,7,6,5,4,3,2]:
            d=arb(1)/10**k
            a,b=sign(e-d),sign(e+d)
            if a*b==-1:
                brackets.append(dict(center=u,decimal_radius_exponent=k,left=a,right=b))
                break
        else: raise ValueError(u)
    assert all(arb(b['center'])-arb(a['center'])>arb('.02') for a,b in zip(brackets,brackets[1:]))
    Path('brackets.json').write_text(json.dumps(brackets,indent=1))
    print('sign brackets:',len(brackets),'worst exponent',min(b['decimal_radius_exponent'] for b in brackets))
if __name__=='__main__':signs()
