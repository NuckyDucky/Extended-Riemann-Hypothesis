"""Worked instance of the digit prime and bounded generators in OpenAI §§3.6,13.1.
All modular/norm/primality checks are integer checks. Decimal output illustrates
a uniform inequality proved geometrically in Specialization.md.
"""
from decimal import Decimal as D, getcontext
from itertools import product
from pathlib import Path
from math import isqrt
from json import dumps
getcontext().prec = 74
c = 10
a, b = c**3-19*c-5, 3*c*c+3*c-6
q = a*a+a*b+6*b*b
assert q == 1538701 > 10**6
assert all(q % d for d in range(2,isqrt(q)+1))
w = -a*pow(b,-1,q)%q
x = (-c-w)%q
y = (((2*w-1)*pow(3*x*x-1,-1,q)-x)*pow(2,-1,q))%q
z = (-x-y)%q
roots = x,y,z
assert len(set(roots))==3 and all((r**3-r-1)%q==0 for r in roots)
assert (w*w-w+6)%q==0 and ((x-y)*(x-z)*(y-z)+1-2*w)%q==0
def lift(t,f,df,m=q):
    assert f(t)%m==0
    return t + m*((-f(t)//m)*pow(df(t),-1,q)%q)
x2=lift(x,lambda t:t**3-t-1,lambda t:3*t*t-1)
w2=lift(w,lambda t:t*t-t+6,lambda t:2*t-1)
assert (c+w2+x2)%q==0 and (c+w2+x2)%(q*q)!=0
# A second direct computation of the norm over F=Q(w), applicable to examples.
def pair(u,v):
    A,B=u; C,E=v
    return A*C-6*B*E,A*E+B*C+B*E
assert tuple(m-n for m,n in zip(pair(pair((c,1),(c,1)),(c,1)),(c-1,1)))==(a,b)
rho=D('1.325')
for _ in range(10):
    rho -= (rho**3-rho-1)/(3*rho**2-1)
theta = rho.ln()
u=D(23).sqrt()/2
v=(1/rho-rho*rho/4).sqrt()
# Representatives of conjugate pairs, delta=(x-y)(x-z)(y-z) in positive upper half-plane.
alpha_log = [((D('10.5')+s)**2+(u+t)**2).ln()/2 for s,t in
              [(rho,D(0)),(-rho/2,-v),(-rho/2,v)]]
cost=D(q).ln()/6
assert abs(2*sum(alpha_log)-D(q).ln())<D('1e-69')
def example(j):
    d=[(t-cost)*j/theta for t in alpha_log]
    i0=round((d[2]-d[0])*2/3); k0=round((d[2]-d[1])*2/3)
    def shifted(i,k):
        return [d[0]+i-D(k)/2,d[1]+k-D(i)/2,d[2]-D(i+k)/2]
    _,i,k=min((sum(a*a for a in shifted(i,k)),i,k) for i,k in
              product(range(i0-2,i0+3),range(k0-2,k0+3)))
    vals=[theta*t for t in shifted(i,k)]
    assert max(map(abs,vals))<=theta/2+D('1e-30')
    return dict(j=j,i=i,k=k,raw_excess=float((max(alpha_log)-cost)*j),
                balanced_excess=float(max(vals)),log_deviations=list(map(float,vals)))
# At each embedding the sum of the absolute values of the integral basis equals
# (1+|x|+|x|²)(1+|y|). The following bound even permits unpaired maxima.
r0=1/rho.sqrt()
radius=max((1+s+s*s)*(1+t)/2 for s,t in [(rho,r0),(r0,rho),(r0,r0)])
data=dict(q=q,alpha="10 + x + omega",relative_norm=[a,b],roots_mod_q=roots,w=w,
    alpha_mod_q2=(c+x2+w2)%(q*q),trial_divisors_through=isqrt(q),
    basis_rounding_radius=float(radius),rep_factor=float(radius*rho.sqrt()),
    beta_log_slack=float(theta/2),cost=float(cost),log_sizes=list(map(float,alpha_log)),
    examples=[example(j) for j in (1,2,10,100,10000,q,10**12)])
if __name__=="__main__":
    Path(__file__).with_suffix(".json").write_text(dumps(data,indent=2)+"\n",encoding="utf8")
    print(dumps(data,indent=1))
