"""Exact local stress test, K the splitting field of x^3-x-1, q prime norm."""
from math import isqrt
import json
a=12
A=a**3-70*a+1
B=3*a*a-24
q=A*A+23*B*B
assert q>10**6 and all(q%d for d in range(2,isqrt(q)+1))
f=lambda x:x**3-x-1
delta=-A*pow(B,-1,q)%q
x=(-a-delta)%q
u=delta*pow(3*x*x-1,-1,q)%q
y=(-x+u)*pow(2,-1,q)%q
z=(-x-y)%q
assert (delta**2+23)%q==0 and len({x,y,z})==3
assert all(f(r)%q==0 for r in (x,y,z))
assert (3*x*x-1)*(y-z)%q==delta
alpha=[(a+r+delta)%q for r in (x,y,z)]
assert alpha[0]==0 and all(alpha[1:])
def lift(r,F,dF):
    for n in [q**2,q**3]:
        r=(r-F(r)*pow(dF(r),-1,n))%n
        assert F(r)%n==0
    return r
X,Y,Z=[lift(r,f,lambda r:3*r*r-1) for r in (x,y,z)]
D=lift(delta,lambda d:d*d+23,lambda d:2*d)
N=q**3
assert (3*X*X-1)*(Y-Z)%N==D
L=(a+X+D)%N
H=(a+Y+D)%N
assert L%q==0 and L%(q*q)!=0 and H%q!=0
assert L**3%N==0 and H**3%N!=0
# toy parameters beta_2=alpha^2, gamma=alpha, d=1, w=bit=y=1, pad=7
pad=7
R=L+pad
assert (R-pad)%q==0 and (H+pad-pad)%q!=0
assert (L**2-L*R)%N==(-L*pad)%N
assert (H**2-H*R)%q!=(-H*pad)%q
assert (H**2-H*(H+pad))%N==(-H*pad)%N
print(json.dumps(dict(A=A,B=B,q=q,delta=delta,roots=[x,y,z],alpha_orbit=alpha,
    lifted_alpha=L,lifted_h_alpha=H,red_h_alpha_cubed=H**3%N,
    mixed_error=(H**2-H*R+H*pad)%q,moved_pad=(H+pad)%q),indent=2))
