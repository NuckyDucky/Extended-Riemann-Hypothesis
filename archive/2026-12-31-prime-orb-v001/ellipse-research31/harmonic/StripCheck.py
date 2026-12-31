"""Finite exact checks of the deformed inverse identities and theta inequalities."""
from fractions import Fraction as F
from math import factorial, isqrt
import json
def exp_series(n,x):return sum(x**j/factorial(j) for j in range(n+1))
def atan_series(n,x):return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1))
lo=16*atan_series(5,F(1,5))-4*atan_series(4,F(1,239))
hi=16*atan_series(4,F(1,5))-4*atan_series(5,F(1,239))
a,b,r=F(131,100),F(4,3),F(27,100)
assert 23*a*a<4*lo*lo<4*hi*hi<23*b*b
assert exp_series(7,a)>1/r
assert exp_series(7,b)+b**8/factorial(8)/(1-b/9)<4
A0=F(2,3)*(sum(m*r**n/(a*n)*(2-1/(a*n+2)) for n,m in [(1,1),(2,2),(3,2)])+2*r**4/(a*(1-r)))
assert A0<F(8,25)
P=F(2,3)/b**3*(F(17,25)/((1+3/b)*(2+3/b))+1/(2+3/b)**2)
assert P>F(147,5000)
assert sum(F(1,n**3) for n in range(1,7))+F(1,98)>F(6,5)
lower=F(1,15)+F(147,5000)-F(8,25)**2+F(8,25)**3/3
assert lower>F(45,10000)
N=32
def series_pow(p,lam):
    # P y' = lam y P' determines y=P^lam with y(0)=1.
    y=[F(1)]
    for n in range(1,N+1):
        y.append(sum((lam*j-(n-j))*p[j]*y[n-j] for j in range(1,min(2,n)+1))/n)
    return y
def mul(x,y):
    return [sum(x[j]*y[n-j] for j in range(n+1)) for n in range(N+1)]
count=0
for ap,mp in [(2,2),(-1,2),(0,0),(1,1)]:
    assert 3*abs(ap)==2*mp+ap
    p=[1,-ap,mp-1]
    for lam in [F(-1),F(-1,3),F(0),F(2,5),F(1)]:
        y=series_pow(p,lam)
        inv=series_pow(p,-lam)
        q=[1,-lam*ap,mp-1]+[0]*(N-2)
        assert mul(y,inv)==[1]+[0]*N
        corr=mul(inv,q)
        assert corr[:2]==[1,0]
        assert mul(y,corr)==q
        count+=1
print(json.dumps(dict(theta=[str(x) for x in (A0,P,lower)],local_checks=count,degrees=N),indent=2))
