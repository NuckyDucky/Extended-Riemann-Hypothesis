"""Exact local traces and an illustrative discrete shift schedule."""
from fractions import Fraction as Q
from math import cos,exp,log,ceil,log2
import json
tests=0
for a,b,exc in [(2,2,0),(2,-1,0),(0,0,0),(1,1,1)]:
    for j in range(101):
        theta=Q(j,100)
        D=2+theta**2
        r=2*(1-theta)**2/(3*D)
        assert (a-theta*b)**2/D==(a-b)+r*3*b-Q(3,2)*r*exc
        q=r/(1-r)
        assert (1+q)*(a-theta*b)**2/D+Q(3,2)*q*exc==(a-b)+q*(a+2*b)
        tests+=1
d=1.
for _ in range(100):d=cos(d)
def measure(j):return 2.**(-j-2)*exp(-2.**j)
def test(t):
    N=ceil(log2(t+2))
    f=lambda j:measure(j)*exp(-0.25*2**(-j)*t)
    keep=sum(f(j) for j in range(1,N+1))
    tail=sum(f(j) for j in range(N+1,18))
    assert tail<=exp(-2*t)
    return dict(t=t,N=N,keep=keep,tail=tail)
print(json.dumps(dict(local_checks=tests,delta=d,r=2*(1-d)**2/(3*(2+d*d)),
   samples=[test(t) for t in [1,2,4,8,16,32,64,128]]),indent=2))
