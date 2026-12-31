"""Certificate for H_a ≤ 1/2 on [2,∞), conditional on the unweighted prefix theorem."""
from fractions import Fraction as F
from math import isqrt,log
import json
N=256
a=[0]*(N+1)
for y in range(-isqrt(2*N),isqrt(2*N)+1):
    for x in range(-isqrt(2*N),isqrt(2*N)+1):
        i=x*x+x*y+6*y*y
        j=2*x*x+x*y+3*y*y
        if i<=N:a[i]+=1
        if j<=N:a[j]-=1
s=h=0
for i in range(1,N+1):
    assert a[i]%2==0
    s+=a[i]//2
    h+=F(a[i],2*i)
    assert i==1 or h<=F(1,2)
end=h-F(s,N)+F(2,16)
assert end<F(1,2)
Q={i*i%23 for i in range(1,23)}
eps=[0 if n==23 else (1 if n in Q else -1) for n in range(1,24)]
assert sum(eps)==0
C=F(5401,2520)
c={1:F(1),2:F(1,2),3:F(1,3),4:F(1,4),9:C-F(25,12)}
for t in range(1,24):
    assert sum(eps[:t])<=min(t,4)+(t>=9)
    assert sum(F(eps[i-1],i) for i in range(1,t+1))<=sum(c[i] for i in c if i<=t)
B=F(25,12)+F(1,9)
def L(y):return 1+log(y) if y>=1 else 0
def P(y):return 1+2*log(y)+log(y)**2/2 if y>=1 else 0
def factor(D):
    Y=64*D**3
    m=sum(c[i]*L(Y/i) for i in c)
    mm=sum(c[i]*c[j]*P(Y/(i*j)) for i in c for j in c)
    return dict(D=D,old=(C**2*P(D**3))**(1/3),new=((mm/2+B*m)/F(1559,864))**(1/3))
print(json.dumps(dict(N=N,S=s,H=str(h),tail=str(end),B=str(B),illustrations=[factor(d) for d in (10,100,1000,10**6,10**12,10**20)]),indent=2))
