"""Rational checks for the sharp discrepancy of the two ordinary volumes.
Run with Python 3.11+; no floating-point decisions and no external packages.
"""
from fractions import Fraction as Q
from math import isqrt
import json
def iv(x):
    return x if isinstance(x,Interval) else Interval(x)
class Interval:
    def __init__(self,a,b=None):
        self.l,self.u = Q(a),Q(a if b is None else b)
        assert self.l<=self.u
    def __add__(self,b):
        b=iv(b);return Interval(self.l+b.l,self.u+b.u)
    __radd__=__add__
    def __neg__(self):return Interval(-self.u,-self.l)
    def __sub__(self,b):return self+(-iv(b))
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        b=iv(b); p=[r*t for r in (self.l,self.u) for t in (b.l,b.u)]
        return Interval(min(p),max(p))
    __rmul__=__mul__
    def inv(self):
        assert self.l>0
        return Interval(1/self.u,1/self.l)
    def __truediv__(self,b):return self*iv(b).inv()
    def __rtruediv__(self,b):return iv(b)*self.inv()
    def between(self,l,u):
        assert Q(l)<self.l<=self.u<Q(u), (l,self.pair(),u)
    def pair(self):return [float(self.l),float(self.u)]
def sqrt(A):
    A=iv(A); assert A.l>=0; d=10**15
    return Interval(Q(isqrt(int(A.l*d*d)),d),Q(1+isqrt(int(A.u*d*d)),d))
def log(A):
    A=iv(A); assert 1<=A.l and A.u<=2
    def endpoints(x):
        z=(x-1)/(x+1)
        s=2*sum(z**(2*j+1)/(2*j+1) for j in range(12))
        return s,s+2*z**25/(25*(1-z*z))
    return Interval(endpoints(A.l)[0],endpoints(A.u)[1])
s=sqrt(2);k=1/s
def params(y):
    y=iv(y)
    v=(3*y-2)/2
    b=k*(3*sqrt(y)-s-2*sqrt(v))
    h=b+1
    r=h+sqrt(2*(h*h-1)/3)
    x=r*r
    u=(3*x-1)/2
    p=(3*(1+s)-h-3*sqrt(y))/2
    D=p*p
    c=1/p
    a=(1/r+1/sqrt(u)-c)/2
    R=1/sqrt(y)-c-2*k*a*(sqrt(y/v)-1)
    C=3*log(x*y/2)+2*log(D/u)
    return dict(x=x,y=y,u=u,v=v,D=D,c=c,a=a,R=R,C=C)
l,h='1.442759622','1.442759623'
left=params(l)['R'];right=params(h)['R']
left.between('0.00000000004','0.00000000006')
right.between('-0.00000000043','-0.00000000039')
mid=(Q(l)+Q(h))/2
b1=params(Interval(l,mid));b2=params(Interval(mid,h))
box={k:Interval(min(b1[k].l,b2[k].l),max(b1[k].u,b2[k].u)) for k in b1}
box['C'].between('0.1727968','0.1727969')
for p,a,b in [('x','1.4279','1.4280'),('u','1.6419','1.6420'),('v','1.1641','1.1642'),('D','1.7122','1.7123'),('a','.426','.427'),('c','.764','.765')]:
    box[p].between(a,b)
def factor(b):
    b=iv(b)
    return 1/sqrt(b)-box['c']-2*k*box['a']*(sqrt(2*b/(3*b-2))-1)
def J(b):
    b=iv(b)
    return log(2)-3*log(b)-2*box['c']*(s+2-3*sqrt(b))-4*box['a']*k*(3*sqrt(b)-s-2*sqrt((3*b-2)/2))
b=Q(4,3)
vals=dict(left=left,right=right,R1=factor(1),R4=factor(b),R138=factor('1.38'),
          J1_J4=J(1)-J(b),J4_Jy=J(b)-J(box['y']),
          A2=k-box['c']/2-2*box['a']/3,
          d197=1/sqrt('1.97')-box['c']/2-(1-k/3)*box['a'],
          d2=k-box['c']/2-(1-k/3)*box['a'])
for p,a,b in [('R1','-.02','0'),('R4','.004','.012'),('R138','.004','.01'),('J1_J4','.005','.010'),
              ('J4_Jy','.001','.002'),('A2','.04','.06'),('d197','0','.01'),('d2','-.002','0')]:
    vals[p].between(a,b)
print(json.dumps(dict(test='All comparisons made with rational enclosures. Decimal displays rounded for reading.',
   values={k:v.pair() for k,v in {**box,**vals}.items()}),indent=2))
