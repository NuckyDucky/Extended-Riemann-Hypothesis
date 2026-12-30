"""Rational checks for the displayed exponent inequalities and class algebra.
No random inputs, analytic hypothesis tests or numerical zero tables."""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal as Dec, getcontext

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def prod(x,y):
    a,b=x
    c,d=y
    return (a*c,a*d+b*c,b*d)

# Coefficients in ascending order of t. The inequality at v0.
def poly(d):
    return add(prod((-2*d,1),(2,-F(5,2))), prod((-8,F(35,2)),(-d,1)))

def ev(p,t):
    return sum(c*t**k for k,c in enumerate(p))

cut=F(16,35)
assert F(7,4)*F(5,2)*cut == 2
assert tuple(8*c for c in poly(F(1,4)))==(8,-73,120)
assert tuple(6*c for c in poly(F(1,3)))==(8,-61,90)
assert 73**2 - 4*120*8 == 1489
assert isqrt(1489)**2<1489
assert ev(poly(F(1,3)),F(1,2))==0
for s in (3,4):
    p=poly(F(1,s))
    assert ev(p,cut)<0 and p[1]+2*p[2]*cut>0
    assert ev(p,F(1,2))>=0
    print('Index power',s,'strict increase over [16/35,1/2], constant through quadratic',*[str(c) for c in p])
lo=F(46494817,10**8)
hi=lo+F(1,10**8)
assert ev(poly(F(1,4)),lo)<0<ev(poly(F(1,4)),hi)
assert 1-lo < 1-cut < F(17,30) < F(3,5)
getcontext().prec=24
print('Fourth-power length threshold',(Dec(167)-Dec(1489).sqrt())/240)
# The concrete choice t=6/13 gives a clean, slightly weaker threshold.
t=F(6,13)
d=F(1,4)
a=F(5,2)*t
v0=(t-d)/(2-a)
assert ev(poly(d),t)<0 and 0<t-d and t<2*d
star=((t-d)+(2*d-t)/4)/(F(3,4)*a)
L=t-d-(2-a)*star
R=(t-2*d)/4+(7*a/4-2)*star
assert F(1,10)<v0<star<F(1,2) and L==R and L<0
assert star==F(23,90) and L==-F(11,2340)
assert 1+4*L==1-F(11,585)<F(59,60)<F(99,100)<F(199,200)
assert F(21,10)*t<1 and 1-t==F(7,13)
print('At t=6/13, worst v =',star,'and min(L,R) at that v =',L)
# Coordinates are errors E-y/6, Z-y/3. Verify entire quadratic forms.
P=(2,2)
D=(2,-1)
assert tuple(b+2*c for b,c in zip(P,D))==(6,0)
assert tuple(b-c for b,c in zip(P,D))==(0,3)
assert add(tuple(F(i,2) for i in prod(P,P)),prod(D,D))==(6,0,3)
assert 2*11+1==23 and 23*3==69
print('Two signed readings, weighted energy and 69-row bound verified.')
print('Analytic estimates and formulae for the fields are written arguments.')
