"""Exact first-onset certificate. The interval arithmetic uses only Python integers."""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal, localcontext

def exp_bounds(x):
    assert F(0) < x < 5
    # positive exponential series to degree 70, tail compared to a geometric series
    a=b=F(1)
    for i in range(1,71):
        a*=x/i
        b+=a
    return b,b+a*(x/71)/(1-x/72)

def log_bounds(x):
    w=F(x-1,x+1)
    assert 0<w<1
    # 2 atanh w. Ratio of successive positive terms is bounded by w².
    v=w
    t=F(0)
    for j in range(401):
        t+=2*v/(2*j+1)
        v*=w*w
    return t,t+2*v/(803*(1-w*w))

def check():
    beta=F(1,10)
    P=[p for p in range(24,33) if all(p%q for q in range(2,isqrt(p)+1))]
    assert P==[29,31] and 29**2>32
    for p in P:
        assert all((x**3-x-1)%p for x in range(p))
    el,eu=exp_bounds(beta)
    assert 31 < 29*el < 29*eu < 33
    r0,r1=1/eu,1/el
    d0,d1=beta*(1-r1)/6,beta*(1-r0)/6
    l,u=log_bounds(29)
    assert l/58>d1>0
    def bracket(T):
        yl,yu=exp_bounds((T-beta)/2)
        assert yl**2>29*r1 and yu**2<31*r0
        return ((l/58-d1)*yl**2-2*d1*yu-r1*u/2-d1,
                (u/58-d0)*yu**2-2*d0*yl-r0*l/2-d0)
    a,b=F('3.40684450457314'), F('3.40684450457315')
    left=bracket(a); right=bracket(b)
    assert left[1]<0<right[0]
    with localcontext() as ctx:
        ctx.prec=24
        show=lambda x: Decimal(x.numerator)/Decimal(x.denominator)
        print('Turn primes with no roots:', P)
        print('Threshold bracket',show(a),'< T* <',show(b))
        print('Upper bound for y*s at lower endpoint',show(left[1]))
        print('Lower bound for y*s at upper endpoint',show(right[0]))
        print('PASS. All sign tests above use exact rational arithmetic.')

if not __debug__:
    raise RuntimeError('Enable assertions to run this check.')

if __name__=='__main__':check()
