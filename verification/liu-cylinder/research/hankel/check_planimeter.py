"""Check coefficients in the two 24-interval triangle identities.

Python 3.11+, standard library. Run without -O. No floating point.
Compare the raw integrals at each prime power and the analytic mean separately.
"""
from fractions import Fraction as F
from math import isqrt,ceil
from collections import Counter

if not __debug__:
    raise SystemExit('Assertions are required')
u,R=F(41,39),F(221,200)
r=1/R
A=(1,)*12
C=(5,7,8,8,9,9,9,9,8,8,7,5)
L=(1373841,521296,337862,250509,198890,164645,140193,121813,107464,95928,86436)
M=(3,4,5,6,8,10,12,16,20,24,29,32,37,41,59,100)
B=R*u**22
assert 1<R<u**2 and B<8<M[0]**2
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def comparisons(a):
    w=[dot(a,a[j:]) for j in range(12)]
    d=w[0]*2457240-dot(w[1:],L)
    print('w',w,'diagonal minus cross in millionths',d)
    return (1-r)*d/(2*w[0]*10**6)
m1,m2=comparisons(A),comparisons(C)
assert m2 == F(-28968639,9193600000) and m2 < F(-315,100000)
assert m2 < F(61,4)*m1 < 0
assert m1*24==F(-547701,110500000)
assert C==C[::-1] and list(C[:6])==sorted(C[:6]) and 2*C[0]>C[5]
print('Normalized upper bounds',m1,m2,'ratio',m2/m1)
# Compute the mark by counting roots of X^3-X-1 modulo p. The order of
# Frobenius is determined independently by the factorization type.
powers=[]
cap=ceil(B*M[-1]**2)
for p in range(24,cap+1):
    if any(p%d==0 for d in range(2,isqrt(p)+1)): continue
    roots=sum((x**3-x-1)%p==0 for x in range(p))
    z=1-roots
    f={0:3,1:2,3:1}[roots]
    assert z*(z-1)==6*(f==1)
    assert 3-z*(z+2)==3*(2%f==0)
    if p in (31,37,59):
        assert (p,f) in ((31,3),(37,2),(59,1))
        assert [x for x in range(p) if (x**3-x-1)%p==0]=={31:[],37:[13],59:[4,13,42]}[p]
    n,j=p,1
    while n<=cap:
        if j%f==0:powers.append((n,p,j))
        n*=p
        j+=1
assert any(j==3 for n,p,j in powers) and any(p==37 and j==2 for n,p,j in powers)
# For square scales the raw ordinate is rational coefficient by coefficient.
# For the center use pairs denoting a+b*q with q^2=r in Q(sqrt(r)).
def add(*xs):return tuple(map(sum,zip(*xs)))
def mul(x,y):return (x[0]*y[0]+r*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sc(s,x):return (s*x[0],s*x[1])
def area(y):
    a,b,c=y
    return (R-1)*(c-b)-(R**2-R)*(b-a)
def center(m,P):
    # Coefficient of log R in the mean. The log(X) part is affine in Y.
    # sqrt(Y) for X/R,X,RX equals m*q,m,m*q/r respectively.
    inv=(1/(1-r),1/(1-r))
    k=sc(P*(1-r)/3,mul(inv,inv))
    y=[m*m*r,F(m*m),m*m*R]
    f=[add((-P*(Y-1)*j/6,0),mul(k,z))for Y,j,z in zip(y,(-1,0,1),[(0,m),(m,0),(0,m/r)])]
    assert area([P*(Y-1)/6 for Y in y])==0
    assert area([v[1]for v in f])==0
    return area([v[0]for v in f])
def check(a):
    x=[u**(2*i) for i in range(12)]
    h=[a[i]*u**i for i in range(12)]
    w=[dot(a,a[k:])for k in range(12)]
    z=[(u**(2*k), w[abs(k)]*u**(-k)) for k in range(-11,12)]
    P=sum(v for y,v in z)
    assert P==sum(h)*sum(t/l for t,l in zip(h,x))
    assert all(h[i]**2/x[i]==a[i]**2 for i in range(12))
    assert all((H*39**11).denominator==1 for H in h)
    cases=Counter()
    for m in M:
        X=F(m*m)
        scale=R*(R-1)*m
        pts=[(xx,H) for xx,H in zip(x,h)]+[(X*xx,m*H)for xx,H in zip(x,h)]
        mean=-sum(H/l for l,H in pts)*sum(H for _,H in pts)*(1-r)/6
        assert center(m,P)==scale*mean
        for n,p,j in powers:
            if n>=B*X:continue
            raw=F(0)
            for l,H in pts:
                if n*l>=X*B:continue
                for t,V in pts:
                    lo=max(n*l,t)
                    hi=R*min(n*l,t)
                    if lo<hi:raw+=H*V*(1/lo-1/hi)
            ys=[sum(v*max(0,Y*y/n-1)for y,v in z)for Y in (X/R,X,X*R)]
            assert area(ys)==scale*raw,(m,n,ys)
            cases[j]+=1
            if m==37 and n==37**2:assert raw==w[0]*(1-r)/m
    print('Verified all 24 by 24 integrals against the triangle, by power',dict(sorted(cases.items())),'total',sum(cases.values()),'centers',len(M))
check(A)
check(C)
for r0 in range(2,1201,2):
    # Compare the raw loss before subtracting log(rad x).
    v=r0+1
    s=(v+r0-1)//r0
    e=v//s
    assert (s,e,v-e*s,s+v-e*s)==(2,r0//2,1,3)
    assert v-r0+1==2
print('Raw loss at r+1 checked for even r through r=1200')
for r0 in range(3,1201,3):
    v=2*r0+1
    s=(v+r0-1)//r0
    e=v//s
    assert (s,e,v-e*s,s+v-e*s-1)==(3,2*r0//3,1,3)
    assert (v-r0*2)+2-1==2
print('Local example at 2r+1 checked through r=1200')
