"""Numerical cross-checks for Rings.md and SpireShift.md. No external packages."""
from math import atan2, cos, dist, exp, hypot, log, pi, sin, sqrt
from random import Random

def step(X, sign, Y=1):
    # Explicit i,j,k quaternion formula in Cartesian coordinates.
    a, p, j, k = X
    b, i, v, w = -sign*p, sign*a, -sign*k, sign*j
    length = hypot(i,v,w)
    gain = Y*exp(b)*(sin(length)/length if length else 1)
    return (Y*exp(b)*cos(length), gain*i, gain*v, gain*w)

def back(x, sign, n, Y=1):
    a, p, u = x
    c = hypot(p,u)
    r = n*pi + atan2(c,(-1)**n*a)
    return (sign*(-1)**n*r*p/c, -sign*log(hypot(*x)/Y), r*u/c)

def quotient(x):
    return x[0], x[1], hypot(x[2],x[3])

def chord(x,y):
    return dist(x,y)**2/(x[2]*y[2])

def F(r):
    return r/abs(sin(r))

def r_of(n,t):
    l,h=n*pi,(n+1)*pi
    for _ in range(55):
        r=(l+h)/2
        if log(F(r))+r*cos(r)/sin(r)>t:
            l=r
        else:
            h=r
    return (l+h)/2

def fixed(n,m,Y=1):
    assert n>0 and m>0 and (n-m)%2==0
    l,h=-50,50
    for _ in range(60):
        t=(l+h)/2
        r,s=r_of(n,t),r_of(m,t)
        if F(r)*F(s)*exp(-t)>Y:
            l=t
        else:
            h=t
    d=sqrt(1-cos(r)**2-cos(s)**2)
    sig=(-1)**n
    A=tuple(F(s)*v for v in (cos(r),sig*cos(s),d,0))
    B=tuple(F(r)*v for v in (cos(s),-sig*cos(r),0,-sig*d))
    error=max(dist(A,step(B,1,Y)),dist(B,step(A,-1,Y)))
    assert error<1e-9
    # Independent computation by inverse-pair iteration.
    x=(1,0,7)
    for _ in range(45):
        x=back(back(x,1,n,Y),-1,m,Y)
    assert dist(x,quotient(A))<1e-10
    print(f"Y={Y} n={n} m={m} r={r:.11f} s={s:.11f} delta={d:.11f}")
    print(f"A={A}\nB={B}\nmax Cartesian residual={error:.2g}")
    return (log(hypot(*A)/Y),log(hypot(*B)/Y),A[2]/Y,B[2]/Y)

fixed(2,4)
fixed(1,3)
fixed(2,8,0.51)
for n in (8,32,128):
    # Inverse iteration gives a more accurate sample at larger n.
    def measure(index):
        x=(1,0,7)
        for _ in range(25):
            y=back(x,1,index)
            x=back(y,-1,n)
        return log(hypot(*x)),log(hypot(*y)),x[2],0.
    v,w=measure(n),measure(n+2)
    print(f"N={n} max log gap={max(abs(v[i]-w[i]) for i in (0,1)):.6g} "
          f"max j gap={abs(v[2]-w[2]):.6g}")

rng=Random(7152)
for N,Y in ((4,1),(8,0.51),(32,1e-5)):
    low,high=N*pi/sqrt(2),2*N*pi
    assert max(abs(log(low/Y)),abs(log(high*sqrt(3)/Y)))<=low
    def point():
        u=rng.uniform(low,high)
        return (rng.uniform(-u,u),rng.uniform(-u,u),u)
    for _ in range(500):
        x,y=point(),point()
        start=chord(x,y)
        for sign in (1,-1):
            n=rng.randrange(N,2*N)
            p,q=back(x,sign,n,Y),back(y,sign,n,Y)
            assert low<=p[2]<=high and max(abs(p[0]),abs(p[1]))<=p[2]
            assert dist(quotient(step((*p,0),sign,Y)),x)<1e-8
            for i in (-1,1):
                for j in (-1,1):
                    ell=log(hypot(*p)/Y)+i/(200*N)
                    h=log(hypot(*x)/Y)+j/(200*N)
                    assert int(sqrt((Y*exp(ell))**2-h*h)/pi)==n
            x,y=p,q
        assert chord(x,y)<start
    print(f"N={N} Y={Y} passed 500 two-leg quotient and endpoint noise trials")
