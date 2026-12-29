"""Numerical consistency checks. No proof by floating point."""
from math import pi,atan,atan2,exp,sin,cos,hypot,log
from cmath import log as clog,exp as cexp

def planar(X,y):
    L=X+1j*y
    t=atan2(y,X)
    R=abs(L)
    d0=pi/2-t
    d1=d0-y
    B=log(R/d0)
    k=round(R/(2*pi))
    w=1j*d0
    for _ in range(24):
        w=clog((2j*pi*k-clog(w/L))/L)
    V=-L*cexp(w)
    def ratio(z):
        return cos(t)-sin(t)*z.real/z.imag
    normal=abs(ratio(V)*ratio(w))
    assert abs(L*cexp(V)-w)<1e-10 and abs(w*V)>1
    assert (normal<1 if y else normal==1)
    M=R*exp(X)
    K=round(M/(2*pi))
    W=2j*pi*K-clog(w/L)
    Z=clog(W/L)
    # Avoid cancellation in M*(d1-|Z-L|).
    A=atan(W.real/W.imag)
    u=log(abs(W)/M)
    deficit=M*(A-u*u/(hypot(u,d1-A)+d1-A))
    pred=B+B/(R*d0)
    print(f"x={X} y={y} inner {abs(w):.9f}, normal factor {normal:.10f}, "
          f"outer distance {abs(Z-L)/R:.9f}, scaled correction {deficit:.9f}, "
          f"prediction {pred:.9f}, residual {abs(pred-deficit):.6g}")

def mul(z,w):
    a,b,c,d=z
    e,f,g,h=w
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qexp(z):
    a,b,c,d=z
    r=hypot(b,c,d)
    scale=exp(a)*(sin(r)/r if r else 1)
    return (exp(a)*cos(r),scale*b,scale*c,scale*d)
def gain(z):
    t=hypot(*z[1:])
    return exp(z[0])*(sin(t)/t if t else 1)
def norm(z):
    return complex(z[2],z[3])

def tip(P,Q):
    from math import dist
    d=.7390851332151606416553
    s=sin(d)
    rho=exp(-s)
    L=(0.,rho,0.,0.)
    M=(0.,-rho,0.,0.)
    Pstar=(d/rho,s/rho,0.,0.)
    Qstar=(d/rho,-s/rho,0.,0.)
    E=2/(s*(1+s))
    ratio=s/d
    p,q=log(abs(norm(P))),log(abs(norm(Q)))
    for n in range(1,40001):
        a,b=mul(L,Q),mul(M,P)
        P,Q=qexp(a),qexp(b)
        p,q=q+log(rho*gain(a)),p+log(rho*gain(b))
        if n<=2000:
            assert abs(log(abs(norm(P)))-p)<1e-8
            assert abs(log(abs(norm(Q)))-q)<1e-8
        if n in (500,2000,10000,40000):
            error=n*max(dist(P,Pstar),dist(Q,Qstar))
            cp=exp(p+E*log(n)-n*log(ratio))
            cq=exp(q+E*log(n)-n*log(ratio))
            print(f"n={n}, n*max error={error:.9f}, rescaled normals {cp:.9f}, {cq:.9f}")
    assert abs(error-4*exp(s)/hypot(1+s,d))<.003

for y in (0,.5):
    for x in (10,16,24,30):
        planar(x,y)
tip((1.001,.002,.003,-.004),(.998,.001,.002,.001))
tip((1.,0.,-.01,.02),(1.,0.,.02,-.02))

def profile(tau,n):
    d=.7390851332151606416553
    s=sin(d)
    rho=exp(-s)
    r=s/d
    E=2/(s*(1+s))
    L=1j*rho*(1-(2*tau/n)**2/(1+s))
    Plus=(L.real,L.imag,0.,0.)
    Minus=tuple(-v for v in Plus)
    P,Q=(1.001,.002,.003,-.004),(.998,.001,.002,.001)
    p,q=log(abs(norm(P))),log(abs(norm(Q)))
    for j in range(1,n+1):
        a,b=mul(Plus,Q),mul(Minus,P)
        P,Q=qexp(a),qexp(b)
        p,q=q+log(abs(L)*gain(a)),p+log(abs(L)*gain(b))
    return p+E*log(n)-n*log(r),q+E*log(n)-n*log(r)

from cmath import sinh
for n in (5000,20001,40000):
    pp,qq=profile(0,n)
    for tau in (.5,.5+.5j,1,1+1j,2+.5j):
        p,q=profile(tau,n)
        d=.7390851332151606416553
        expected=abs(tau/sinh(tau))**(2/(sin(d)*(1+sin(d))))
        print("n",n,"tau",tau,"normal ratios",round(exp(p-pp),8),round(exp(q-qq),8),
              "limit",round(expected,8))
        assert max(abs(exp(p-pp)-expected),abs(exp(q-qq)-expected))<.005
