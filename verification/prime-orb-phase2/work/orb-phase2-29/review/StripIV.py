"""Independent numerical crosscheck of MarkedStrip.md using mpmath.iv 1.3.0.
Use python -B. The original integer certificate is the primary proof artifact.
"""
from mpmath import iv
from functools import lru_cache
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("run with assertions enabled")
iv.prec=124
C=iv.mpf(1)/4
a,b=iv.mpf("0.7390851332151606"),iv.mpf("0.7390851332151607")
assert iv.cos(a)>a and iv.cos(b)<b
d=iv.mpf([a.a,b.b])
p=iv.sin(d)+1j*d
rho=iv.exp(-p.real)
r2=(p.real-C)**2+d**2
assert 0<rho and rho < iv.mpf(51)/100
assert iv.mpf(85)**2/10000 < r2 and r2 < iv.mpf(86)**2/10000

def span(a,b):
    return iv.mpf([iv.mpf(a.numerator)/a.denominator,iv.mpf(b.numerator)/b.denominator])

@lru_cache(10000)
def amp(t0,t1):
    z=(p-C)*iv.exp(1j*span(t0,t1))
    return z,iv.exp(C+z)

def check(top,u0,u1,t0,t1,corner):
    dz,ez=amp(t0,t1)
    u=span(u0,u1)
    l=u+1j*rho if top else 1j*(rho-u)
    w=l*ez
    e=iv.exp(-w.real)
    # Direct radial comparison, using Re(l exp(-i Im w)).
    if not corner:
        if abs(l)*e+C < iv.sqrt(r2):
            return True
        g=l.real*iv.cos(w.imag)+l.imag*iv.sin(w.imag)
        return abs(l)**2*e**2-2*C*e*g+C**2 < r2
    # Complex derivative wrt the real boundary parameter u.
    T=l*iv.exp(-w)
    Du=(1 if top else -1j)*iv.exp(-w)*(1-w)
    DuH=2*((T.real-C)*Du.real+T.imag*Du.imag)
    if not DuH < 0:
        return False
    # Angular second derivative at the tip.
    U=1j*rho*ez
    t=1j*rho*iv.exp(-U)
    first=-1j*dz*U*t
    second=dz*U*t*(1+dz*(1-U))
    return abs(first)**2+((t.real-C)*second.real+t.imag*second.imag) < 0

def run(top):
    eps=F(1,32)
    ts=[F(-13,4),-eps,eps,F(13,4)]
    us=[F(0),eps,F(32) if top else F(17,32)]
    todo=[(u,v,t,s,u==0 and t==-eps,0) for u,v in zip(us,us[1:]) for t,s in zip(ts,ts[1:])]
    count=[0,0]
    depth=0
    while todo:
        a,b,c,d,corner,n=todo.pop()
        assert n<70
        depth=max(depth,n)
        if check(top,a,b,c,d,corner):
            count[corner]+=1
        elif b-a > d-c:
            m=(a+b)/2
            todo.extend([(a,m,c,d,corner,n+1),(m,b,c,d,corner,n+1)])
        else:
            m=(c+d)/2
            todo.extend([(a,b,c,m,corner,n+1),(a,b,m,d,corner,n+1)])
    print("top" if top else "left","direct",count[0],"corner",count[1],"max depth",depth,flush=True)

if __name__=="__main__":
    run(True)
    run(False)
