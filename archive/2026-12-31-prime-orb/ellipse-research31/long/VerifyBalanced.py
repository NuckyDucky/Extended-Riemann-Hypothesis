"""Finite cancellation test independent of the growth hypotheses in Balanced.md."""
import json,pathlib,hashlib
from fractions import Fraction as F
from VerifyDelay import W,V,P

def correction(v,t):
    # Intentionally varies with the delay, just as the interpolation data do.
    return V(t)+(v+1/v)*P(t)

def lam(n):
    return ((13*n+29)%53)-26

def raw(v,x):
    mmax=int(1/(v*x))
    out=F()
    for m in range(1,mmax+1):
        if m*x*v>=1:continue
        out+=((m*5+2)%17)*(sum(lam(n)*W(m*n*x) for n in range(int(v)+1,int(1/(x*m))+1))-v*correction(v,m*x*v))
    return out

def balanced(z,y,d):
    x=F(d,z)
    out=F()
    for m in range(1,int(z/y)+1):
        if y*m>=z: continue
        out+=((m*5+2)%17)*(-sum(lam(n)*W(m*n*x) for n in range(int(y/d)+1,int(y)+1))
                          -y*correction(y,y*m*x)+y/d*correction(y/d,y*m/z))
        assert y/d*V(y*m/z)-y*V(y*m*x)>=0
    return out

if __name__=='__main__':
    cases=0
    for z in [F(25),F(36),F(49),F(64),F(81),F(100),F(121),F(144),F(289),F(400),F(625),F(729),F(900),F(2501,3)]:
        for q in [F(1),F(5,4),F(3,2)]:
            y=(int(float(z)**0.5)+int(int(float(z)**0.5)**2<z))*q
            for d in range(1,int(z/y)+1):
                if y*d>=z:continue
                x=F(d,z)
                assert raw(y,x)-raw(y/d,x)==balanced(z,y,d)
                cases+=1
    print(json.dumps({'sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
         'exact_rational_delay_differences':cases,
         'note':'Dense signed synthetic lambda and bounded synthetic g, rational compact W and P_v. Finite identities and V sign only, no asymptotic test.'},indent=2))
