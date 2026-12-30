"""Outward integer enclosures of the stopped, prime-only Delta kernel."""
from math import isqrt, sqrt, log, fsum
from fractions import Fraction as Q
import json
from Dip import ROOT, S, ln, delta, sha
from TowerTest import primes,J

def enclose(tau,X):
    prefix=[0]*J
    last=1
    count=0
    low=high=0
    gap=mass=0
    # The previous prefix is held through the open interval (last,stop).
    def add(stop):
        v=sum(x*x<<(J-i-1) for i,x in enumerate(prefix))
        a,b=(stop**2-last**2)*v,(last**2*stop**2*S**3)<<J
        return a//b,-((-a)//b)
    for p in primes():
        if p>=X:break
        l,h=add(p)
        low+=l
        high+=h
        a,b=ln(p)
        root=isqrt(p*S*S)
        v=a*root//S
        u=-((-b*(root+1))//S)
        assert 0<=v<=u and tau[p]**2<=4*p**11
        gap+=(u-v+p-1)//p
        mass+=(v+p-1)//p
        t=(abs(tau[p])*S*S//((root+1)*p**5))*(-1 if tau[p]<0 else 1)
        assert abs(t)<=2*S
        r,s=0,S
        for i in range(J):
            r,s=s,(t*s)//S-r
            prefix[i]+=v*s
        last=p
        count+=1
    l,h=add(X)
    low+=l
    high+=h
    error=4*(gap+((3*J*J+J)*mass+S-1)//S)
    a=max(0,isqrt(low*S)-error)
    b=isqrt(high*S)+1+error if count else 0
    tail=Q((J*J+6*J+11)*(gap+mass)**2,2**J*S*S)
    left=a*a//S
    right=-((-b*b)//S)-((-tail*S)//1)
    out=dict(X=X,primesBeforeStop=count,lower=left,upper=right,
             firstJNormErrorUpper=error,tailEnergyUpper=-((-tail*S)//1))
    if X<=256:
        xs=[]
        for p in primes():
            if p>=X:break
            xs.append((p,tau[p]/p**5.5,sqrt(p)*log(p)))
        direct=fsum(a*b*(1/max(p,q)**2-1/X**2)*(12/(9-10*x*y+4*(x*x+y*y))-1)
                   for p,x,a in xs for q,y,b in xs)
        assert left/S-1e-13 <= direct <= right/S+1e-13
        out['directNumerical']=direct
    return out

def run():
    assert __debug__
    tau,digest=delta()
    xs=[enclose(tau,2**(2**k)) for k in range(5)]
    assert all(a['upper']<b['lower'] for a,b in zip(xs,xs[1:]))
    assert [a['primesBeforeStop'] for a in xs]==[0,2,6,54,6542]
    totals={s:sum(x[s]*(4**(4-k)) for k,x in enumerate(xs)) for s in ['lower','upper']}
    totals['scale']=4**4*S
    out=dict(J=J,scale=S,intervals=xs,partialStack=totals,coefficients=digest,
             hashes={n:sha(n) for n in ['NestedTest.py','TowerTest.py','Dip.py','coefficients.py']})
    (ROOT/'NestedTest.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':run()
