"""A rigorous enclosure for all degrees at N=9 and a separate small numerical test.
Only the Python standard library and the previously computed Delta coefficients.
"""
from math import sqrt,log,fsum,comb,factorial,isqrt
from fractions import Fraction as Q
import json
from Dip import ROOT, S, P, ln, weight, delta, sha

J=80

def primes():
    sieve=bytearray([1])*(P+1)
    for n in range(2,P+1):
        if not sieve[n]:continue
        for j in range(n*n,P+1,n):sieve[j]=0
        yield n

def enclose(tau):
    # All prefix integers have scale S^2. Quadratic forms are rounded only after
    # summing the first J weighted squares, each at its exact dyadic weight.
    prefix=[0]*J
    last=1
    count=0
    low=high=0
    deltaSum=mass=0
    def add(num,den):
        v=sum(x*x<<(J-i-1) for i,x in enumerate(prefix))
        a,b=num*v,(den*S**3)<<J
        return a//b,-((-a)//b)
    assert ln(P)[0]>27*S//2
    for p in primes():
        a,b=ln(p)
        if b<9*S//2:continue
        if a>27*S//2:break
        assert a>=9*S//2 and b<=27*S//2
        l,h=add(p*p-last*last,last**2*p**2)
        low+=l
        high+=h
        root=isqrt(p*S*S)
        x,y,q=weight(a,b)
        v=x*root//(q*S)
        u=-((-y*(root+1))//(q*S))
        assert 0<=v<=u
        deltaSum+=(u-v+p-1)//p
        mass+=(v+p-1)//p
        assert tau[p]*tau[p]<=4*p**11
        t=(abs(tau[p])*S*S//((root+1)*p**5))*(-1 if tau[p]<0 else 1)
        assert abs(t)<=2*S
        r,s=0,S
        for i in range(J):
            r,s=s,(t*s)//S-r
            prefix[i]+=v*s
        last=p
        count+=1
    l,h=add(1,last**2)
    low+=l
    high+=h
    assert (count,last)==(58718,729413)
    # See Tower.md for the degree-uniform perturbation estimate.
    error=4*(deltaSum+((3*J*J+J)*mass+S-1)//S)
    a=isqrt(low*S)-error
    b=isqrt(high*S)+1+error
    assert a>0
    tail=Q((J*J+6*J+11)*(deltaSum+mass)**2,2**J*S*S)
    left=a*a//S
    right=-((-b*b)//S)-((-tail*S)//1)
    assert 428108*S//10**6<left<=right<428109*S//10**6
    return dict(N=9,J=J,primeCount=count,last=last,scale=S,lower=left,upper=right,
                firstJNormErrorUpper=error,tailEnergyUpper=-((-tail*S)//1),
                massUpper=mass+deltaSum,totalAmplitudeErrorUpper=deltaSum)

def numerical(tau,N):
    # Direct ordered prime pairs versus an independent prefix computation.
    xs=[]
    for p in primes():
        v=log(p)
        if v<N/2:continue
        if v>3*N/2:break
        d=min(v-N/2,3*N/2-v)
        w=fsum((-1)**j*comb(N,j)*max(d-j,0)**(N-1) for j in range(N+1))/factorial(N-1)
        xs.append((p,tau[p]/p**5.5,sqrt(p)*v*w))
    def pairs():
        for p,x,a in xs:
            for q,y,b in xs:
                yield a*b/max(p,q)**2*(12/(9-10*x*y+4*(x*x+y*y))-1)
    direct=fsum(pairs())
    prefix=[0.]*J
    values=[]
    for i,(p,t,w) in enumerate(xs):
        r,s=0.,1.
        for j in range(J):
            r,s=s,t*s-r
            prefix[j]+=w*s
        coeff=1/p**2-(1/xs[i+1][0]**2 if i+1<len(xs) else 0.)
        values.append(coeff*fsum(x*x/2**(j+1) for j,x in enumerate(prefix)))
    first=fsum(values)
    assert abs(first-direct)<1e-11
    return dict(N=N,primes=len(xs),pairs=len(xs)**2,direct=direct,first80=first,
                absDifference=abs(first-direct))

def run():
    tau,digest=delta()
    out=dict(interval=enclose(tau),numerical=[numerical(tau,n) for n in range(2,7)],
             coefficients=digest,hashes={n:sha(n) for n in ['TowerTest.py','Dip.py','coefficients.py']})
    print(out)
    (ROOT/'TowerTest.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions')
    run()
