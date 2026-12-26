"""Integer and rational proof check at the 106 sampling heights.
The analytic reduction is separate from this calculation.
Uses only the standard library and the two rational arithmetic helpers in Axis.py.
"""
from fractions import Fraction as Q
from math import isqrt, factorial
from pathlib import Path
import csv, json, hashlib
from Axis import log_interval, ceilQ

ROOT=Path(__file__).resolve().parent
N=65536
A=Q(3,2)
B=[Q(5,16),Q(5,16),Q(1,4),Q(1,8)]
S=10**12
H=105
E=200000 # 2e-7 on the S scale
F=[A**(k+1)*B[k]/factorial(k) for k in range(4)]

def tau_table():
    # Jacobi. b(q)=Delta(q)/q=a(q)^8. a D b=8 b D a for D=q d/dq.
    tri=[(j*(j+1)//2,(-1)**j*(2*j+1)) for j in range(1,isqrt(2*N)+1)
         if j*(j+1)//2<N]
    b=[1]
    for n in range(1,N):
        s=0
        for k,v in tri:
            if k>n: break
            s+=(9*k-n)*v*b[n-k]
        q,r=divmod(s,n)
        assert not r
        b.append(q)
    return [0]+b

def primes():
    sieve=bytearray([1])*(N+1)
    for p in range(2,N+1):
        if not sieve[p]: continue
        for j in range(p*p,N+1,p): sieve[j]=0
        yield p

def cosines(lower,upper):
    # Base angle log(n)/5. Compute Taylor through degree 32 in exact rationals.
    x=upper/5
    assert 0<=x<=Q(9,4) and 0<=x-lower/5<=Q(7,S)
    y=x*x
    c=Q(1)
    for j in range(16,0,-1): c=1-c*y/((2*j)*(2*j-1))
    v=min(S,max(-S,int(c*S)))
    # The cosine allowance covers rounding, Taylor and variation for all k<=105.
    result=[S,v]
    for k in range(2,H+1): result.append((2*v*result[-1])//S-result[-2])
    return result

def poly(x):
    return F[0]+x*(F[1]+x*(F[2]+x*F[3]))

def enclosure(num,den,lo,hi):
    # lo,hi enclose log(p)*P(log n)/sqrt(n) with positive endpoints.
    l,r=(lo,hi) if num>=0 else (hi,lo)
    return (l*num*S/den)//1,ceilQ(r*num*S/den)

def gamma(x,t):
    # x is the real part of a Gamma_C argument at s=2+it.
    lg=log_interval((x*x+t*t)/(2*Q(314,100))**2)[1]/2
    return B[0]*A*(lg+1/x)+sum(B[j-1]*A**j*(x**(-j)+x**(1-j)/(j-1))
                                 for j in range(2,5))

def tail(degree):
    u=log_interval(N)[1]
    return degree*sum(F[k]*factorial(k+1)*sum(u**j/factorial(j) for j in range(k+2))
                      for k in range(4))/N

def run():
    assert Q(9,4)**33/factorial(33)<Q(1,S)
    assert 10*H**2<E
    assert A==Q(3,2) and F==[A*Q(5,16),A**2*Q(5,16),A**3/8,A**4/48]
    assert (1-6*Q(1,20)**2)/(1+Q(1,20)**2)**4/(1+Q(1,225))**4>Q(95,100)
    tau=tau_table()
    assert tau[1:6]==[1,-24,252,-1472,4830]
    count=0
    sums=[[0]*(H+1) for _ in range(2)]
    for p in primes():
        lp,hp=log_interval(p)
        m,n=1,p
        while n<=N:
            count+=1
            t=tau[n]-(p**11*tau[n//(p*p)] if m>1 else 0)
            assert t*t<=4*n**11
            l,r=lp*m,hp*m
            cs=cosines(l,r)
            u=isqrt(n*S*S)
            assert u*u<=n*S*S<(u+1)**2
            lo=lp*poly(l)*S/(u+1)
            hi=hp*poly(r)*S/u
            for array,num,den in ((sums[0],-t,n**7),(sums[1],2*n**11*t-t**3,n**18)):
                v,w=enclosure(num,den,lo,hi)
                assert v<=w and (v>=0 or w<=0)
                for k,c in enumerate(cs):
                    # Maximize over the rectangle including the cosine error.
                    cmax=c+(E if v>=0 else -E)
                    array[k]+=max(v*cmax,w*cmax)
            n*=p
            m+=1
    out={'N':N,'primePowers':count,'step':'1/5','kMax':H,'roundingScale':S,
         'cosineError':str(Q(E,S)),'bounds':{}}
    with (ROOT/'Strip.csv').open('w',newline='') as g:
        writer=csv.writer(g)
        writer.writerow(['degree','k','height','gammaUpper1e6','finiteUpper1e6','tailUpper1e6','totalUpper1e6'])
        for d,arr in zip((2,4),sums):
            T=tail(d)
            result=[]
            for k,val in enumerate(arr):
                t=Q(k,5)
                G=gamma(Q(15,2),t)+(gamma(Q(37,2),t) if d==4 else 0)
                D=Q(val,S*S)
                bounds=[ceilQ(z*10**6) for z in (G,D,T,G+D+T)]
                writer.writerow([d,k,str(t),*bounds])
                result.append(bounds[-1])
            peak=max(result)
            assert peak<1900000
            out['bounds'][d]={'upperMillionths':peak,'atK':result.index(peak),
                'tailMillionths':ceilQ(T*10**6)}
    out['tableSHA256']=hashlib.sha256((ROOT/'Strip.csv').read_bytes()).hexdigest()
    print(out)
    (ROOT/'Strip.json').write_text(json.dumps(out,indent=2))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    run()
