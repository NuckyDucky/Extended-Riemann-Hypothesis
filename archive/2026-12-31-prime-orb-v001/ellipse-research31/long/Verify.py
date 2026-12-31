"""Independent finite checks for Principal.md. Standard library, no external data."""
from fractions import Fraction
from math import comb, factorial, isqrt
import json, hashlib, pathlib
from itertools import combinations_with_replacement

def ellipse(N):
    # Both forms >= (x^2+y^2)/2.
    R = isqrt(2*N)
    A, B = [0]*(N+1), [0]*(N+1)
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            m, n = x*x+x*y+6*y*y, 2*x*x+x*y+3*y*y
            if 0<m<=N: A[m]+=1
            if 0<n<=N: B[n]+=1
    assert all((a-b)%2==0 for a,b in zip(A,B))
    return [(a-b)//2 for a,b in zip(A,B)],[(a+2*b)//2 for a,b in zip(A,B)]

def harmonic(a,N):
    T=sum(Fraction(a[n],n) for n in range(1,N+1))-Fraction(sum(a[:N+1]),N)
    return T

def A(r,h):
    return sum((-1)**j*comb(r,j)*(1-3*j)**h for j in range(r+1))

def active(j,k,B):
    if k>B or j==0: return [1,-2,1][k] if k<=2 else 0
    return comb(6*j+k-3,k)

def convolution(f,g,n):
    return [sum(f[j]*g[i-j] for j in range(i+1)) for i in range(n+1)]

def direct_sum(r,B,ks):
    ans=0
    for j in range(r+1):
        term=(-1)**j*comb(r,j)
        for k in ks: term*=active(j,k,B)
        ans+=term
    return ans

def check_values(a,m,N):
    primes=[]
    isprime=[False,False]+[True]*(N-1)
    for p in range(2,N+1):
        if not isprime[p]: continue
        primes.append(p)
        for d in range(p*p,N+1,p): isprime[d]=False
    identity=set()
    counts={}
    for p in primes:
        s=(m[p],a[p])
        assert s in {(2,2),(2,-1),(0,0),(1,1)}
        if s==(2,2): identity.add(p)
        assert (s==(1,1))==(p==23)
        counts[str(s)]=counts.get(str(s),0)+1
        powers=[1]
        while powers[-1]*p<=N: powers.append(powers[-1]*p)
        n=len(powers)-1
        f,g=[m[k] for k in powers],[a[k] for k in powers]
        D=convolution(convolution(f,g,n),g,n)
        steps,exponent={(2,2):(1,6),(2,-1):(3,2),(0,0):(2,3),(1,1):(1,3)}[s]
        for i,val in enumerate(D):
            assert val==(comb(exponent+i//steps-1,exponent-1) if i%steps==0 else 0)
    assert len(identity)>=4
    return {'prime_classes':counts,'first_six_principal':sorted(identity)[:6]}

if __name__=='__main__':
    a,m=ellipse(100000)
    assert sum(a[:37])==0
    assert harmonic(a,36)>Fraction(1,3)
    # See the independent |S|<=5*sqrt(x) estimate.
    assert harmonic(a,1024)-Fraction(10,32)>Fraction(1,20)
    singles=0
    for r in range(1,33):
        assert A(r,r)==3**r*factorial(r)
        for h in range(100):
            v=A(r,h)
            assert v==0 if h<r else (-1)**(h+r)*v>0
            singles+=1
    mixed=0
    for r in range(1,11):
        for cap in range(1,r+1):
            for length in range(7):
                for ks in combinations_with_replacement(range(1,cap+2),length):
                    S=direct_sum(r,cap,ks)
                    if cap==1:
                        h=ks.count(1)
                        assert S==(-2)**h*A(r,h)
                    else:
                        if sum(ks)<r or any(k>cap for k in ks): assert S==0
                        assert (-1)**r*S>=0
                    if S: assert length*cap>=r
                    mixed+=1
    print(json.dumps({'sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
         'representation_cutoff':len(a)-1,**check_values(a,m,len(a)-1),
         'H36':str(harmonic(a,36)),'H1024_minus_S1024_over_1024_times_1e9_floor':int(harmonic(a,1024)*10**9),
         'single_mark_cases':singles,'mixed_mark_cases':mixed,
         'A3':[A(3,h) for h in range(8)]},indent=2))
