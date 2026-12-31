"""Exact finite checks for Identity.md. Standard library only."""
from fractions import Fraction as F
from math import comb, gcd, isqrt, lcm
from hashlib import sha256
from pathlib import Path
import json

def theta(n):
    r = isqrt(2*n)
    A = [0]*(n+1)
    B = [0]*(n+1)
    for x in range(-r,r+1):
        for y in range(-r,r+1):
            a = x*x+x*y+6*y*y
            b = 2*x*x+x*y+3*y*y
            if 0<a<=n: A[a]+=1
            if 0<b<=n: B[b]+=1
    return [(x+2*y)//2 for x,y in zip(A,B)],[(x-y)//2 for x,y in zip(A,B)]

def primes(n):
    sieve=bytearray([1])*(n+1)
    for p in range(2,n+1):
        if sieve[p]:
            yield p
            for j in range(p*p,n+1,p): sieve[j]=0

def multiply(a,b,k):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(k+1)]

def order(p,m):
    t,j=p%m,1
    while t!=1%m:
        t,j=(t*p)%m,j+1
    return j

def tables(n):
    m,a=theta(n)
    tests=0
    examples={}
    for p in primes(n):
        f,deg={(2,2):(1,6),(0,0):(2,6),(2,-1):(3,6),(1,1):(1,3)}[m[p],a[p]]
        assert (deg==3)==(p==23)
        powers=[1]
        while powers[-1]*p<=n: powers.append(powers[-1]*p)
        K=len(powers)-1
        mass,signed=[m[r] for r in powers],[a[r] for r in powers]
        H=multiply(mass,multiply(signed,signed,K),K)
        # coefficients of t*H'/H by direct inversion
        trace=[0]
        for i in range(1,K+1):
            trace.append(i*H[i]-sum(trace[j]*H[i-j] for j in range(1,i)))
        for M in [1,2,3,4,5,7,8,11,23,24,46,60]:
            if gcd(M,p)!=1: continue
            phi=sum(gcd(M,q)==1 for q in range(M))
            step=lcm(f,order(p,M))
            assert deg*phi%step==0
            # average twists via exact character orthogonality
            U=[1]
            for i in range(1,K+1):
                v=-phi*sum(trace[j]*U[i-j] for j in range(1,i+1)
                           if pow(p,j,M)==1%M)
                assert v%i==0
                U.append(v//i)
                val=(-1)**(i//step)*comb(deg*phi//step,i//step) if i%step==0 else 0
                assert val==U[i]
                if val:
                    assert pow(p,i,M)==1%M
                    if p!=23 and i==1:
                        assert (m[p],a[p])==(2,2)
                        examples.setdefault(M,[]).append(p)
                tests+=1
    return {'prime_power_checks':tests,'first_marked':{M:xs[:4] for M,xs in examples.items()}}

def local():
    tests=0
    for M in range(1,33):
        D=6*sum(gcd(M,q)==1 for q in range(M))
        for o in {order(p,M) for p in range(1,M+1) if gcd(p,M)==1}:
            for f in (1,2,3):
                L=lcm(f,o)
                for N in (1,2,3,8,16,32,64):
                    for j in range(N):
                        inv=[1,-D*N if L==1 else 0,
                             comb(D*N,2) if L==1 else (-D*N//2 if L==2 else 0)]
                        flip=[1, D*j if L==1 else 0,inv[2]]
                        rem=multiply(flip,[1,-D*j if L==1 else 0,
                           comb(D*j,2) if L==1 else (-D*j//2 if L==2 else 0)],2)
                        r=D if L==1 else 0
                        r2=D if L<=2 else 0
                        wedge=(r*r-r2)//2
                        assert rem==[1,0,(N+j)*(wedge+D*(N-j-1)//2*r)]
                        tests+=1
    return tests

def weights():
    tests=0
    maxerr=F(0)
    for R in range(1,21):
        L,N=2*R,16*R
        x=[F(j,N) for j in range(L)]
        B=[F(1)]
        for a in x[1:]:
            B=[u+a*v for u,v in zip(B+[0],[0]+B)]
        Q=B[:R+1]
        ratio=sum(B)/sum(Q)
        def residue(a):
            t=-1/a
            v=t**R*sum(b*t**j for j,b in enumerate(Q))*ratio/(1-t)
            for b in x:
                if a!=b:v/=1+b*t
            return v
        coeff=[residue(a) for a in x[1:]]
        coeff=[-1-sum(coeff)]+coeff
        bound=F(1,4)*F(32,49)**R
        for k in range(121):
            w=1+sum(c*(-a)**k for a,c in zip(x,coeff))
            if k<R: assert w==0
            else:
                assert abs(w-1)<=bound
                maxerr=max(maxerr,abs(w-1))
            tests+=1
    return {'weight_checks':tests,'max_error':str(maxerr)}

def correction():
    tests=0
    for m,a in ((2,2),(2,-1),(0,0),(1,1)):
        b=[1,-a,m-1]+[0]*126
        q=[1,a,int(m!=1)]+[0]*126
        assert multiply(b,q,128)==[1,0,-a,0,m-1]+[0]*124
        if m==0:
            c=[1]+[0 if j%2 else 2*(-1)**(j//2) for j in range(1,129)]
            assert multiply(q,c,128)==b
        if m!=1:
            g=[(-1)**j*v for j,v in enumerate(b)]
            assert multiply(g,[1,0,1-m]+[0]*126,128)==multiply(q,[1,0,-1]+[0]*126,128)
        tests+=1
    return tests

if __name__=='__main__':
    print(json.dumps({'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
      'ellipse':tables(50000),'second_degree':local(),'weights':weights(),
      'parity_local_tables':correction()},indent=2))

