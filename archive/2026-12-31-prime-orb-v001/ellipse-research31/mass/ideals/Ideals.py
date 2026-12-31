"""Enumerate ideals in Hermite form. Determine classes by short vectors.
Compare with original counts, inverse recurrence and square lifting."""
from math import isqrt,gcd
import hashlib,time,json

def norm(v):x,y=v;return x*x+x*y+6*y*y
def shortest(h,t):
    u,v=(h,0),(t,1)
    while True:
        if norm(v)<norm(u):u,v=v,u
        a,b=u;c,d=v
        q=(2*a*c+a*d+b*c+12*b*d+norm(u))//(2*norm(u))
        if not q:return u
        v=(c-q*a,d-q*b)

def cls(h,t):
    a,b=shortest(h,t)
    i=norm((a,b))//h
    assert i in (1,2)
    if i==1:return 0
    # Generators of (a+bω)*bar J/h, a norm-two ideal.
    assert (a*(t+1)+6*b)%h==0 and (b*t-a)%h==0
    c,d=(a*(t+1)+6*b)//h,(b*t-a)//h
    P=(a%2==c%2==0)
    Q=((a+b)%2==(c+d)%2==0)
    assert P!=Q
    return 2 if P else 1

def run(N=5000):
    t0=time.monotonic()
    mu=[1]*(N+1); eps=[(pow(i,11,23)+1)%23-1 for i in range(N+1)]
    for p in range(2,N+1):
        if all(p%i for i in range(2,isqrt(p)+1)):
            for j in range(p,N+1,p):mu[j]*=-1
            for j in range(p*p,N+1,p*p):mu[j]=0
    L=[[[0,0,0] for j in range(N+1)] for _ in range(3)]
    for h in range(1,N+1):
        for t in range(h):
            if (t*t+t+6)%h:continue
            c=cls(h,t)
            for d in range(1,isqrt(N//h)+1):
                n=d*d*h
                L[0][n][c]+=1
                if mu[d]*mu[h] and gcd(h,d)==1 and d%23:
                    L[1][n][c]+=mu[h]*eps[d]
                    L[2][n][c]+=1
    A=[0]*(N+1); B=A.copy()
    M=isqrt(2*N)
    for x in range(-M,M+1):
        for y in range(-M,M+1):
            a=x*x+x*y+6*y*y;b=2*x*x+x*y+3*y*y
            if 0<a<=N:A[a]+=1
            if 0<b<=N:B[b]+=1
    for i,(a,b,c) in enumerate(L[0]):assert 2*a==A[i] and 2*b==2*c==B[i]
    for l in L:
        assert all(b==c for a,b,c in l)
    for w in (-1,2):
        a,b,q=([r+w*s for r,s,t in l] for l in L)
        B=[0]*(N+1); Q=B.copy()
        for d in range(1,N+1):
            for k in range(1,N//d+1):B[d*k]+=a[k]*b[d]
            for k in range(1,N//(d*d)+1):Q[d*d*k]+=a[k]*b[d]
        assert B==[0,1]+[0]*(N-1)
        assert Q==q
    return dict(norms=N,ideals=sum(map(sum,L[0])),squarefree=sum(map(sum,L[2])),
                sha256=hashlib.sha256(open(__file__,'rb').read()).hexdigest(),seconds=time.monotonic()-t0)

if __name__=='__main__':print(json.dumps(run(),indent=2))
