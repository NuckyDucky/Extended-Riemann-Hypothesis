"""Finite rational checks for RawLabels, QuadraticLabels and TraceRank."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod, lcm, gcd

Q=[[1,1,1,-1],[1,-1,1,1],[1,1,-1,1],[1,-1,-1,-1]]
A=[[1,1,-2],[1,-1,0],[1,1,1]]
I=list(product(range(4),range(3)))
M=[[Q[a][b]*A[c][d] for b,d in I] for a,c in I]
D=[[F(t*[1,3,2][c],24) for t in row] for (a,c),row in zip(I,M)]
def transpose(m): return list(zip(*m))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mm(x,y): return [[dot(a,b) for b in transpose(y)]for a in x]
def denom(m): return lcm(*(x.denominator for row in m for x in row))
def identity(m):
    assert all(t==int(i==j) for i,row in enumerate(m) for j,t in enumerate(row))

identity(mm(M,transpose(D)))
B=mm(transpose(D),D)
assert denom(B)==72 and B[0][2]==F(1,72)
for x,y in product(transpose(M),repeat=2):
    cols=[a*b for a,b in zip(x,y)]
    assert all(dot(d,cols).denominator==1 for d in transpose(D))
print("All 144 column products integral. Two-input equality denominator",denom(B))

def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f
def conj(x): return x[0],-x[1],-x[2],-x[3]
t=(F(1,2),)*4
codes=[mul(tuple(F(i,2) for i in row),r) for row in Q for r in ((1,0,0,0),t,mul(t,t))]
for i,x in enumerate(codes):
    for j,y in enumerate(codes):
        a,b,c,d=mul(conj(y),x)
        assert a*a*(1-4*b*b)==int(i==j)
print("All 144 relative quaternion tests pass")

def stencil(K,p):
    if p>K:
        return list(range(1,K+1))
    result=[]
    h=1
    while h<=K:
        for b in range(1,min(p*h-1,K)+1):
            if b%p and len(result)<K:
                result.append(h*b)
        h*=p
    assert len(set(result))==K
    return result

def inverse(S):
    k=len(S)-1
    rows=[]
    for m in S:
        poly=[1]
        for b in S:
            if b!=m:
                poly=[b*a-z for a,z in zip([0]+poly,poly+[0])]
        scale=F(m**k,prod(b-m for b in S if b!=m))
        rows.append([scale*c for c in poly])
    return rows

def egcd(a,b):
    if b==0:return (1,0,a)
    x,y,d=egcd(b,a%b)
    return y,x-(a//b)*y,d

def selectors(K):
    k=K-1
    primes=[p for p in range(2,K+1) if all(p%d for d in range(2,p))]
    W={}
    scale=0
    S0=stencil(K,K+1)
    B=inverse(S0)
    for p in [K+1]+primes:
        S=stencil(K,p)
        C=inverse(S)
        e=denom(C)
        if p<=K:
            assert gcd(e,p)==1
        u,v,scale=egcd(scale,e)
        for m in W:
            W[m]=[u*x for x in W[m]]
        for m,row in zip(S,C):
            W[m]=[a+v*e*b for a,b in zip(W.get(m,[0]*K),row)]
    assert scale==1
    for m,row in W.items():
        assert any(m%a==0 and m//a<=K for a in range(1,K+1))
        if m>K:
            modulus=factorial(k)*m**k
            V=[F(1,m**j) for j in range(K)]
            for i,x in enumerate(row):
                row[i]=x%modulus
                for b,r in enumerate(B):
                    W[b+1][i]+=(x-row[i])*dot(r,V)
    assert denom(W.values())==1
    identity(mm([[F(1,m**j) for m in W] for j in range(K)],list(W.values())))
    return len(W),max(abs(int(t)).bit_length() for row in W.values() for t in row)

for K in range(1,21):
    num,height=selectors(K)
    if K in (1,3,4,8,12,16,20):
        print("K",K,"nodes",num,"max bits",height)
print("All quadratic selectors K=1..20 exact after integer reduction")

def matrix_inverse(M):
    n=len(M)
    P=[row+[F(i==j) for j in range(n)] for i,row in enumerate(M)]
    for i in range(n):
        pivot=P[i][i]
        P[i]=[x/pivot for x in P[i]]
        for h in range(n):
            if h!=i:
                P[h]=[x-P[h][i]*y for x,y in zip(P[h],P[i])]
    return [r[n:] for r in P]

def unit(b,m):
    t=dot(b,b)
    return tuple(F(x,m*m+t) for x in [m*m-t]+[2*m*a for a in b])

def kernel(x,L):
    # Square of the normalized squared modulus of a geometric sum.
    a,b=F(1),x
    v=F(L)
    for h in range(1,L):
        v+=2*(L-h)*b
        a,b=b,2*x*b-a
    return (v/L**2)**2

m=2
grid=[unit(c,m) for c in product(range(m),repeat=3)]
G=[[kernel(dot(a,b),32*m) for b in grid]for a in grid]
assert max(sum(row) for row in G)<F(65,64)
V=matrix_inverse(G)
assert max(sum(map(abs,row))for row in V)<=F(64,63)
identity(mm(mm(G,mm(V,V)),G))
print("8 rational quaternions, exact degree-126 dual Gram readout passes")

for A in (1,2,3,5):
    N=16
    M=N**A
    for d in (2,3):
        if A*(d-1)>A+3: continue
        W=[[F(M)**(j-i) for j in range(d)]for i in range(d)]
        assert N**(A+9)%denom(W)==0
        for i,j in product(range(d),repeat=2):
            assert W[i][j]==W[i][0]*W[0][j]
            assert abs(W[i][j]-int(i==j)-M*(int(W[i][j]/M)))<=F(1,M)
print("Modular rank-one blocks and dyadic denominators pass")
