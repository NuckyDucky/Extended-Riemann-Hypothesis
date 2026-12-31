"""Rational Bernstein sign certificate for the corrected discriminant -23 mass transform."""
from fractions import Fraction as F
from math import factorial as fac, comb, prod
import hashlib, json
from pathlib import Path
N=460
m=8
D=120
S=10**100
def atanhlow(a,b):
    # returns a fixed-point lower bound on twice the inverse hyperbolic tangent
    v=S*a//b
    h=0
    for j in range(120):
        h+=2*v//(2*j+1)
        v=v*a*a//(b*b)
    return h
assert 2*S*9<8*3**241
l2=atanhlow(1,3)
def expo(n):
    k=n.bit_length()-1
    h=k*l2+atanhlow(n-2**k,n+2**k)
    assert 0<=h<=7*S-5000
    v=S
    p=[v]
    for j in range(1,D+1):
        v=(-v*h)//(S*j)
        p.append(v)
    return p
def scale(P,x):
    return [v*x for v in P]
def add(P,Q):
    A=[0]*max(len(P),len(Q))
    for j,v in enumerate(P):A[j]+=v
    for j,v in enumerate(Q):A[j]+=v
    return A
def mul(P,Q):
    A=[0]*(len(P)+len(Q)-1)
    for i,p in enumerate(P):
        if p:
            for j,q in enumerate(Q):
                A[i+j]+=p*q
    return A
def roundscale(P,x):
    return [(p*x.numerator)//x.denominator for p in P]
def push(P):
    return [0]+P
def deriv(P):
    return [i*p for i,p in enumerate(P) if i]
def divx(P):
    assert P[0]==0
    return P[1:]
# Rational Bernoulli numbers via recurrence.
B=[F(1)]
for n in range(1,2*m+1):
    B.append(-sum(comb(n+1,j)*v for j,v in enumerate(B))/(n+1))
assert B[2]==F(1,6) and B[16]==F(-3617,510)
# EM regular part after separating the integral term.
def regular(q,b):
    p=expo(b)
    A=roundscale(p,F(1,2*b))
    rise=[1]
    for j in range(1,2*m):
        rise=mul(rise,[j,1])
        if j%2:
            c=B[j+1]*F(q**j,fac(j+1)*b**(j+1))
            A=add(A,roundscale(mul(p,rise),c))
    return A
Q={r*r%23 for r in range(1,23)}
Z=[]
L=[]
for j in range(1,N+1):
    e=0 if j%23==0 else 1 if j%23 in Q else -1
    p=roundscale(expo(j),F(1,j))
    Z=add(Z,p)
    L=add(L,scale(p,e))
Z=add(expo(N+1),push(add(Z,regular(1,N+1))))
tail=[]
for j in range(1,24):
    e=0 if j==23 else 1 if j in Q else -1
    if e:
        tail=add(tail,scale(expo(N+j),e))
        L=add(L,scale(regular(23,N+j),e))
L=add(L,roundscale(divx(tail),F(1,23)))
G=mul(Z,L)
a=F(G[1],G[0])
beta=a*a-2*F(G[2],G[0])
assert 19*S*S<10*G[0]<21*S*S
assert F(155,1000)<a<F(1555,10000)
assert F(472,10000)<beta<F(48,1000)
Q=divx(divx(add(deriv(G),mul(G,[-a,beta]))))
# Test positivity on [0,2] by conversion to Bernstein basis of full degree.
d=len(Q)-1
A=[F(v*2**j,comb(d,j)*S*S) for j,v in enumerate(Q)]
coeff=[sum(comb(k,j)*A[j] for j in range(k+1)) for k in range(d+1)]
assert min(coeff)>F(108,1000)
assert abs(G[2])*10<S*S
assert F(-2952066675,10**10)<-Q[0]/S**2<F(-2952066674,10**10)
err=F(4*prod(4+i for i in range(2*m))*22,120**(2*m)*15)
assert err<F(1,10**16)
assert 2*F(18**121,fac(121))<F(1,10**44)
assert 10**12 * 3**120 < 10**70
assert 2*(F(7,80)+F(11,270)+F(11,180)+F(1,36)) < F(438,1000)
print(json.dumps(dict(N=N,D=D,m=m,S=str(S),a=float(a),beta=float(beta),R=G[0]/S**2,
    bernstein_degree=d,bernstein_lower_millionths=int(min(coeff)*10**6),
    kappa_approx=float(-Q[0]/S**2),
    sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),indent=2))

