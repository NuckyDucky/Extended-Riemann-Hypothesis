"""Exact arithmetic in the ordered-root basis for x^3=x+1. Standard library only."""
from itertools import product,permutations
from functools import lru_cache
from math import isqrt
import json
Z=(0,)*6
E=[tuple(int(i==j) for j in range(6)) for i in range(6)]
one,x,x2,y,xy,x2y=E
def add(*a):return tuple(map(sum,zip(*a)))
def scale(n,a):return tuple(n*t for t in a)
def sub(a,b):return add(a,scale(-1,b))
z=scale(-1,add(x,y))
@lru_cache(None)
def mon(i,j):
    if i>=3:return add(mon(i-3,j),mon(i-2,j))
    if j>=2:return sub(sub(mon(i,j-2),mon(i+2,j-2)),mon(i+1,j-1))
    return E[i+3*j]
M=[[mon(i%3+j%3,i//3+j//3) for j in range(6)] for i in range(6)]
def mul(a,b):return add(Z,*(scale(s*t,M[i][j]) for i,s in enumerate(a) for j,t in enumerate(b) if s*t))
def powers(a,k):
    v=one
    for _ in range(k):v=mul(v,a)
    return v
def det(m):
    m=[list(r) for r in m]; n=len(m); d=1; sign=1
    for i in range(n-1):
        if not m[i][i]:
            j=next((j for j in range(i+1,n) if m[j][i]),None)
            if j is None:return 0
            m[i],m[j]=m[j],m[i]; sign*=-1
        for j in range(i+1,n):
            for k in range(i+1,n):
                v=m[i][i]*m[j][k]-m[i][k]*m[j][i]
                assert v%d==0
                m[j][k]=v//d
        d=m[i][i]
    return sign*m[-1][-1]
def norm(a):return det([mul(a,e) for e in E])
def trace(a):return sum(mul(a,e)[i] for i,e in enumerate(E))
def prime(n):return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def ev(a,i,j):return sum(c*i**(k%3)*j**(k//3) for k,c in enumerate(a))
def roots(p):return [i for i in range(p) if (i**3-i-1)%p==0]
def subst(i,j):return [one,i,mul(i,i),j,mul(i,j),mul(mul(i,i),j)]
def infnorm(A):return max(sum(map(abs,r)) for r in zip(*A))
gram=[[trace(mul(i,j)) for i in E] for j in E]
delta=mul(mul(sub(x,y),sub(x,z)),sub(y,z))
assert mul(delta,delta)==scale(-23,one)
assert det(gram)==-23**3
triple=[sub(x2,one),x,one]
dual23=[scale(-1,mul(delta,a)) for a in [scale(-1,mul(z,t)) for t in triple]+triple]
assert [[trace(mul(i,j)) for i in E] for j in dual23]==[list(scale(23,e)) for e in E]
autos=[subst(i,j) for i,j in permutations((x,y,z),2)]
assert all(abs(det(m))==1 for m in autos)
assert all(mul(m[i],m[j])==add(*(scale(v,s) for v,s in zip(M[i][j],m))) for m in autos for i in range(6) for j in range(6))
def witness():
    for a in product(range(-2,3),repeat=6):
        q=norm(a)
        if not (1000<=q<=2500 and prime(q)):continue
        r=roots(q)
        assert len(r)==3
        choices=[(i,j) for i,j in permutations(r,2) if ev(a,i,j)%q==0]
        assert len(choices)==1
        i,j=choices[0]
        lift=lambda t:t+q*(-((t**3-t-1)//q)*pow(3*t*t-1,-1,q)%q)
        i2,j2=map(lift,(i,j))
        assert (i2**3-i2-1)%(q*q)==(j2**3-j2-1)%(q*q)==0
        assert ev(a,i2,j2)%q==0 and ev(a,i2,j2)%(q*q)!=0
        return dict(alpha=a,q=q,roots=r,prime=choices[0],lift_q2=[i2,j2],alpha_mod_q2=ev(a,i2,j2)%(q*q))
w=witness();assert w
assert roots(23)==[3,10]
assert (3*10**2-1)%23==0
for p in [59,w["q"]]:
    A=[tuple(i**(k%3)*j**(k//3) for k in range(6)) for i,j in permutations(roots(p),2)]
    assert det(A)**2%p==det(gram)%p!=0
assert all(all((i**3-i-1)%p==0 for i in roots(p)) for p in [23,59])
print(json.dumps(dict(order="1 x x^2 y xy x^2y",gram=gram,det=det(gram),delta=delta,dual_times_23=dual23,
    automorphism_bounds=list(map(infnorm,autos)),product_bound=max(sum(abs(M[i][j][k]) for i in range(6) for j in range(6)) for k in range(6)),
    witnesses=w),indent=2))
