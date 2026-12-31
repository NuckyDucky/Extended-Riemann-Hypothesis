"""Independent rational enclosure, no imports from Moment.py."""
from fractions import Fraction as F
from itertools import accumulate
from math import factorial
from hashlib import sha256
from pathlib import Path
import json
q=23
N=230000
S=10**36
assert 9*S < 4*3**81
chi=[0 if i==23 else 1 if pow(i,11,23)==1 else -1 for i in range(1,24)]
assert sum(chi)==0 and N%q==0
A=list(accumulate(chi))
B=list(accumulate(a-3 for a in A))
C=list(accumulate(b-3 for b in B))
assert B[-1]==C[-1]==0
H=max(map(abs,C))
# Compute lower endpoint of log n by summing log((t+1)/t), with exact fixed-point powers.
l=0
s=[[0]*4 for _ in range(2)]
for n in range(1,N+2):
    assert l+161*n < 13*S
    if n>=N:
        assert l>9*S
        if n==N: L=F(l,S)
        if n==N+1:
            L1=F(l,S)
            break
    power=S
    for j in range(4):
        s[0][j]+=power//n
        s[1][j]+=chi[(n-1)%23]*power//n
        power=power*l//S
    d=2*n+1
    t=S//d
    for j in range(40):
        if not t:break
        l+=2*t//(2*j+1)
        t//=d*d
# Interval arithmetic with explicit endpoints. Log error <=161*(N+1)/S < 1e-27.
# Power floor contributions <= 1+13+169 units plus the final /n floor.
# Sum over N terms <= N*(184+3*13**2*161*(N+1))/S < 1e-19.
assert F(N*(184+3*13**2*161*(N+1)),S)<F(1,10**19)
def vec(a,e=0):return (a-e,a+e)
def mul(*vs):
    lo=hi=1
    for a,b in vs:
        w=(lo*a,lo*b,hi*a,hi*b)
        lo,hi=min(w),max(w)
    return (lo,hi)
def add(*vs):return tuple(map(sum,zip(*vs)))
def output(v):
    D=10**12
    return [v[0]*D//1,-((-v[1])*D//1)]
z=[vec(F(1))]
ell=[]
for j in range(4):
    factor=vec(F((-1)**j,factorial(j)))
    # estimate all rounded partial and endpoint errors by 1e-18
    # A=3+diff B and B=3+diff C. 3f(N+1)+3Δf(N+1)=3f(N)-3Δ²f(N).
    err=F(1,10**18)+F(2*(H+3)*13**j,N**3)
    ell.append(mul(factor,vec(F(s[1][j],S)+3*L**j/N,err)))
    if j<3:
        raw=F(s[0][j],S)-L**(j+1)/(j+1)-L**j/(2*N)
        err=F(1,10**18)+F(13**j,8*N**2)
        z.append(mul(factor,vec(raw,err)))
R,a,b,c=[add(*(mul(ell[j],z[k-j]) for j in range(k+1))) for k in range(4)]
assert R[0]>0
inv=(1/R[1],1/R[0])
K=add(mul(vec(-3),c),mul(vec(3),a,b,inv),mul(vec(-1),a,a,a,inv,inv))
ref=json.loads(Path('../obstruction/Moment.json').read_text())
assert ref['sha256']==sha256(Path('../obstruction/Moment.py').read_bytes()).hexdigest()
for name,vals in [('L',ell),('zeta',z),('mass',[R,a,b,c]),('kappa',[K])]:
    for (l,h),(x,y) in zip([ref[name]] if name=='kappa' else ref[name],vals):
        assert F(str(l))<=x<=y<=F(str(h))
print(json.dumps(dict(scale=10**12,N=N,H=H,L=list(map(output,ell)),zeta=list(map(output,z)),mass=list(map(output,[R,a,b,c])),kappa=output(K),reference=ref['sha256']),indent=2))
