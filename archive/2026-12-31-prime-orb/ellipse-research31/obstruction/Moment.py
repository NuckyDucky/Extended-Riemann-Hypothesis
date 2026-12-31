"""Rational certificate of the first mass-kernel moment for D=-23."""
from fractions import Fraction as F
import json,hashlib
from pathlib import Path
S=10**22
N=1150000
steps=25
def logmant(a,b):
    # two times artanh(a/b), a/b <= 1/3. Every operation rounds down.
    t=S*a//b
    val=0
    for i in range(steps):
        val+=2*t//(2*i+1)
        t=t*a*a//(b*b)
    return val
# fixed point error per t is <=9/8. Each summand error < 4 units.
assert 2*S*9 < 8*3**(2*steps+1)
M=4*steps+1
log2=logmant(1,3)
eps={i*i%23 for i in range(1,23)}
v=[0]*4
w=[0]*3
for n in range(1,N+1):
    k=n.bit_length()-1
    x=k*log2+logmant(n-2**k,n+2**k)
    y=x+(k+1)*M
    assert 0<=x<=y<14*S
    e=0 if n%23==0 else 1 if n%23 in eps else -1
    for j in range(4):
        v[j]+=e*(-x)**j//n
        if j<3:w[j]+=(-x)**j//n
# Absolute log-power error in each signed sum, including floor error.
class I:
    def __init__(self,a,b=None):
        self.a=F(a);self.b=F(a if b is None else b)
    def __add__(self,q):return I(self.a+q.a,self.b+q.b)
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,q):return self+-q
    def __mul__(self,q):
        v=[x*y for x in (self.a,self.b) for y in (q.a,q.b)]
        return I(min(v),max(v))
    def inv(self):
        assert self.a>0
        return I(1/self.b,1/self.a)
    def bounds(self):return [self.a*10**9//1/1e9,-((-self.b)*10**9//1)/1e9]
fac=[1,1,2,6]
def approx(V,j):
    assert j>0
    er=F(N*j*14**(j-1)*(y-x),S)+F(N,S**j)
    return I(F(V,S**j)-er,F(V,S**j)+er)
# j=0 needs exact harmonic terms too. Use scaled floor with error <= N/S.
v[0]=sum((0 if n%23==0 else 1 if n%23 in eps else -1)*S//n for n in range(1,N+1))
w[0]=sum(S//n for n in range(1,N+1))
def partial(V,j):
    return approx(V,j) if j else I(F(V,S),F(V+N,S))
L=[];z=[I(1)]
for j in range(4):
    error=F(5*14**j,N)
    L.append((partial(v[j],j)+I(-error,error))*I(F(1,fac[j])))
    if j<3:
        # zeta Laurent via subtracting integral through N
        vals=[F((-r)**(j+1),(j+1)*S**(j+1)) for r in (x,y)]
        err=F(14**j,N)
        z.append((partial(w[j],j)+I(min(vals)-err,max(vals)+err))*I(F(1,fac[j])))
R,a,b,d=[sum((L[j]*z[k-j] for j in range(k+1)),I(0)) for k in range(4)]
K=I(-3)*d+I(3)*a*b*R.inv()-a*a*a*R.inv()*R.inv()
assert -F(32,100)<K.a and K.b<-F(26,100)
print(json.dumps(dict(N=N,log_scale=S,terms=steps,L=[i.bounds() for i in L],zeta=[i.bounds() for i in z],mass=[i.bounds() for i in (R,a,b,d)],kappa=K.bounds(),sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),indent=2))


