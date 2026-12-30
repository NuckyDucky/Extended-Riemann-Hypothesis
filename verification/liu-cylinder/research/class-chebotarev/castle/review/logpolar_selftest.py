"""Self-test: log-polar step agrees with direct quaternion iteration while values stay moderate."""
import torch, math, importlib.util, sys
torch.set_default_dtype(torch.float64); torch.manual_seed(0)
def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return [a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0]
def qexp(q):
    r=torch.sqrt(q[1]**2+q[2]**2+q[3]**2); e=torch.exp(q[0]); s=torch.sin(r)/r
    return [e*torch.cos(r), e*s*q[1], e*s*q[2], e*s*q[3]]
N=4000; a=torch.rand(N)*2-1; b=torch.rand(N)*1.2
logc=0.5*torch.log(a*a+b*b); ca=a/torch.exp(logc); cb=b/torch.exp(logc)
def lmulU(sa,sb,U):
    q0,q1,q2,q3=U; return [sa*q0-sb*q1, sa*q1+sb*q0, sa*q2-sb*q3, sa*q3+sb*q2]
def step_exp(l,U):
    m=torch.exp(l); v=torch.sqrt(U[1]**2+U[2]**2+U[3]**2); rho=m*v
    return m*U[0], [torch.cos(rho), torch.sin(rho)*U[1]/v, torch.sin(rho)*U[2]/v, torch.sin(rho)*U[3]/v]
P=[torch.rand(N)*2-1 for _ in range(4)]; Q=[torch.rand(N)*2-1 for _ in range(4)]
nP=torch.sqrt(sum(x*x for x in P)); nQ=torch.sqrt(sum(x*x for x in Q))
lP,UP=torch.log(nP),[x/nP for x in P]; lQ,UQ=torch.log(nQ),[x/nQ for x in Q]
Lq=[a,b,torch.zeros(N),torch.zeros(N)]; mLq=[-a,-b,torch.zeros(N),torch.zeros(N)]
err=torch.zeros(N); alive=torch.ones(N,dtype=torch.bool)
for n in range(12):
    P,Q=qexp(qmul(Lq,Q)), qexp(qmul(mLq,P))
    lP2,UP2=step_exp(lQ+logc,lmulU(ca,cb,UQ)); lQ2,UQ2=step_exp(lP+logc,lmulU(-ca,-cb,UP)); lP,UP,lQ,UQ=lP2,UP2,lQ2,UQ2
    for X,l,U in ((P,lP,UP),(Q,lQ,UQ)):
        alive&=torch.isfinite(l)&(l.abs()<30)
        for k in range(4): err=torch.where(alive,torch.maximum(err,(X[k]-torch.exp(l)*U[k]).abs()/(1+torch.exp(l))),err)
print("orbits kept moderate for 12 steps:",int(alive.sum()),"of",N,"  max rel err: %.2e"%err[alive].max().item())
