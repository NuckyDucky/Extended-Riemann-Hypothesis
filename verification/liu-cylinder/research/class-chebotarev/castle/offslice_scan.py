"""Off-slice dynamics of F_L(P,Q) = (exp(LQ), exp(-LP)) over the quaternions, L = a + b i.
Symmetry: rotations about the i-axis (conjugation by e^{i phi/2}) commute with F_L, so off-slice
attractors come as circles.  We work in U(1)-invariant coordinates:
  P = p0 + p1 i + omega_P j,  Q = q0 + q1 i + omega_Q j   (omega complex in C_i)
  rotation about i multiplies omega_P, omega_Q by the same e^{i phi}.
Invariants: p0,p1,q0,q1,|omega_P|,|omega_Q|, and omega_Q * conj(omega_P).
"""
import torch, math, numpy as np, json, sys, time
dev='cuda'; torch.manual_seed(7)
GW,GH,K=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
x0,x1,y0,y1=-1.25,1.25,0.0,1.4
NIT,PMAX=6000,256
xs=torch.linspace(x0,x1,GW,dtype=torch.float64,device=dev); ys=torch.linspace(y1,y0,GH,dtype=torch.float64,device=dev)
a=xs[None,:,None].expand(GH,GW,K).contiguous(); b=ys[:,None,None].expand(GH,GW,K).contiguous()
def rnd(): return (torch.rand(GH,GW,K,dtype=torch.float64,device=dev)*4-2)
P=[rnd() for _ in range(4)]; Q=[rnd() for _ in range(4)]
def lmul(a,b,q):  # (a + b i) * q
    q0,q1,q2,q3=q
    return [a*q0-b*q1, a*q1+b*q0, a*q2-b*q3, a*q3+b*q2]
def qexp(q):
    q0,q1,q2,q3=q
    r=torch.sqrt(q1*q1+q2*q2+q3*q3)
    sc=torch.where(r<1e-300, torch.ones_like(r), torch.sin(r)/torch.where(r<1e-300,torch.ones_like(r),r))
    e=torch.exp(torch.clamp(q0,max=700))
    return [e*torch.cos(r), e*sc*q1, e*sc*q2, e*sc*q3]
def F(P,Q):
    return qexp(lmul(a,b,Q)), qexp(lmul(-a,-b,P))
def inv(P,Q):
    wP=torch.complex(P[2],P[3]); wQ=torch.complex(Q[2],Q[3])
    c=wQ*wP.conj()
    return torch.stack([P[0],P[1],Q[0],Q[1],wP.abs(),wQ.abs(),c.real,c.imag],-1)
t=time.time()
for _ in range(NIT): P,Q=F(P,Q)
bad=~torch.isfinite(torch.stack(P+Q,-1)).all(-1) | (torch.stack(P+Q,-1).abs().max(-1).values>1e100)
perp=torch.sqrt(P[2]**2+P[3]**2+Q[2]**2+Q[3]**2)
I0=inv(P,Q); wP0=torch.complex(P[2],P[3])
period=torch.zeros(GH,GW,K,dtype=torch.int32,device=dev); drift=torch.zeros(GH,GW,K,dtype=torch.float64,device=dev)
P1,Q1=P,Q
for k in range(1,PMAX+1):
    P1,Q1=F(P1,Q1)
    I=inv(P1,Q1)
    hit=(period==0)&((I-I0).abs().max(-1).values<1e-9*(1+I0.abs().max(-1).values))
    period[hit]=k
    wP=torch.complex(P1[2],P1[3])
    ang=torch.angle(wP*wP0.conj())
    drift=torch.where(hit,ang,drift)
torch.cuda.synchronize()
offs=(~bad)&(perp>1e-6)
slice_=(~bad)&(perp<=1e-10)
res=dict(grid=[GW,GH],starts_per_L=K,iterations=NIT,
  escaped=float(bad.float().mean()), to_slice=float(slice_.float().mean()),
  off_slice=float(offs.float().mean()), intermediate=float(((~bad)&(perp>1e-10)&(perp<=1e-6)).float().mean()),
  off_slice_resolved=int((offs&(period>0)).sum()), off_slice_unresolved=int((offs&(period==0)).sum()),
  seconds=round(time.time()-t,1))
print(json.dumps(res,indent=1))
np.savez_compressed('offslice_scan.npz',perp=perp.cpu().numpy(),period=period.cpu().numpy(),drift=drift.cpu().numpy(),
  bad=bad.cpu().numpy(),inv=I0.cpu().numpy(),extent=[x0,x1,y0,y1])
json.dump(res,open('offslice_scan.json','w'),indent=1)
