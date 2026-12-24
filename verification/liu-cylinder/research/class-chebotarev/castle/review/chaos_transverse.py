"""Reviewer check: on parameters where the slice orbit does NOT settle on a cycle, is the slice still
transversally attracting?  For each L on a grid and K random slice starts, iterate the complex map
(P,Q) -> (e^{LQ}, e^{-LP}); after a transient, average per half-step
   chi_par  = log|L| + Re z            (in-slice log-derivative)
   chi_perp = log|L| + Re z + log|sinc Im z|   (transverse, exact cocycle from omega_step)
and record whether the orbit is periodic (period <= 256), bounded, or escaped.
A bounded aperiodic orbit with chi_perp < 0 means 4D starts near it collapse onto the slice
without converging to a cycle: 'to_slice' in the scans is then NOT 'to an attractor'."""
import torch, json, sys, numpy as np
dev='cuda'; torch.manual_seed(5)
GW,GH,K=240,120,8; NT,NA=3000,4000
xs=torch.linspace(-3,3,GW,dtype=torch.float64,device=dev); ys=torch.linspace(3,0.0125,GH,dtype=torch.float64,device=dev)
L=(xs[None,:,None]+1j*ys[:,None,None]).expand(GH,GW,K).to(torch.complex128)
def rnd(): return (torch.rand(GH,GW,K,dtype=torch.float64,device=dev)*4-2)+1j*(torch.rand(GH,GW,K,dtype=torch.float64,device=dev)*4-2)
P,Q=rnd(),rnd()
def ex(z): return torch.exp(torch.complex(torch.clamp(z.real,max=600),z.imag))
def step(P,Q): return ex(L*Q), ex(-L*P)
for _ in range(NT): P,Q=step(P,Q)
P0,Q0=P.clone(),Q.clone(); per=torch.zeros(L.shape,dtype=torch.int32,device=dev)
cpar=torch.zeros(L.shape,dtype=torch.float64,device=dev); cperp=torch.zeros_like(cpar); fin=torch.ones(L.shape,dtype=torch.bool,device=dev)
logL=torch.log(L.abs())
for k in range(1,NA+1):
    for z in (L*Q,-L*P):
        y=z.imag; s=torch.where(y.abs()<1e-300,torch.ones_like(y),torch.sin(y)/y)
        cpar+=logL+z.real; cperp+=logL+z.real+torch.log(s.abs()+1e-300)
    P,Q=step(P,Q)
    fin&=torch.isfinite(P)&torch.isfinite(Q)&(P.abs()<1e100)&(Q.abs()<1e100)
    if k<=256:
        hit=(per==0)&((P-P0).abs()<1e-9*(1+P0.abs()))&((Q-Q0).abs()<1e-9*(1+Q0.abs())); per[hit]=k
cpar/=2*NA; cperp/=2*NA
periodic=fin&(per>0); aper=fin&(per==0)
a=aper.cpu().numpy(); cp=cpar.cpu().numpy(); cq=cperp.cpu().numpy()
res=dict(grid=[GW,GH],starts_per_L=K,window=[-3,3,0.0125,3],
  frac_periodic=float(periodic.float().mean()), frac_escaped=float((~fin).float().mean()),
  frac_bounded_aperiodic=float(aper.float().mean()),
  aperiodic_with_chi_par_pos=int((a&(cp>0.01)).sum()),
  aperiodic_with_chi_par_pos_and_chi_perp_neg=int((a&(cp>0.01)&(cq<-0.01)).sum()),
  aperiodic_total=int(a.sum()),
  median_gap_chi_par_minus_chi_perp_aperiodic=float(np.median((cp-cq)[a])) if a.sum() else None)
print(json.dumps(res,indent=1)); json.dump(res,open('chaos_transverse.json','w'),indent=1)
np.savez_compressed('chaos_transverse.npz',aper=a,cpar=cp,cperp=cq)
