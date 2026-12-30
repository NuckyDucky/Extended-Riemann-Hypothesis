"""GPU map of the quaternion ('castle') labels over the Dottie spire parameter plane.
For each L: iterate F_L from (1,1) in the slice C_i (valid: the slice is invariant), detect the
paired period p <= PMAX, then along one period accumulate
  in-slice log|multiplier|     = sum log|L e^{z}|
  transverse log|multiplier|   = sum log|L s(z)|,  s(z)=e^{Re z} sin(Im z)/Im z
  N_neg = #{steps with s(z) < 0}   -> transverse sign label eps = (-1)^N_neg
z runs over both half-steps (LQ and -LP)."""
import torch, math, numpy as np, json, sys, time
dev='cuda'
W,H=int(sys.argv[1]) if len(sys.argv)>1 else 1200, int(sys.argv[2]) if len(sys.argv)>2 else 800
x0,x1,y0,y1=-1.25,1.25,0.0,1.4
NIT,PMAX,TOL=8000,256,1e-10
xs=torch.linspace(x0,x1,W,dtype=torch.float64,device=dev); ys=torch.linspace(y1,y0,H,dtype=torch.float64,device=dev)
L=(xs[None,:]+1j*ys[:,None]).to(torch.complex128)
P=torch.ones_like(L); Q=torch.ones_like(L)
def step(P,Q):
    a=torch.clamp((L*Q).real,max=600); b=(L*Q).imag
    c=torch.clamp((-L*P).real,max=600); d=(-L*P).imag
    return torch.exp(a+1j*b), torch.exp(c+1j*d)
t=time.time()
for _ in range(NIT): P,Q=step(P,Q)
P0,Q0=P.clone(),Q.clone()
period=torch.zeros(L.shape,dtype=torch.int32,device=dev)
for k in range(1,PMAX+1):
    P,Q=step(P,Q)
    hit=(period==0)&((P-P0).abs()<TOL*(1+P0.abs()))&((Q-Q0).abs()<TOL*(1+Q0.abs()))
    period[hit]=k
# accumulate along one period from (P0,Q0)
P,Q=P0.clone(),Q0.clone()
lpar=torch.zeros(L.shape,dtype=torch.float64,device=dev); lperp=torch.zeros_like(lpar)
nneg=torch.zeros(L.shape,dtype=torch.int32,device=dev)
logL=torch.log(L.abs())
for k in range(1,PMAX+1):
    act=(period>=k)
    for z in (L*Q,-L*P):
        im=z.imag; re=z.real
        sinc=torch.where(im.abs()<1e-300, torch.ones_like(im), torch.sin(im)/im)
        lpar+=torch.where(act, logL+re, 0.0)
        lperp+=torch.where(act, logL+re+torch.log(sinc.abs()+1e-300), 0.0)
        nneg+=(act&(sinc<0)).int()
    P,Q=step(P,Q)
torch.cuda.synchronize()
per=period.cpu().numpy(); lp=lpar.cpu().numpy(); lq=lperp.cpu().numpy(); nn=nneg.cpu().numpy()
np.savez_compressed('castle_map.npz',period=per,lpar=lp,lperp=lq,nneg=nn,extent=[x0,x1,y0,y1])
ok=per>0
viol=(lq[ok]>lp[ok]+1e-9).sum()
stats=dict(grid=[W,H],extent=[x0,x1,y0,y1],iterations=NIT,max_period=PMAX,tol=TOL,
  resolved=int(ok.sum()),unresolved=int((~ok).sum()),
  violations_perp_gt_par=int(viol),
  frac_eps_minus=float(((nn%2==1)&ok).sum()/ok.sum()),
  periods_with_eps_minus=sorted(set(int(v) for v in np.unique(per[ok&(nn%2==1)])))[:40],
  attracting_in_slice=int((ok&(lp<0)).sum()),
  attracting_perp=int((ok&(lq<0)).sum()),
  seconds=round(time.time()-t,1), device=torch.cuda.get_device_name(0))
json.dump(stats,open('castle_map.json','w'),indent=1); print(json.dumps(stats,indent=1))
