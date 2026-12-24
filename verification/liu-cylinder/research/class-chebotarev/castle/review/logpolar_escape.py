"""Reviewer check: are the 'escaped' starts in offslice_scan / offslice_hard real escapes or float artefacts?
In the original scans an overflow in |Im| gives r = inf -> sin(inf) = NaN, and NaN is absorbing. But the
true orbit of an exp-map through a huge value usually comes BACK: if Re(cX) -> -inf then exp(cX) -> 0 and the
next step lands at exp(0) = 1, the slice singular value. Here each quaternion is stored as (log|X|, unit U),
so huge and tiny moduli are representable; a phase rho too large for float64 to resolve (rho > 1e15) is
replaced by a uniform random phase (the true orbit is unresolvable there anyway: this is a statistical
model of those excursions, not an exact orbit).  Same window, box and iteration count as offslice_hard R=2."""
import torch, json, math
dev='cuda'; torch.manual_seed(11)
GW,GH,K,R,NIT=320,160,12,2.0,4000
xs=torch.linspace(-3,3,GW,dtype=torch.float64,device=dev); ys=torch.linspace(3,0,GH,dtype=torch.float64,device=dev)
a=xs[None,:,None].expand(GH,GW,K).contiguous(); b=ys[:,None,None].expand(GH,GW,K).contiguous()
logc=0.5*torch.log(a*a+b*b+1e-300); ca=a/torch.exp(logc); cb=b/torch.exp(logc)
BIG=1e300
def rnd(): return (torch.rand(GH,GW,K,dtype=torch.float64,device=dev)*2-1)*R
def tolp(q):
    n=torch.sqrt(sum(x*x for x in q)); return torch.log(n), [x/n for x in q]
def lmulU(sa,sb,U):  # unit (sa + sb i) * U
    q0,q1,q2,q3=U; return [sa*q0-sb*q1, sa*q1+sb*q0, sa*q2-sb*q3, sa*q3+sb*q2]
def step_exp(l,U):   # exp of X = e^l U, result in log-polar
    m=torch.exp(torch.clamp(l,max=709.0)); huge=l>709
    re=torch.where(huge, torch.sign(U[0])*BIG, m*U[0])
    v=torch.sqrt(U[1]**2+U[2]**2+U[3]**2); rho=torch.where(huge, torch.full_like(m,1e30), m*v)
    rnd_phase=torch.rand_like(rho)*2*math.pi
    rho_eff=torch.where(rho>1e15, rnd_phase, rho)
    vs=torch.where(v>0,v,torch.ones_like(v))
    U0=torch.cos(rho_eff); s=torch.sin(rho_eff)
    U1=torch.where(v>0, s*U[1]/vs, torch.zeros_like(v)); U2=torch.where(v>0,s*U[2]/vs,torch.zeros_like(v)); U3=torch.where(v>0,s*U[3]/vs,torch.zeros_like(v))
    # when v==0 the result is real: sign from cos(0)=1 -> positive real
    U0=torch.where(v>0,U0,torch.ones_like(U0))
    return torch.clamp(re,-BIG,BIG), [U0,U1,U2,U3]
def F(lP,UP,lQ,UQ):
    lP2,UP2=step_exp(lQ+logc, lmulU(ca,cb,UQ))
    lQ2,UQ2=step_exp(lP+logc, lmulU(-ca,-cb,UP))
    return lP2,UP2,lQ2,UQ2
lP,UP=tolp([rnd() for _ in range(4)]); lQ,UQ=tolp([rnd() for _ in range(4)])
huge_late=torch.zeros(GH,GW,K,dtype=torch.bool,device=dev); excursions=torch.zeros(GH,GW,K,dtype=torch.int32,device=dev)
for n in range(1,NIT+1):
    lP,UP,lQ,UQ=F(lP,UP,lQ,UQ)
    big=(lP>230)|(lQ>230)   # |X| > 1e100 at this step
    excursions+=big.int()
    if n>NIT-200: huge_late|=big
perp=torch.sqrt(torch.exp(2*torch.clamp(lP,max=300))*(UP[2]**2+UP[3]**2)+torch.exp(2*torch.clamp(lQ,max=300))*(UQ[2]**2+UQ[3]**2))
nan=~torch.isfinite(lP)|~torch.isfinite(lQ)|~torch.isfinite(perp)
res=dict(window=[-3,3,0,3],grid=[GW,GH],starts_per_L=K,box=R,iterations=NIT,
  had_any_excursion_above_1e100=float((excursions>0).float().mean()),
  huge_in_last_200_steps=float(huge_late.float().mean()),
  nan=float(nan.float().mean()),
  to_slice_perp_lt_1e_12=float(((~nan)&(~huge_late)&(perp<1e-12)).float().mean()),
  off_slice_perp_gt_1e_6=float(((~nan)&(~huge_late)&(perp>1e-6)).float().mean()))
print(json.dumps(res,indent=1)); json.dump(res,open('logpolar_escape.json','w'),indent=1)
