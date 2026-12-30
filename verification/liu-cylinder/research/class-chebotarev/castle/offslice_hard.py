"""Harder off-slice search. Wider L window, larger perpendicular starts, long runs, and
three outcomes tracked over time: escape, collapse to the slice, persistent off-slice.
Also compares each collapsed orbit's final cycle with the orbit of its slice shadow
(same start with the perpendicular part rotated into the i-axis: X -> x0 + i*|Im X|)."""
import torch, numpy as np, json, sys, time
dev='cuda'; torch.manual_seed(11)
GW,GH,K=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); R=float(sys.argv[4])
x0,x1,y0,y1=-3.0,3.0,0.0,3.0
xs=torch.linspace(x0,x1,GW,dtype=torch.float64,device=dev); ys=torch.linspace(y1,y0,GH,dtype=torch.float64,device=dev)
a=xs[None,:,None].expand(GH,GW,K).contiguous(); b=ys[:,None,None].expand(GH,GW,K).contiguous()
def rnd(): return (torch.rand(GH,GW,K,dtype=torch.float64,device=dev)*2-1)*R
def lmul(a,b,q):
    q0,q1,q2,q3=q; return [a*q0-b*q1, a*q1+b*q0, a*q2-b*q3, a*q3+b*q2]
def qexp(q):
    q0,q1,q2,q3=q; r=torch.sqrt(q1*q1+q2*q2+q3*q3)
    rs=torch.where(r<1e-300,torch.ones_like(r),r)
    sc=torch.where(r<1e-300,torch.ones_like(r),torch.sin(r)/rs)
    e=torch.exp(torch.clamp(q0,max=700)); return [e*torch.cos(r),e*sc*q1,e*sc*q2,e*sc*q3]
def F(P,Q): return qexp(lmul(a,b,Q)), qexp(lmul(-a,-b,P))
P=[rnd() for _ in range(4)]; Q=[rnd() for _ in range(4)]
def shadow(X): return [X[0], torch.sqrt(X[1]**2+X[2]**2+X[3]**2), torch.zeros_like(X[0]), torch.zeros_like(X[0])]
Ps,Qs=shadow(P),shadow(Q)
t=time.time(); log=[]
maxperp_late=torch.zeros(GH,GW,K,dtype=torch.float64,device=dev)
NIT=int(sys.argv[5])
for n in range(1,NIT+1):
    P,Q=F(P,Q); Ps,Qs=F(Ps,Qs)
    if n in (10,100,1000,NIT//2,NIT):
        perp=torch.sqrt(P[2]**2+P[3]**2+Q[2]**2+Q[3]**2); big=torch.stack(P+Q,-1).abs().max(-1).values
        bad=~torch.isfinite(big)|(big>1e100)
        log.append(dict(step=n, escaped=float(bad.float().mean()),
            perp_lt_1e_12=float(((~bad)&(perp<1e-12)).float().mean()),
            perp_gt_1e_6=float(((~bad)&(perp>1e-6)).float().mean())))
    if n>NIT-300:
        perp=torch.sqrt(P[2]**2+P[3]**2+Q[2]**2+Q[3]**2)
        maxperp_late=torch.maximum(maxperp_late,torch.nan_to_num(perp,nan=0.0))
big=torch.stack(P+Q,-1).abs().max(-1).values; bad=~torch.isfinite(big)|(big>1e100)
bigs=torch.stack(Ps+Qs,-1).abs().max(-1).values; bads=~torch.isfinite(bigs)|(bigs>1e100)
# same final slice state as the shadow orbit? compare (p0, |Im p|, q0, |Im q|) up to the U(1) and the conjugation symmetry
def inv(P,Q): return torch.stack([P[0],torch.sqrt(P[1]**2+P[2]**2+P[3]**2),Q[0],torch.sqrt(Q[1]**2+Q[2]**2+Q[3]**2)],-1)
# cycles: compare the sets visited over a window, via the min distance from the shadow's final state to the 4D orbit's next 256 states
I_s=inv(Ps,Qs); mind=torch.full((GH,GW,K),float('inf'),dtype=torch.float64,device=dev)
P2,Q2=P,Q
for k in range(256):
    P2,Q2=F(P2,Q2); mind=torch.minimum(mind,torch.nan_to_num((inv(P2,Q2)-I_s).abs().max(-1).values,nan=float('inf')))
ok=(~bad)&(~bads)
same=ok&(mind<1e-7)
res=dict(window=[x0,x1,y0,y1],grid=[GW,GH],starts_per_L=K,start_box=R,iterations=NIT,timeline=log,
  persistent_off_slice_late=int(((~bad)&(maxperp_late>1e-6)).sum()),
  escaped_4d=float(bad.float().mean()), escaped_shadow=float(bads.float().mean()),
  escape_mismatch=float((bad!=bads).float().mean()),
  bounded_both=int(ok.sum()), same_attractor_as_shadow=float(same.sum()/max(1,ok.sum())),
  seconds=round(time.time()-t,1))
print(json.dumps(res,indent=1)); json.dump(res,open(f'offslice_hard_R{R}.json','w'),indent=1)
