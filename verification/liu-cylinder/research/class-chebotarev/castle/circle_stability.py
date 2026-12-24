"""Stability of Nick's off-plane fixed circle (DottieCircle.fixed):
L = i*level(r), r in (pi/4, pi/2), P = level^{-1}(a + a i + b j + c k), Q = level^{-1}(a - a i + c j - b k),
a = rise(r) = r cot r, b^2 + c^2 = r^2 - a^2.  Full 8x8 Jacobian of F(P,Q) = (exp(LQ), exp(-LP)) by autograd."""
import torch, math, json
torch.set_default_dtype(torch.float64)
def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return torch.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
def qexp(q):
    r=torch.linalg.norm(q[1:]); return torch.exp(q[0])*torch.cat([torch.cos(r)[None], torch.sin(r)/r*q[1:]])
def F(z,L):
    P,Q=z[:4],z[4:]; return torch.cat([qexp(qmul(L,Q)), qexp(qmul(-L,P))])
rows=[]
d=0.7390851332151607; ystar=math.exp(-math.sin(d))
for r in [0.79,0.8,0.8075,0.82,0.9,1.0,1.1,1.2,1.3,1.4,1.5,1.55]:
    a=r/math.tan(r); y=r/math.sin(r)*math.exp(-a); R=math.sqrt(r*r-a*a)
    b,c=R*math.cos(0.3),R*math.sin(0.3)
    z=torch.tensor([a,a,b,c,a,-a,c,-b])/y; L=torch.tensor([0,y,0,0.])
    res=(F(z,L)-z).abs().max().item()
    J=torch.autograd.functional.jacobian(lambda v:F(v,L),z)
    ev=torch.linalg.eigvals(J); mods=sorted(ev.abs().tolist(),reverse=True)
    # planar fixed point at the same L for comparison (symmetric P = conj Q branch through the fold family)
    rows.append(dict(r=r,y=round(y,6),residual=res,eig_moduli=[round(m,6) for m in mods]))
    print("r=%.4f  y=level=%.6f  |F(z)-z|=%.1e  |eig|=%s"%(r,y,res,' '.join('%.4f'%m for m in mods)))
print("fold y* =",ystar)
json.dump(rows,open('circle_stability.json','w'),indent=1)
