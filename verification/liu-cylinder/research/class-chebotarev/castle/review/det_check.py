"""Reviewer check: Jacobian determinant of quaternion exp, and instability of every off-slice
(relative) periodic orbit of G = F^2 restricted to P:  G(P) = exp(L exp(-L P)),  L = a + b i.
Claim tested:  det D exp(Y) = e^{4 Re Y} sinc^2 |Im Y|,  and for an off-slice relative cycle
|det D(return)| = prod_k sinc(rho_k)^{-2} > 1 (rho_k = |Im(c_k X_k)| over the 2n half-steps)."""
import torch, math, json
torch.set_default_dtype(torch.float64); torch.manual_seed(3)
def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return torch.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
def qexp(q):
    r=torch.linalg.norm(q[1:]); return torch.exp(q[0])*torch.cat([torch.cos(r)[None], torch.sin(r)/r*q[1:]])
sinc=lambda r: math.sin(r)/r
# (a) determinant of D exp
worst=0
for _ in range(2000):
    Y=torch.randn(4)*2
    J=torch.autograd.functional.jacobian(qexp,Y)
    pred=math.exp(4*Y[0].item())*sinc(torch.linalg.norm(Y[1:]).item())**2
    worst=max(worst,abs(torch.det(J).item()-pred)/max(1e-300,abs(pred)))
print("(a) max rel err det D exp vs e^{4Re} sinc^2|Im| over 2000 random Y: %.2e"%worst)
# (b) relative periodic orbits in the U(1) quotient (x0, x1, s)
def Ehat(c,X):
    cr,ci=c; x0,x1,s=X
    u=cr*x0-ci*x1; v=ci*x0+cr*x1; t=math.hypot(cr,ci)*s
    rho=torch.sqrt(v*v+t*t); sc=torch.sin(rho)/rho
    return torch.stack([torch.exp(u)*torch.cos(rho), torch.exp(u)*sc*v, torch.exp(u)*torch.abs(sc)*t])
def Ghat(L,X): return Ehat(L,Ehat((-L[0],-L[1]),X))
def Gn(L,X,n):
    for _ in range(n): X=Ghat(L,X)
    return X
def G4(L,P):
    Lq=torch.tensor([L[0],L[1],0.,0.]); return qexp(qmul(Lq,qexp(qmul(-Lq,P))))
found=[]
for trial in range(6000):
    L=(float(torch.empty(1).uniform_(-2.5,2.5)), float(torch.empty(1).uniform_(0.05,2.5)))
    n=int(torch.randint(1,4,(1,)))
    X=torch.cat([torch.randn(2)*1.5, torch.rand(1)*2+0.05])
    ok=False
    for it in range(60):
        try:
            Fv=Gn(L,X,n)-X
            if not torch.isfinite(Fv).all(): break
            if Fv.abs().max()<1e-12: ok=True; break
            J=torch.autograd.functional.jacobian(lambda v:Gn(L,v,n)-v,X)
            X=X-torch.linalg.solve(J,Fv)
        except Exception: break
    if not ok or X[2]<1e-6 or X.abs().max()>50: continue
    # lift to 4D and compute the return map
    P=torch.tensor([X[0],X[1],X[2],0.])
    Pn=P.clone(); rhos=[]; Lq=torch.tensor([L[0],L[1],0.,0.])
    for _ in range(n):
        for c in (-Lq,Lq):
            Y=qmul(c,Pn); rhos.append(torch.linalg.norm(Y[1:]).item()); Pn=qexp(Y)
    phi=math.atan2(Pn[3].item(),Pn[2].item())   # rotation of omega
    J=torch.autograd.functional.jacobian(lambda v:(lambda w:w)( (lambda z: z)( (lambda q: q)(v) ) ),P)
    def Gnn(v):
        for _ in range(n): v=G4(L,v)
        return v
    J=torch.autograd.functional.jacobian(Gnn,P)
    # undo the rotation about i by -phi on (j,k)
    Rm=torch.eye(4); cph,sph=math.cos(-phi),math.sin(-phi); Rm[2,2]=cph;Rm[2,3]=-sph;Rm[3,2]=sph;Rm[3,3]=cph
    M=Rm@J; ev=torch.linalg.eigvals(M).abs().sort(descending=True).values.tolist()
    det=abs(torch.det(M).item()); pred=1.0
    for r in rhos: pred/=sinc(r)**2
    found.append(dict(L=L,n=n,X=[round(v,6) for v in X.tolist()],det=det,pred=pred,eig=[round(e,5) for e in ev]))
print("(b) off-slice relative cycles found:",len(found))
if found:
    print("    max rel err |det| vs prod sinc^-2: %.2e"%max(abs(f['det']-f['pred'])/f['pred'] for f in found))
    print("    min |det| = %.4f ; min over cycles of max|eig| = %.4f ; any attracting (max|eig|<1)? %s"%(
        min(f['det'] for f in found), min(f['eig'][0] for f in found), any(f['eig'][0]<1 for f in found)))
    print("    number with an eigenvalue of modulus 1 (the U(1) direction):",sum(any(abs(e-1)<1e-6 for e in f['eig']) for f in found))
    for f in found[:6]: print("   ",f)
json.dump(dict(det_exp_max_rel_err=worst,cycles=found),open('det_check.json','w'),indent=1)
