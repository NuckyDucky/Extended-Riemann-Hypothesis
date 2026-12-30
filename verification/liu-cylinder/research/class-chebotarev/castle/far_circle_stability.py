"""Stability of the far off-plane fixed circles of HigherCircles.far_circle at the fold height y*:
solve level(r) = r/sin r * exp(-r cot r) = y on branches r in (2 pi n, 2 pi n + pi), then the 8x8 Jacobian."""
import torch, math, mpmath as mp, json
torch.set_default_dtype(torch.float64)
exec(open('circle_stability.py').read().split('rows=[]')[0])
d=0.7390851332151607; y=math.exp(-math.sin(d))
lev=lambda r: r/mp.sin(r)*mp.e**(-r*mp.cot(r))
rows=[]
for n in range(0,4):
    lo,hi=2*math.pi*n+(0.80 if n==0 else 1e-3), 2*math.pi*n+math.pi-1e-3
    # scan for roots of level(r)=y on the branch where r^2 > rise^2
    grid=[lo+(hi-lo)*k/4000 for k in range(4001)]
    vals=[float(lev(r))-y for r in grid]
    for k in range(4000):
        if vals[k]*vals[k+1]<0:
            r=float(mp.findroot(lambda t: lev(t)-y, (grid[k]+grid[k+1])/2))
            a=r/math.tan(r)
            if r*r-a*a<=0: continue
            R=math.sqrt(r*r-a*a); b,c=R*math.cos(0.3),R*math.sin(0.3)
            z=torch.tensor([a,a,b,c,a,-a,c,-b])/y; L=torch.tensor([0,y,0,0.])
            res=(F(z,L)-z).abs().max().item()
            J=torch.autograd.functional.jacobian(lambda v:F(v,L),z)
            mods=sorted(torch.linalg.eigvals(J).abs().tolist(),reverse=True)
            rows.append(dict(branch=n,r=r,residual=res,eig_moduli=mods))
            print("branch %d r=%.6f residual=%.1e |eig|=%s"%(n,r,res,' '.join('%.4g'%m for m in mods)))
json.dump(rows,open('far_circle_stability.json','w'),indent=1)
