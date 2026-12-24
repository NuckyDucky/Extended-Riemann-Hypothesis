"""Is the four-cycle rank of X_w = [x1=x3][x2=x4] smaller over R than over F2?
Least squares over real tables with many restarts (GPU).  Term (u,v): sum_{i<2^u,j<2^u,a<2^v,b<2^v}
t1(x1,i,b)t2(x2,i,a)t3(x3,j,a)t4(x4,j,b) = Tr(M1(x1)^T M2(x2) M3(x3)^T M4(x4))."""
import torch, itertools, json, sys
torch.set_default_dtype(torch.float64); dev='cuda'
def X(n):
    e=torch.eye(n,device=dev); return torch.einsum('ac,bd->abcd',e,e)
def fit(n,types,restarts=64,steps=4000,seed=0):
    torch.manual_seed(seed)
    params=[]
    for (u,v) in types:
        p,q=2**u,2**v
        params.append([torch.randn(restarts,n,p,q,device=dev,requires_grad=True) for _ in range(4)])
    opt=torch.optim.Adam([t for P in params for t in P],lr=0.03)
    target=X(n)
    for s in range(steps):
        opt.zero_grad()
        T=0
        for (M1,M2,M3,M4) in params:
            T=T+torch.einsum('rwib,rxia,ryja,rzjb->rwxyz',M1,M2,M3,M4)
        loss=((T-target)**2).sum(dim=(1,2,3,4))
        loss.sum().backward(); opt.step()
    return loss.min().item()
res={}
for w,types in [(1,[(1,0),(0,1)]),(1,[(1,0)]),(1,[(0,1)]),
                (2,[(2,0),(0,2)]),(2,[(2,0),(0,2),(1,1)]),(2,[(1,1),(1,1)]),(2,[(2,0),(0,2),(2,0)]),
                (2,[(2,0),(1,1),(1,1),(0,2)])]:
    m=fit(2**w,types); res[f"w={w} {types}"]=m; print(f"w={w} types={types}  min residual over 64 restarts = {m:.3e}",flush=True)
json.dump(res,open('crossing_real_rank.json','w'),indent=1)
