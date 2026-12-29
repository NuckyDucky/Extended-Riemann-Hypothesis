from collections import defaultdict
from fractions import Fraction as F
def verify(w):
    W=w-4
    assert W>=8
    levels=set(range(W,-1,-4))
    charges=sorted(levels|{-l for l in levels})
    z=[-w]+[(-W+1 if l==-W else W-1 if k==W else (l+k)//2) for l,k in zip(charges,charges[1:])]+[w]
    costs={l:2+2**(hi-l)+2**(l-lo) for l,lo,hi in zip(charges,z,z[1:])}
    for l in charges:
        assert costs[l] <= (20 if abs(l)==W else 14 if abs(l)==W-4 or W%4==3 and abs(l)==3 else 10)
    bins=defaultdict(list)
    for l in charges:
        for k in charges:
            L=max(abs(l),abs(k)); b=min(abs(l),abs(k)); u=abs(l-k)//2; v=abs(l+k)//2
            assert u+v==L and (w-L)%2==0
            j=u+(w-L)//2
            assert abs(2*j-w)==b
            t=1 if L==W else 3
            bins[j,t].append((u,v,costs[l]*costs[k]))
    total=F(0)
    assert 2*len({j for j,t in bins})==w-(2,1,2,3)[w%4]
    for (j,t),g in bins.items():
        assert t*sum(1<<u for u,v,c in g)<=1<<j
        assert t*sum(1<<v for u,v,c in g)<=1<<(w-j)
        total+=2+F(max(c for u,v,c in g)-2,t)
    assert total<=124*w+(254,280,254,328)[w%4]
    return total
for w in range(12,257):
    x=verify(w)
    if w<=20 or w>=250: print(w,str(x),str(x/w),str(x-124*w))
print("Charge costs, two-dimensional load and summed bound passed for 12 through 256.")
