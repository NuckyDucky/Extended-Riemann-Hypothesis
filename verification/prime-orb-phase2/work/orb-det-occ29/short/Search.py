"""Exact integer search over Flags.Room for the endpoint-duplicated family."""
import json
def ceil(a, d):
    return (a + d - 1) // d
def check(w):
    n = 2**w
    shape = [0,w,*range(w+1)]
    rows = []
    for i in range(w+1):  # all larger cuts give the same costs as i=w
        p = sum(4**(w-v) for v in shape if v>i)
        q = sum(4**v for v in shape if v<=i)
        for m in range(1,n+1):
            L,R = (p+1)*m, q+p*m*(m+1)+m*m
            if L >= n or R >= 2*n*m:
                continue
            b = ceil(2*L,n-L)
            h = ceil((b+5)*R,2*n*m-R)  # monotone in b
            rows.append((b+h+2,i,b,h,m,p,q,(b+2)*L,b*n,(h+b+5)*R,2*h*n*m))
    optimum = min(rows)
    for C,i,b,h,m,p,q,l,u,r,s in rows:
        assert l<=u and r<=s
        for B in range(1,optimum[0]-3):
            H=optimum[0]-3-B
            assert (B+2)*(p*m+m)>B*n or (H+B+5)*(q+p*m*(m+1)+m*m)>2*H*n*m
    return dict(w=w, count=len(rows), columns="C i b h m p q lhs1 rhs1 lhs2 rhs2", best=optimum, rows=sorted(rows))
print(json.dumps([check(w) for w in (5,6,7)],indent=2))
