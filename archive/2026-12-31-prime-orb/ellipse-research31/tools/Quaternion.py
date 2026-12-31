"""Independent direct divisor and form enumeration, using formal prime-log coordinates."""
from math import isqrt, comb, prod
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json
N=9000
Z=(0,2,23,37)
forms=[[0]*(N+1) for _ in range(2)]
R=2*isqrt(N)+2
for a in range(-R,R+1):
    for b in range(-R,R+1):
        for arr,n in zip(forms,(a*a+a*b+6*b*b,2*a*a+a*b+3*b*b)):
            if 0<n<=N: arr[n]+=1
A,B=forms
rows=[[0]+[(A[n]+c*B[n])//2 for n in range(1,N+1)] for c in (2,-1)]
assert all(v%2==0 for row in forms for v in row)
div=[[] for _ in range(N+1)]
fac=[{} for _ in range(N+1)]
for d in range(1,N+1):
    prime=d>1 and not fac[d]
    for n in range(d,N+1,d):
        div[n].append(d)
        if prime:
            i=n;e=0
            while i%d==0:i//=d;e+=1
            fac[n][d]=e
inv=[]
for row in rows:
    u=[0]*(N+1)
    for n in range(1,N+1):
        u[n]=int(n==1)-sum(u[d]*row[n//d] for d in div[n][:-1])
    inv.append(u)
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def hor(row,n,p,m):
    # Lambda(p^m) divided by log p via original coefficients
    return sum(inv[row][p**i]*rows[row][p**(m-i)]*(m-i) for i in range(m+1))
def verify_log(m,s,t,d):
    assert m>=0 and abs(s)*2**(t+d)<=m
    u=(-2)**t*s
    assert -m<=2*u<=2*m
    assert (m-u)%3==0 and (m+2*u)%3==0
counts=Counter()
samples={}
for z in Z:
    cnt=[sum(p>z and e==1 for p,e in f.items()) for f in fac]
    for n in range(1,N+1):
        f=fac[n];r=len(f)
        turns=[p for p in f if rows[1][p]==-1 and p>z]
        t=len(turns);d=sum(f[p]>1 for p in turns)
        defects=sum(f[p]%3==0 for p in turns)
        good=all(p>z and rows[0][p] for p in f)
        pol=[{p:[0,0] for p in f} for k in range(r+1)]
        plain=[[0,0] for k in range(r+1)]
        for h in div[n]:
            k=cnt[h]
            for j in range(2):
                val=(-1)**k*inv[j][h]*rows[j][n//h]
                plain[k][j]+=val
                for p,e in fac[n//h].items():pol[k][p][j]+=val*e
        for k in range(r+1):
            verify_log(*plain[k],t,d)
            counts["layer_plain"]+=1
            for p in f:
                verify_log(*pol[k][p],t,d)
                counts["layer_log_coordinates"]+=1
        if r and all(p>z for p in f):
            for p,e in f.items():
                for j,row in enumerate(rows):
                    rv=prod(row[q]*row[q**(ee-1)] for q,ee in f.items() if q!=p)
                    b=0 if r<2 else 2**(r-1)-2
                    actual=2*sum(pol[k][p][j] for k in range(2,r+1,2))
                    err=actual-b*e*rv*row[p]*row[p**(e-1)]
                    assert abs(err)<=((4*e*e*2**(r-1)*abs(rv)) if e>=2 else 0)
                    counts["rough_block_error"]+=1
        if not good or r==0:continue
        Rloc={p:[row[p]*row[p**(e-1)] for row in rows] for p,e in f.items()}
        rv=[prod(Rloc[p][j] for p in f) for j in range(2)]
        w={p:[hor(j,n,p,e)*prod(Rloc[q][j] for q in f if q!=p) for j in range(2)] for p,e in f.items()}
        for k in range(r+1):
            assert plain[k]==[comb(r,k)*a for a in rv]
            for p,e in f.items():
                assert pol[k][p]==[comb(r,k)*(e-1)*rv[j]+comb(r-1,k)*w[p][j] for j in range(2)]
        # Integral polynomial identity for each unordered pair of formal log variables
        for k in range(r+1):
            for l in range(k+1,r+1):
                nonzero=False
                for p in f:
                    for q in f:
                        if q<p:continue
                        pair=[(p,q)] if p==q else [(p,q),(q,p)]
                        left=sum(det(pol[k][a],pol[l][b]) for a,b in pair)
                        right=sum((f[a]-1)*det(rv,w[b]) for a,b in pair)
                        assert left*r==comb(r,k)*comb(r,l)*(k-l)*right
                        nonzero|=bool(left)
                assert nonzero==(d>0 and defects<=1)
                # Same signs of all nonzero signed log coordinates, sharp exchange bound.
                entries=[v[1] for h in (k,l) for v in pol[h].values()]
                assert min(entries)>=0 or max(entries)<=0
                if d>0:
                    for h in (k,l):
                        assert all(4*abs(v[1])<=v[0] for v in pol[h].values())
                counts["layer_pairs"]+=1
                counts["nonzero_pairs"]+=int(nonzero)
        if z==0 and n in (6,12,24,48,216,72,108,708):
            samples[n]=dict(factors=f,R=rv,W=w,det_coeff={p:det(rv,w[p]) for p in f},turns=t,repeats=d,defects=defects)
# Local C3 deconvolution incl. e=4 endpoint over nonnegative mixtures.
for e in range(1,121):
    for a in range(1,21):
        for b in range(a+1):
            u=(0,1,-1)[e%3]
            lam=2 if e%3==0 else -1
            m=2*a*(e-1)*e+2*b
            s=-a*(e-1)*u+b*lam
            verify_log(m,s,1,int(e>1))
            assert ((m+8*s>=0 and m-4*s>=0) == ((e!=4 or b==0) and (e!=1 or b==0)))
            counts["turn_local"]+=1
result={"N":N,"z":Z,"counts":counts,"samples":samples,"sha256":sha256(Path(__file__).read_bytes()).hexdigest()}
Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n")
print(counts)

