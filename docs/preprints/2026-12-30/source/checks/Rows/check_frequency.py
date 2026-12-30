"""Reproduce exact interval and threshold checks on the split-prime cubic.
Python 3.10+ and PowerShell 7, no web access or other packages.
"""
from array import array
from bisect import bisect_right
from functools import cache
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
import check_fourth_gaps as g
from check_fourth_gaps import Box, SCALE, ZERO, ceildiv, end, fit, log_int, log_small, loss, require, row, same

LAST = 100
CAP = 16*end(LAST)**3//15
DIGEST = "c4580ff63f1379f43b3ff30e82501fd5e51442bc1e69acbb673604aa9279280a"


def prime_list():
    data = subprocess.check_output(["pwsh", "-NoProfile", "-NonInteractive",
                                    "-File", str(HERE/"SplitPrimes.ps1"), str(CAP)])
    require(sha256(data).hexdigest() == DIGEST, "Prime list changed")
    ps = array("I")
    require(ps.itemsize == 4)
    ps.frombytes(data)
    if sys.byteorder != "little":
        ps.byteswap()
    require(list(ps[:bisect_right(ps,100000)]) == g.primes(100000))
    return ps


@cache
def base_log(k, head):
    return g.LOG2.by(k) + log_small(head,4096)


def fast_log(p):
    if p < 4096:
        a = log_int(p)
        return a.lo, a.hi
    k = p.bit_length()-1
    head = p >> (k-12)
    base = head << (k-12)
    a = base_log(k, head)
    # log(p/base) = 2 atanh(t), 0 <= t < 1/8192.
    # Floor each of the three terms once. Error < 3 scale units.
    # Remaining tail <= 2 t^7 / (7(1-t^2)) < 8192^(-7).
    x, y = p-base, p+base
    u, v = x*x, y*y
    lower = 2*x*SCALE//y + 2*x*u*SCALE//(3*y*v) + 2*x*u*u*SCALE//(5*y*v*v)
    return a.lo+lower, a.hi+lower+10+ceildiv(SCALE,8192**7)


def readings(ps):
    # Snapshot prefix sums only where a tent starts, changes slope or ends.
    def cuts(m):
        x = m**3
        return 15*x//16, x, (16*x-1)//15
    points = range(1, end(LAST)+1)
    prefixes = {}
    lo = hi = divlo = divhi = i = 0
    for stop in sorted({p for m in points for p in cuts(m)}):
        while i<len(ps) and ps[i] <= stop:
            p = ps[i]
            a,b = fast_log(p)
            if i%10000 == 0:
                same(Box(a,b),log_int(p))
            lo += a
            hi += b
            divlo += a//p
            divhi += ceildiv(b,p)
            i += 1
        prefixes[stop] = Box(lo, hi), Box(divlo,divhi)
    values = {}
    for m in points:
        x=m**3
        (a,u),(b,v),(c,w) = (prefixes[j] for j in cuts(m))
        values[m] = ((b-a).by(1,x) - (v-u).by(15,16)
                     + (w-v) - (c-b).by(15,16*x))
    # Independently recompute the old range by summing individual tent terms.
    g.PS, g.CAP = ps, CAP
    for m in range(1, end(27)+1):
        same(values[m],g.z(m))
    g.z = values.__getitem__
    return values


def counts():
    limits = {}
    lines = ["M,last_index,samples,V_lower_scaled,V_upper_scaled,denominator,R_max"]
    for m in range(3,LAST+1):
        S = row(m,1)
        H,b,V = fit(S)
        require(V.lo >= 0 and V.hi < SCALE)
        r = "infinite"
        if len(S)>1:
            require(V.lo>0)
            # (1+V)^(R+1) <= m+2, enclosed from both sides.
            num = log_int(m+2)
            low = log_small(SCALE+V.lo,SCALE).lo
            high = log_small(SCALE+V.hi,SCALE).hi
            n = num.lo//high
            require(n*high < num.lo and num.hi < (n+1)*low)
            limits[m] = r = n-1
        else:
            require(m==3 and V==ZERO)
        lines.append(f"{m},{S[-1]},{len(S)},{V.lo},{V.hi},{SCALE},{r}")
    require(len(limits)==LAST-3)
    print("M=3 singleton. Every fitted loss at M=4..100 is strictly between 0 and 1.")
    for which in (min,max):
        m=which(limits,key=limits.get)
        print(which.__name__, "R_max",limits[m],"at M",m)
        m=which(limits,key=lambda m:fit(row(m,1))[2].lo)
        v=fit(row(m,1))[2]
        require(all(v.hi<fit(row(k,1))[2].lo if which==min else v.lo>fit(row(k,1))[2].hi
                    for k in limits if k!=m))
        print(which.__name__,"1e6 V",v.by(10**6).show(),"at M",m)
    print("R / successful starts out of 97 / longest run of failures, endpoints inclusive")
    for r in sorted({14928,14929,*range(0,max(limits.values())+2500,2500)}):
        good=[m for m in limits if limits[m]>=r]
        edges=[3]+good+[LAST+1]
        length,u,v = max((b-a-1,a+1,b-1) for a,b in zip(edges,edges[1:]))
        print(r,len(good),length, f"{u}..{v}" if length else "-")
    print("Dyadic rows [D,4D), D / 1e6 V")
    for j in range(8):
        D=2**j
        print(D,fit(tuple(range(D,4*D)))[2].by(10**6).show())
    return "\n".join(lines)+"\n"


def micro(v):
    return v.by(10**6).show()


def ordered(points,t):
    F=L=I=ZERO
    for m,w in points:
        a=(g.z(m)-t).by(w)
        I=I+F*abs(a)-L*a
        F,L=F+a,L+abs(a)
    return I


def bucket_cost(weights,D,B,anchor):
    # weights[m]/D is a physical mass. Scale all left weights by D
    # in the ordered product, then cancel D in the normalization.
    if anchor is None:
        right=list(weights.items())
        h=sum(weights.values())
        b=sum((g.z(m).by(w) for m,w in right),ZERO).by(1,h)
        V=sum(((g.z(m)-b).square().by(w) for m,w in right),ZERO)
    else:
        h,b,V=fit(anchor)
        right=[(m,m*m) for m in anchor]
    groups={}
    for m,w in weights.items():
        drift=g.z(m)-b
        value=abs(drift).by(B**6)
        if value.hi < SCALE:
            continue
        require(value.lo > SCALE)
        k=(value.lo//SCALE).bit_length()-1
        require(value.hi < (SCALE << (k+1)))
        groups.setdefault((drift.lo>0,k),[]).append((m,w))
    T=ZERO
    for group in groups.values():
        W=sum(w for m,w in group)
        a=sum((g.z(m).by(w) for m,w in group),ZERO).by(1,W)
        mid=(a+b).by(1,2)
        K=(ordered(group+right,mid)-ordered(right+group,mid)).by(1,W*h)
        delta=a-b
        rho=sum((abs(g.z(m)-mid).by(w) for m,w in right),ZERO).by(1,h)
        same(K,delta*(abs(delta).by(1,2)+rho))
        T=T+abs(K).by(W,D)
    exact=sum(((g.z(m)-b).square().by(w) for m,w in weights.items()),ZERO).by(1,D)
    W=sum(weights.values())
    bound=T.by(9,8)+Box(SCALE,SCALE).by(W,D*B**12)
    require(exact.hi<bound.lo)
    diff=T-exact
    require(diff.hi<=0 or diff.square().hi < (exact*V).by(W,D*h).lo)
    return exact,T,bound,len(groups)


def shell(B,E,anchor):
    from math import lcm,isqrt
    indices=range(B,E)
    H={i:i*i for i in indices}
    step=isqrt(isqrt(B))
    grid=sorted(set(range(B,E,step)) | {E-1})
    pairs=list(zip(grid,grid[1:]))
    D=lcm(*(j-i for i,j in pairs))
    weights={m:0 for m in grid}
    weights[E-1]=(E-1)**2*D
    for i,j in pairs:
        for m in range(i,j):
            weights[i]+=m*m*(j-m)*(D//(j-i))
            weights[j]+=m*m*(m-i)*(D//(j-i))
    require(sum(weights.values())==D*sum(H.values()))
    if anchor is None:
        gl,gt,gu,ng=bucket_cost(weights,D,B,None)
        require(gt.hi<gl.by(2).lo)
        print(f"Local [{B},{E}): {len(grid)}/{E-B} nodes, {ng} swaps, 1e6 V_grid={micro(gl)}, 1e6 T={micro(gt)}")
        return
    actual,T,upper,nb=bucket_cost(H,1,B,anchor)
    h,b,V=fit(anchor)
    err=ZERO
    interpolated=(g.z(E-1)-b).square().by((E-1)**2)
    for i,j in pairs:
        for m in range(i,j):
            zhat=(g.z(i).by(j-m)+g.z(j).by(m-i)).by(1,j-i)
            interpolated=interpolated+(zhat-b).square().by(m*m)
            err=err+(g.z(m)-zhat).square().by(m*m)
    gl,gt,gu,ng=bucket_cost(weights,D,B,anchor)
    require(interpolated.hi<=gl.lo or len(grid)==len(indices))
    require(gl.hi<interpolated.by(3*max(H.values()),min(H.values())).lo)
    # This finite bound includes the measured full-grid discrepancy.
    root=isqrt(gu.hi*err.hi)+1
    sparse=gu+err+Box(0,2*root)
    require(actual.hi<sparse.hi)
    print(f"  m={B}..{E-1}, loss={micro(actual)}, groups={nb}, T={micro(T)}, bound={micro(upper)}")
    print(f"    stride {step}, grid {len(grid)}/{E-B}, groups={ng}, interpolation error={micro(err)}, checked upper < {sparse.by(10**6).show().split(', ')[1][:-1]}")
    return actual,upper,sparse.hi,len(grid),ng


def bridge(M,N):
    A,C=row(M,1),row(N,1)
    HA,a,VA=fit(A)
    HC,b,VC=fit(C)
    mid=(a+b).by(1,2)
    K=abs(g.swap(A,C,mid))
    E=(a-b).square().by(HA*HC,HA+HC)
    J=K.by(HA*HC,HA+HC)
    require(E.hi<J.lo)
    print(f"Starts {M} to {N}, rows [{M},{A[-1]}] and [{N},{C[-1]}] (losses in millionths)")
    print(f"  endpoint slopes cost E={micro(E)}, midpoint J={micro(J)}")
    lo=A[-1]+1
    gap=certificate=ZERO
    sparse=grids=groups=0
    while lo<N:
        hi=min(2*lo,N)
        v,u,s,size,ng=shell(lo,hi,C)
        gap,certificate=gap+v,certificate+u
        sparse+=s
        grids+=size
        groups+=ng
        lo=hi
    shared=VA+VC+K.by(HA)
    # Use the right fit for the entire union. Overlap counted twice is harmless.
    total=shared+certificate
    union=tuple(range(M,C[-1]+1))
    bound=total.hi
    if A[-1]>=N:
        # Sharpen for an overlap using a single pooled slope and subtracting
        # the duplicated loss at that slope.
        t=(a.by(HA)+b.by(HC)).by(1,HA+HC)
        overlap=tuple(range(N,A[-1]+1))
        total=VA+VC+J-loss(overlap,t)
        bound=total.hi
        require(loss(union,t).hi<bound)
    else:
        require(loss(union,b).hi<bound)
        print(f"  interior actual={micro(gap)}, certified={micro(certificate)}")
        print(f"  measured grid version: {grids} interior grid nodes, {groups} comparisons, 1e6 upper <= {micro(Box(shared.hi+sparse,shared.hi+sparse)).split(', ')[1][:-1]}")
    values={m:fit(row(m,1))[2] for m in range(M,N+1)}
    peak=max(values,key=lambda m:values[m].lo)
    require(all(v.hi<values[peak].lo for m,v in values.items() if m!=peak))
    require(values[peak].hi<bound)
    n=log_int(M+2).lo//log_small(SCALE+bound,SCALE).hi
    print(f"  upper={micro(total)}, max V={micro(values[peak])} at {peak}, all pass at R={n-1}")


def main():
    ps=prime_list()
    print(f"{len(ps)} split primes in (23,{CAP}]. SHA-256 {DIGEST}")
    readings(ps)
    table=counts()
    for j in range(4,8):
        shell(2**j,4*2**j,None)
    for M,N in [(5,16),(33,59),(8,100)]:
        bridge(M,N)
    if sys.argv[1:]==["--write-table"]:
        (HERE/"frequency.csv").write_text(table,encoding="utf8")
    else:
        require(len(sys.argv)==1, "Use --write-table to regenerate frequency.csv")
        require(table==(HERE/"frequency.csv").read_text(encoding="utf8"))
    print("All interval checks passed.")


if __name__=="__main__":
    main()
