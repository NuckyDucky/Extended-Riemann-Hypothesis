"""Check the real and three imaginary coordinates on actual split-prime cells.
Two independent polynomial integrations with 55-digit Decimal arithmetic.
This is a numerical cross-check, not an interval proof.
"""
from decimal import Decimal as D, localcontext
from functools import cache
from bounds import require, primes

orders=(0,2,3,4)


@cache
def log(x):
    return x.ln()


def pieces(L,H,ps,r,c):
    # g=(aX+b)/sqrt(L) with X=exp(u). Add the center once.
    yield L,H,-c,D(0)
    for p in ps:
        if p*r>=H:
            break
        if p<=r*L:
            continue
        for lo,hi,a,b in ((r*p,p,1/p,-r),(p,p/r,-r/p,D(1))):
            l,h=max(lo,L),min(hi,H)
            if l<h:
                yield l,h,a*log(p),b*log(p)


def moments(L,parts):
    result=[D(0) for j in orders]
    for l,h,a,b in parts:
        result[0]+=a*(h-l)+b*(log(h)-log(l))
        for index,j in enumerate(orders[1:],1):
            result[index]+=L**j*(a*(l**(1-j)-h**(1-j))/(j-1)
                                 +b*(l**(-j)-h**(-j))/j)
    return [v/L.sqrt() for v in result]


def simpson(L,parts,Y):
    # On X >= Y, z=Y/X makes the integrand exactly cubic in z.
    total=D(0)
    for l,h,a,b in parts:
        v=min(Y,h)
        if v>l:
            total+=a*(v-l)+b*(v/l).ln()
        if h>Y:
            x,y=Y/h,Y/max(l,Y)
            def f(z):
                return (6-8*z+3*z*z)*(a*Y+b*z)
            total+=(y-x)*(f(x)+4*f((x+y)/2)+f(y))/6
    return total/L.sqrt()


def projection(L,H,Y,q):
    u,i,j,k=q
    d=Y/L
    if Y<=L:
        return 6*d*d*i-8*d**3*j+3*d**4*k
    if Y>=H:
        return u
    raise ValueError("split the crossing cell first")



def prefix_checks(rows):
    # Rows M=1 and 2 share sixth-power cells 2 and 3. In each row
    # fit the unweighted real total to zero and retain every signed prefix.
    columns={}
    for M in (1,2):
        keys=range(M,4*M)
        masses={i:moments(L,[(L,H,D(1),D(0))]) for i,(L,H,q) in rows.items()}
        drift=sum(rows[i][2][0] for i in keys)/sum(masses[i][0] for i in keys)
        fitted=[[a-drift*b for a,b in zip(rows[i][2],masses[i])] for i in keys]
        budget=max(sum(sum(row[k] for row in fitted[:n])**2 for k in range(4)).sqrt()
                   for n in range(1,len(fitted)+1))
        columns[M]=(drift,budget)
        for u in range(M,4*M):
            for v in range(u+1,4*M+1):
                block=fitted[u-M:v-M]
                for idx,k in enumerate(orders):
                    # Active geometric weight increases for k=0, decreases otherwise.
                    base=rows[v-1][1] if k==0 else rows[u][0]
                    weights=[(rows[i][0]/base)**k*(base/rows[i][0]).sqrt()
                             for i in range(u,v)]
                    value=sum(row[idx]*w for row,w in zip(block,weights))
                    require(abs(value)<=2*budget*max(weights)+D('1e-45'))
        print(f"M={M} real-total fit minus c={drift:.12E}, largest prefix norm={budget:.12E}")
    overlap=sum(masses[i][0] for i in (2,3))
    require(overlap*abs(columns[1][0]-columns[2][0])<=2*(columns[1][1]+columns[2][1]))
    print("Real overlap and 108 weighted sums over contiguous subblocks passed.")


def main():
    with localcontext() as ctx:
        ctx.prec=55
        r=D(15)/16
        c=-log(r)/96
        ps=list(map(D,primes(16*3**12//15)))
        print("s m L H |error at left| |error at right| |split error| |whole-real defect|")
        rows={}
        for s,m in [(6,i) for i in range(1,8)]+[(12,1),(12,2)]:
            L,H=D(m**s),D((m+1)**s)
            Y=(L*H).sqrt()
            parts=list(pieces(L,H,ps,r,c))
            q=moments(L,parts)
            if s==6:
                rows[m]=L,H,q
            # Left endpoint uses imaginary coordinates, right uses real.
            diffs=[(L/z).sqrt()*abs(projection(L,H,z,q)-simpson(L,parts,z)) for z in (L,H)]
            first=moments(L,pieces(L,Y,ps,r,c))
            second=moments(Y,pieces(Y,H,ps,r,c))
            across=first[0]+(Y/L).sqrt()*projection(Y,H,Y,second)
            exact=simpson(L,parts,Y)
            diffs.append((L/Y).sqrt()*abs(exact-across))
            require(max(diffs)<D("1e-42"))
            # Triangle bound on the supremum using genuine contributing terms.
            cap=sum(max(abs(a*l+b),abs(a*h+b)) for l,h,a,b in parts)/L.sqrt()
            delta=log(H)-log(L)
            defect=(L/Y).sqrt()*abs(q[0]-exact)
            require(defect<4*min(D(1),delta)**3*delta*cap)
            print(s,m,L,H,*(f"{x:.2E}" if x else "0" for x in diffs),f"{defect:.10E}")
        print("18 endpoint and 9 crossing comparisons passed. All 9 whole-real defect checks passed.")
        prefix_checks(rows)


if __name__=="__main__":
    main()
