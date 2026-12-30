"""Full sixth-power cells. Python 3.10+, PowerShell 7. No floating-point test decisions."""
from array import array
from bisect import bisect_right
from hashlib import sha256
from math import isqrt
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
from bounds import fast_log, Box, ZERO, CENTER, SCALE as S, ceildiv, require, same, log_small, log_int

OLD_CAP = 479418769
OLD_DIGEST = "c4580ff63f1379f43b3ff30e82501fd5e51442bc1e69acbb673604aa9279280a"
MAXIMUM = 32
CAP = 16*MAXIMUM**6//15
DIGEST = "5f3fa4fb21e06f3d7fb229ba8b7e2ac86c127f7f556211a520ffe134840088f4"
ONE = Box(S,S)
R = ONE.by(15,16)
root = isqrt(15*S*S//16)
ROOT_R = Box(root,root+1)


def split_list(path=None):
    if path is None:
        data = subprocess.check_output(["pwsh","-NoProfile","-NonInteractive",
                      "-File",str(HERE/"SplitPrimes.ps1"),str(CAP)])
    else:
        data = Path(path).read_bytes()
    require(sha256(data).hexdigest()==DIGEST, "split list differs")
    primes=array("I")
    require(primes.itemsize==4)
    primes.frombytes(data)
    if sys.byteorder!="little":
        primes.byteswap()
    count=bisect_right(primes,OLD_CAP)
    require(sha256(data[:4*count]).hexdigest()==OLD_DIGEST)
    return primes


def ratio(a,b):
    require(b.lo>0)
    return a*Box(S*S//b.hi,ceildiv(S*S,b.lo))


def cuts(m):
    x=m**6
    return 15*x//16,x,(16*x-1)//15


def prefixes(primes):
    # Three moments of log p with powers of p equal to 0, -1 and -1/2.
    steps=sorted({p for m in range(1,MAXIMUM+1) for p in cuts(m)})
    snaps={}
    a=b=c=d=e=f=i=0
    for end in steps:
        while i<len(primes) and primes[i]<=end:
            p=primes[i]
            lo,hi=fast_log(p)
            a+=lo
            b+=hi
            c+=lo//p
            d+=ceildiv(hi,p)
            e+=isqrt(lo*lo//p)
            f+=isqrt(hi*hi//p)+1
            i+=1
        snaps[end]=Box(a,b),Box(c,d),Box(e,f)
    require(i==len(primes))
    return snaps


def primitive(snaps,m):
    # x=sqrt(X). Sum whole tents up to p<=X. Subtract remaining right tails
    # for rX<p<=X and add the rising pieces for X<p<X/r.
    x=m**3
    (a,b,c),(d,e,f),(g,h,k)=(snaps[i] for i in cuts(m))
    total=(ONE-ROOT_R).square().by(4)*f
    tail=((d-a).by(1,x)+(e-b).by(15*x,16)-ROOT_R*(f-c).by(2)).by(2)
    rising=((h-e).by(x)+(g-d).by(15,16*x)-ROOT_R*(k-f).by(2)).by(2)
    # Also the exact point ordinate U(m^6)/m^6.
    point=((d-a).by(1,x*x)-(e-b).by(15,16)
           +(h-e)-(g-d).by(15,16*x*x))
    return total-tail+rising,point


def clipped_check(primes,m):
    # Directly evaluate the three positive-part primitives on small cells.
    def gate(n,p,kind):
        x=n**3
        w=isqrt(p*S*S)
        q=Box(w,w+1)
        z=ratio(ONE.by(x),q)
        term=[ROOT_R*z-ONE,z-ONE,z-ROOT_R][kind]
        return Box(max(0,term.lo),max(0,term.hi)).square().by(2,x)
    def value(n,p):
        return gate(n,p,0)-gate(n,p,1).by(31,16)+gate(n,p,2)
    return sum(((value(m+1,p)-value(m,p))*log_int(p)
                for p in primes[:bisect_right(primes,cuts(m+1)[2])]),ZERO)


def readings(snaps,primes):
    all_terms={m:primitive(snaps,m) for m in range(1,MAXIMUM+1)}
    cell,point,raw={},{},{}
    for m in range(1,MAXIMUM):
        area=all_terms[m+1][0]-all_terms[m][0]
        if m<=5:
            same(area,clipped_check(primes,m))
        step=2*((m+1)**3-m**3)
        delta=log_small(m+1,m).by(6)
        # z = integral / step. The log-cell width cancels only in this ratio.
        xbar=ratio(ONE.by(step),delta)
        cell[m]=xbar.square().by(1,m),area.by(1,step)
        point[m]=ONE.by(m**5),all_terms[m][1]
        raw[m]=area
    return cell,point,raw


def fit(data,keys):
    H=sum((data[i][0] for i in keys),ZERO)
    b=ratio(sum((data[i][0]*data[i][1] for i in keys),ZERO),H)
    V=sum((data[i][0]*(data[i][1]-b).square() for i in keys),ZERO)
    return H,b,V


def ordered(data,indices,t):
    # i component divided by sqrt(3), omitting internal terms which cancel.
    F=L=I=ZERO
    for m in indices:
        h,z=data[m]
        f=h*(z-t)
        I=I + F*abs(f)-L*f
        F,L=F+f,L+abs(f)
    return I


def fourth(data,M,bits=12):
    row=list(range(M,4*M))
    H,b,V=fit(data,row)
    groups={}
    D=(2**bits)*(M**6)
    for m in row:
        delta=data[m][1]-b
        x=abs(delta).by(D)
        if x.hi<S:
            continue
        require(x.lo>S)
        j=(x.lo//S).bit_length()-1
        require(x.hi<(S<<(j+1)))
        groups.setdefault((delta.lo>0,j),[]).append(m)
    T=ZERO
    for A in groups.values():
        h,a,_=fit(data,A)
        t=(b+a).by(1,2)
        full=ordered(data,A+row,t)-ordered(data,row+A,t)
        K=ratio(full,H*h)
        rho=ratio(sum((data[i][0]*abs(data[i][1]-t) for i in row),ZERO),H)
        same(K,(a-b)*(abs(a-b).by(1,2)+rho))
        T=T+h*abs(K)
    upper=T.by(9,8)+H.by(1,D*D)
    require(T.hi<V.by(2).lo and V.hi<upper.lo)
    centered=sum((data[i][0]*(data[i][1]-CENTER).square() for i in row),ZERO)
    same(centered,V+H*(b-CENTER).square())
    return V,T,upper,centered,len(groups)


def run(primes,snaps):
    cell,point,raw=readings(snaps,primes)
    print(f"{len(primes)} completely split primes p in (23,{CAP}].")
    print("SHA-256 of little-endian prime list",DIGEST)
    print("Clipped three-term primitive agrees on m=1..5. Cell m=2 raw area",raw[2].show(12))
    print("All losses and costs below are in millionths. Threshold 1/(4096*M^6).")
    print("M / sample / groups / V / T / 9T/8 + H*tau^2 / loss at c")
    for M in (1,2,4,8):
        for name,data in (("cell",cell),("left",point)):
            V,T,bound,centered,n=fourth(data,M)
            print(M,name,n,*(v.by(10**6).show() for v in (V,T,bound,centered)))
    print("Sensitivity check. Threshold 1/(2^24 M^6). M / cell T / left T in millionths")
    for M in (1,2,4,8):
        a,b=(fourth(data,M,24)[1] for data in (cell,point))
        print(M,a.by(10**6).show(),b.by(10**6).show())
        require(a.hi<b.lo)
    print("Unscaled signed differences. M / mean absolute difference / largest absolute difference")
    for M in (1,2,4):
        values=[]
        for m in range(M,2*M):
            # Coefficient 8 annihilates every constant slope exactly.
            require(((4*m)**3-(2*m)**3)==8*((2*m)**3-m**3))
            diff=sum((raw[j] for j in range(2*m,4*m)),ZERO)-sum(
                (raw[j] for j in range(m,2*m)),ZERO).by(8)
            values.append(abs(diff))
        mean=sum(values,ZERO).by(1,M)
        peak=Box(max(x.lo for x in values),max(x.hi for x in values))
        print(M,mean.show(12),peak.show(12))
    print("All interval checks passed.")


if __name__=="__main__":
    require(len(sys.argv)<=2,"Optional argument is a binary prime list with the recorded hash.")
    primes=split_list(sys.argv[1] if len(sys.argv)==2 else None)
    run(primes,prefixes(primes))
