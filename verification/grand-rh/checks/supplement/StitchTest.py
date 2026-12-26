"""Ball arithmetic for two translated prime windows and a withheld third one.
The zeta zero is used only for scoring after all prime sums have been formed.
"""
from pathlib import Path
from math import isqrt,comb,factorial
import json,sys,hashlib
root=Path(__file__).resolve().parent
import flint
from flint import arb,acb,ctx
ctx.prec=128
Ns=range(3,10)
t=14
limit=2000000

def primes():
    mask=bytearray([1])*(limit+1)
    for n in range(2,isqrt(limit)+1):
        if mask[n]:mask[n*n::n]=bytes(1+(limit-n*n)//n)
    for n in range(2,limit+1):
        if mask[n]:yield n

def spline(y,N):
    # y here is twice log(m) minus twice the translation.
    if y<N or y>3*N:return None
    assert y>N and y<3*N
    if y>2*N:y=4*N-y
    else:assert y<2*N
    x=(y-N)/2
    res=arb(0)
    for k in range(N//2+1):
        if x<k:break
        assert x>k
        res+=(-1)**k*comb(N,k)*(x-k)**(N-1)
    return res/factorial(N-1)

def sums():
    assert arb(limit).log()>arb(3*max(Ns)+2)/2
    W={}
    counts={}
    for N in Ns:
        for r in range(3):
            counts[N,r]=0
            for b in range(2):
                z=acb(arb(1)/2+arb(b)/4,-t)
                H=(z*arb(3)/2).exp()-(z/2).exp()
                W[N,r,b]=-(z*r/2).exp()*(H/z)**N
    for p in primes():
        m=p
        lp=arb(p).log()
        y=lp
        while m<=limit:
            v=lp*(acb(-arb(1)/2,-t)*y).exp()
            u=v*(y/4).exp()
            for N in reversed(Ns):
                if 2*y>3*N+2:break
                if 2*y<N:continue
                for r in range(3):
                    w=spline(2*y-r,N)
                    if w is None:continue
                    counts[N,r]+=1
                    W[N,r,0]+=w*v
                    W[N,r,1]+=w*u
            m*=p
            y+=lp
    return W,counts

def main():
    assert __debug__
    W,counts=sums()
    reference=acb.zeta_zero(1)
    rows=[]
    for b in (0,1):
        for N in Ns:
            a,u,v=[W[N,r,b] for r in range(3)]
            assert abs(a)>0 and (u/a).real>0
            pred=acb(arb(1)/2,t)+2*(u/a).log()
            err=abs(pred-(reference+arb(b)/4))
            gap=abs(u)**2-abs(a)**2
            jump=abs(u*u/a-v)/abs(v)
            row=dict(N=N,shift=b/4,t=t,terms=[counts[N,r] for r in range(3)],
                     readings=[str(x) for x in (a,u,v)],reconstructed=str(pred),
                     referenceDistance=str(err),signedDifference=str(gap),
                     heldOutRelativeError=str(jump))
            print(b,N,float(pred.real),float(pred.imag),float(err),float(gap),float(jump),flush=True)
            rows.append(row)
    info=dict(precision=ctx.prec,flint=flint.__version__,reference=str(reference),
              script=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),rows=rows)
    (root/'StitchTest.json').write_text(json.dumps(info,indent=2)+'\n')
if __name__=='__main__':main()
