"""Finite check in the original log window. All bounds are integers.
Coordinates in Q units, masses in 24Q units. Q=10^24.
"""
from band_sweep import Q,L,wt,chi,cubic,size,decode,home,json,isqrt
from fractions import Fraction as F
from math import factorial
residues=(1,5,7,11)
den=Q*(24*Q)**2
delta=F(1,2000)
length=F(1,125000)
assert Q%length.denominator==0
ell=int(length*Q)

def exp_bounds(lo,hi):
    assert 0<=lo<=hi<=F(1,16)
    def series(x):return sum(x**i/factorial(i) for i in range(17))
    # The tail's successive term ratios are below 1/2.
    return series(lo),series(hi)+2*hi**17/factorial(17)
def enclosure(x,y):
    return x*Q//1,-((-y*Q)//1)
def primes(a,b):
    assert a>23
    s=bytearray([1])*(b-a+1)
    for d in range(2,isqrt(b)+1):
        first=(-a)%d
        if first<len(s):s[first::d]=bytes(1+(len(s)-first-1)//d)
    return [a+i for i,v in enumerate(s) if v]
def run(j):
    X=2**j
    T=(F(j*L,Q),F(j*(L+33),Q))
    r=tuple(delta/1000*(F(1,2)-delta)*t for t in T)
    assert 2*r[0]>=length
    f,g=exp_bounds(2*r[0],2*r[1])
    m,n=exp_bounds(length,length)
    low=enclosure(X/g,X/f)
    high=enclosure(X*f,X*g)
    # Any contributing prime has exp(a) <= p <= exp(b+ell).
    P=primes(low[0]//Q,(-((-high[1]*n)//Q)))
    events=[(*low,None),(*high,None)]
    diag=[0,0]
    count=0
    for p in P:
        enter=enclosure(p/n,p/m)
        leave=(p*Q,p*Q)
        if leave[1]<low[0] or high[1]<enter[0]:continue
        start=tuple(max(a,b) for a,b in zip(enter,low))
        end=tuple(min(a,b) for a,b in zip(leave,high))
        assert end[0]>start[1]
        k=cubic(p)
        assert (k==1)==(pow(-23,(p-1)//2,p)==p-1)
        i=3*residues.index(p%12)+k
        wl,wh=wt(p)
        diag[0]+=(end[0]-start[1])*(24*wl)**2//size[i]
        diag[1]+=(end[1]-start[0])*(24*wh)**2//size[i]
        events.extend([(*start,(i,1,wl,wh)),(*end,(i,-1,wl,wh))])
        count+=1
    events.sort(key=lambda e:e[0])
    W=[[0,0] for _ in size]
    packets=[[0]*4 for _ in range(3)]
    last=low
    energy=[0,0]
    cells=0
    for x,y,change in events:
        if (x,y)!=last:
            assert x>last[1] # order of distinct events is certified
            cells+=1
            dec=decode(packets)
            for i,(a,b) in enumerate(W):
                assert dec[i]*size[i]==6*a
                u=24*a//size[i]-ell
                v=24*b//size[i]-ell
                energy[0]+=(x-last[1])*size[i]*(0 if u<=0<=v else min(u*u,v*v))
                energy[1]+=(y-last[0])*size[i]*max(u*u,v*v)
        last=x,y
        if change:
            i,sg,wl,wh=change
            W[i][0]+=sg*wl
            W[i][1]+=sg*wh
            for row,mult in zip(packets,(1,(1,-1,1)[i%3],(-2,0,1)[i%3])):
                for h,tw in enumerate(chi(residues[i//3])):row[h]+=sg*wl*mult*tw
    assert last==high and not any(any(row) for row in W+packets)
    far=[energy[0]-diag[1],energy[1]-diag[0]]
    z,_=exp_bounds(2*delta*T[0],2*delta*T[1])
    # B=ell. Full threshold is ell * X^(2 delta), half for the far test.
    bound=length*z*den//1
    print(X,count,cells,energy[1]/bound,far[1]/bound)
    return dict(X=X,primes=count,cells=cells,energy=energy,diagonal=diag,far=far,
        thresholdLower=bound,finiteEscape=energy[1]<bound,farTest=2*far[1]<=bound)
if __name__=='__main__':
    data=dict(delta=str(delta),ell=str(length),B=str(length),denominator=den,
              windows=[run(j) for j in range(28,35)])
    (home/'radius-sweep.json').write_text(json.dumps(data,indent=2))
