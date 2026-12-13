"""Full dilation sweep for [1/2,1], s in [1,2]. Not a regular scale.
Every event is isolated: equality of two different boundary events
would require p=2p'. At an event the closed band equals one adjacent cell.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,log
import json
home=Path(__file__).parent
R=(1,5,7,11)
labels=[f'{r}:{k}' for r in R for k in ('id','swap','turn')]
size=[1,3,2]*4
def chi(r):
    a=1 if r%3==1 else -1
    b=1 if r%4==1 else -1
    return [1,a,b,-a*b]
Q=10**24
def small(a,b):
    # floor each term, remainder beyond 32 terms is <1/Q for 0<=a/b<=1/3
    assert 0<=3*a<=b and 3*65*3**65>8*Q
    return sum(2*Q*a**j//(j*b**j) for j in range(1,65,2))
L=small(1,3)
def wt(p):
    k=p.bit_length()-1
    lo=k*L+small(p-2**k,p+2**k)
    hi=lo+(k+1)*33
    return lo*(p-1)//(p*p),hi*(p-1)//(p*p)+1
def cubic(p):
    def mul(a,b):
        i,j,k=a;x,y,z=b
        return ((i*x+j*z+k*y)%p,(i*y+j*x+j*z+k*y+k*z)%p,(i*z+j*y+k*x+k*z)%p)
    def frob(a):
        b=(1,0,0);t=p
        while t:
            if t%2:b=mul(a,b)
            a=mul(a,a);t//=2
        return b
    x=(0,1,0);y=frob(x)
    if x==y: return 0
    z=frob(y)
    if x==z: return 1
    assert frob(z)==x
    return 2
def decode(v):
    def dot(u,w):return sum(a*b for a,b in zip(u,w))
    T,D,C=([dot(row,chi(r))//4 for r in R] for row in v)
    out=[]
    for t,d,c in zip(T,D,C):out.extend([t+d-2*c,t-d,t+d+c])
    return out
def sweep(X):
    events=[];rows={}
    for p in range(X//4+1,X+1):
        if p in (2,3,23) or any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        k=cubic(p)
        assert (pow(-23,(p-1)//2,p)==1)==(k!=1)
        if X==2048:assert (3-sum((x**3-x-1)%p==0 for x in range(p)))==(0,2,3)[k]
        rows[p]=(3*R.index(p%12)+k,*wt(p))
        events.append((F(X,p) if 2*p>X else F(X,2*p),p, -1 if 2*p>X else 1))
    events.sort()
    assert len(set(e[0] for e in events))==len(events)
    low=[0]*12;high=low.copy();v=[[0]*4 for _ in range(3)]
    def add(p,sg):
        j,a,b=rows[p];k=j%3
        low[j]+=sg*a*(6//size[j]);high[j]+=sg*b*(6//size[j])
        for i,z in enumerate([1,(1,-1,1)[k],(-2,0,1)[k]]):
            for l,w in enumerate(chi(p)):v[i][l]+=sg*z*w*a
    for p in rows:
        if 2*p>X:add(p,1)
    edges=[F(1)]+[e[0] for e in events]+[F(2)]
    mins=[10**40]*12;minlo=mins.copy();peaklo=10**40;peakhi=peaklo
    wins=set();aver=[0.]*12;minat=['']*12;counts=[]
    masks={}
    for n,(a,b) in enumerate(zip(edges,edges[1:])):
        assert decode(v)==low
        peaklo=min(peaklo,max(low));peakhi=min(peakhi,max(high))
        wins.add(labels[low.index(max(low))])
        counts.append(sum(4*z>L+33 for z in low))
        assert all(4*z<L or 4*y>L+33 for z,y in zip(high,low))
        mask=sum(1<<j for j,z in enumerate(high) if 4*z<L)
        masks.setdefault(mask,(a,b,high.copy()))
        for j,y in enumerate(high):
            if y<mins[j]:mins[j]=y;minat[j]=str((a+b)/2)
            minlo[j]=min(minlo[j],low[j])
            aver[j]+=log(float(b/a))/log(2)*low[j]/(6*Q)
        if n<len(events):add(*events[n][1:])
    direct=[0.]*12
    for p,(j,w,_) in rows.items():
        l=max(F(1),F(X,2*p));h=min(F(2),F(X,p))
        direct[j]+=w/(Q*size[j])*log(float(h/l))/log(2)
    assert max(abs(x-y) for x,y in zip(direct,aver))<1e-12
    # Exact set cover on realized masks. Keep a shortest list per union.
    paths={0:[]}
    for mask in masks:
        for u,path in list(paths.items()):
            if u|mask not in paths or len(paths[u|mask])>len(path)+1:
                paths[u|mask]=path+[mask]
    visits=[]
    for mask in paths.get(4095,[]):
        a,b,vals=masks[mask]
        mid=next(F((a.numerator*j)//a.denominator+1,j) for j in range(1,10**6)
                 if F((a.numerator*j)//a.denominator+1,j)<b)
        visits.append(dict(dilation=str(mid),below=[k for j,k in enumerate(labels) if mask>>j&1],
                           upperBounds=[4*z for z in vals]))
    return dict(X=X,primes=len(rows),cells=len(edges)-1,winners=sorted(wins),minimumCover=visits,
        baseline=log(2)/24,minAbove=min(counts),maxAbove=max(counts),
        everyDilationHasExcess=4*peaklo>L+33,eachClassEscapes=4*max(mins)<L,
        boundsUnits='integers in units 1/(24*10^24)',baselineBounds=[L,L+33],
        maxMinBounds=[4*max(minlo),4*max(mins)],minMaxBounds=[4*peaklo,4*peakhi],
        maxMin=max(mins)/(6*Q),minMax=peaklo/(6*Q),logAverageMax=max(aver),
        witnessByClass={k:dict(s=minat[j],upper=4*mins[j],logAverage=aver[j]) for j,k in enumerate(labels)})
if __name__=='__main__':
    data=[sweep(2**j) for j in (11,13,15,17)]
    for d in data:print({k:d[k] for k in ('X','primes','cells','minAbove','maxAbove','baseline','maxMin','minMax','logAverageMax','everyDilationHasExcess','eachClassEscapes')})
    (home/'band-sweep.json').write_text(json.dumps(data,indent=2))
    for row in data:print(row['X'],[(z['dilation'],z['below']) for z in row['minimumCover']])
