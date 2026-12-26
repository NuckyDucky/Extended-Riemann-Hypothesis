"""Independent finite count, matching and interval costs in the cubic alphabet."""
from collections import Counter, defaultdict
import csv, hashlib, json
from math import isqrt, fsum, log2
from pathlib import Path
from Transport import old_turn
ROOT=Path(__file__).resolve().parent
Q=10**26
def sha(p):return hashlib.sha256((ROOT/p).read_bytes()).hexdigest()
def s(p):return isqrt((4*Q*Q)//p)  # floor of 2Q/sqrt(p)
def band(v,r):
    return [v-r,v+r]
def read():
    top=10**6
    sieve=bytearray([1])*(top+1)
    for p in range(2,isqrt(top)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((top-p*p)//p+1)
    a={}
    with (ROOT/'primes.csv').open() as f:
        for row in csv.DictReader(f):
            p,t,tr=map(int,(row["p"],row["tau"],row["sexticTrace"]))
            if p>top:break
            if p==23:continue
            z=old_turn(p)
            assert (-1 if z==9%p else 2 if z==0 else 0)==tr
            assert (t-tr)%23==0 and tr in [-1,0,2]
            a[p]=-tr
    assert list(a)==[k for k in range(2,top+1) if k!=23 and sieve[k]]
    return a


def unpack(L,U,rank,pair):
    # Rank 0 and rank (#primes+1) are boundary addresses.
    index={L:0,**rank,U:len(rank)+1}
    jumps=[abs(index[p]-index[t]) for p,t in pair]
    assert min(jumps)>=1
    words=defaultdict(list)
    for p,t in pair:
        if L<t<U:words[t].append(p)
    samples=[]
    for t,ps in words.items():
        p,q=sorted(ps)
        if p==L or q==U:continue
        word='SCC' if t<p else 'CSC' if t<q else 'CCS'
        distance=rank[max(q,t)]-rank[min(t,p)]+1
        fee=abs(s(t)-s(p))+abs(s(t)-s(q))
        samples.append((word,t,p,q,distance,fee))
    n=len(samples)
    bins=[3,5,10,20,50,100,200,500,1000,10**9]
    buckets=[sum(lo<r[4]<=hi for r in samples) for lo,hi in zip([2]+bins,bins)]
    spans=sorted(r[4] for r in samples)
    assert sum(buckets)==n
    return dict(n=n,counts=dict(Counter(r[0] for r in samples)),buckets=buckets,
        examples={k:sorted([r[1:5] for r in samples if r[0]==k],key=lambda a:(a[-1],a[0]))[:3] for k in ['CCS','CSC','SCC']},
        median=spans[(n-1)//2] if n else None,maximum=spans[-1] if n else None,
        p90=spans[(9*n-1)//10] if n else None,
        sum_gap=sum(jumps),squares=sum(d*d for d in jumps),max_gap=max(jumps),
        ideal_bits_per_jump=fsum(log2(d*(d+1)) for d in jumps)/len(jumps)),samples

def latest(cs,ss):
    # All pending sites have the same sign. A new opposite site closes the latest one.
    stack=[]
    out=[]
    for p,sign in sorted([(p,1) for p in cs]+[(p,-1) for p in ss]):
        if stack and stack[-1][1]!=sign:
            q,_=stack.pop()
            out.append((p,q) if sign==1 else (q,p))
        else:stack.append((p,sign))
    assert not stack and sorted(p for p,t in out)==cs and sorted(t for p,t in out)==ss
    return out


def hybrid(cs,ss,k,R):
    # Form maximal consecutive blocks of the original rank pairing.
    # Every possible new pair inside its block has jump at most R.
    i=0
    out=[]
    while i<len(cs):
        j=i+1
        while j<len(cs) and k[cs[j]]-k[ss[i]]<=R and k[ss[j]]-k[cs[i]]<=R:
            j+=1
        out.extend(latest(cs[i:j],ss[i:j]))
        i=j
    return out


def capped(original,k,R):
    # Keep the remaining assignment sorted and feasible after each early closure.
    out=[]
    for sign in [1,-1]:
        pairs=sorted((max(p,t),min(p,t)) for p,t in original if (p-t)*sign>0)
        u=[b for t,b in pairs]
        z=[a for a,b in pairs]
        assert u==sorted(u)
        for j,w in enumerate(z):
            i=j
            while i+1<len(z) and u[i+1]<w and k[z[i+1]]-k[u[i]]<=R:
                i+=1
            t=u[i]
            if i>j:u[j+1:i+1]=u[j:i]
            assert 0<k[w]-k[t]<=R
            out.append((w,t) if sign==1 else (t,w))
    assert Counter(p for p,t in out)==Counter(p for p,t in original)
    assert Counter(t for p,t in out)==Counter(t for p,t in original)
    return out

def window(a,B):
    L,U=B,B**3
    points={p:v for p,v in a.items() if L<p<U}
    rank={p:r for r,p in enumerate(points,1)}
    C=[p for p,v in points.items() if v==1]
    S=[p for p,v in points.items() if v==-2]
    cuts=defaultdict(int)
    last=L
    D=0
    count=Counter()
    for p,v in points.items():
        if not v:continue
        cuts[D]+=s(last)-s(p)
        count[D]+=1
        last=p
        D+=v
    cuts[D]+=s(last)-s(U)
    count[D]+=1
    total=s(L)-s(U)
    assert sum(cuts.values())==total
    small=0
    for m,w in sorted(cuts.items()):
        if 2*(small+w)>=total:break
        small+=w
    # Each difference of floors has error below one scaled unit.
    r=sum(count.values())
    assert 2*(max(small,total-small-w)+r)<total-1
    def price(c):
        return band(sum(abs(d-c)*v for d,v in cuts.items()),sum(n*abs(d-c) for d,n in count.items()))
    slotsC=[L]*max(0,-m)+C+[U]*max(0,m-D)
    slotsS=[L]*max(0,m)+[p for p in S for _ in range(2)]+[U]*max(0,D-m)
    pair=list(zip(slotsC,slotsS,strict=True))
    P=sum(abs(s(c)-s(t)) for c,t in pair)
    assert price(m)[0]<=P<=price(m)[1]
    assert P==sum(abs(d-m)*v for d,v in cuts.items())
    stack=latest(slotsC,slotsS)
    assert P==sum(abs(s(c)-s(t)) for c,t in stack)
    fifo,fr=unpack(L,U,rank,pair)
    lifo,lr=unpack(L,U,rank,stack)
    assert fifo['sum_gap']==lifo['sum_gap'] and fifo['max_gap']<=lifo['max_gap']
    assert fifo['squares']<=lifo['squares'] and fifo['ideal_bits_per_jump']+1e-12>=lifo['ideal_bits_per_jump']
    triples=defaultdict(list)
    for c,t in pair:
        if L<t<U:triples[t].append(c)
    stats={}
    rows=[]
    for t,(p,q) in triples.items():
        if p==L or q==U:continue
        word='SCC' if t<p else 'CSC' if t<q else 'CCS'
        span=rank[max(q,t)]-rank[min(t,p)]+1
        fee=abs(s(t)-s(p))+abs(s(t)-s(q))
        rows.append((word,t,p,q,span,fee))
    for k in ['SCC','CSC','CCS']:
        sub=[r for r in rows if r[0]==k]
        if not sub:continue
        costs=sum(r[-1] for r in sub)
        spans=sorted(r[4] for r in sub)
        stats[k]=dict(n=len(sub),median_span=spans[(len(spans)-1)//2],min_span=spans[0],
            max_span=spans[-1],cost=band(costs,2*len(sub)),min_example=min(sub,key=lambda r:r[-1])[1:5])
    n=len(rows)
    bins=[3,5,10,20,50,100,200,500,1000,10**9]
    buckets=[sum(lo<r[4]<=hi for r in rows) for lo,hi in zip([2]+bins,bins)]
    assert sum(buckets)==n and n*2<=len(C) and n<=len(S)
    assert rows==fr and fifo['buckets']==buckets
    internal=sum(row[-1] for row in rows)
    assert internal<=P
    prices=price(m)
    certificate=[max(prices[0],P-len(pair)),min(prices[1],P+len(pair))]
    assert certificate[0]<=certificate[1]
    variants={}
    caps={}
    if B==100:
        idx={L:0,**rank,U:len(rank)+1}
        for R in [fifo['max_gap'],650,800,1000,1500,2000,4000,8000]:
            hp=hybrid(slotsC,slotsS,idx,R)
            assert P==sum(abs(s(c)-s(t)) for c,t in hp)
            v,vr=unpack(L,U,rank,hp)
            assert v['counts']==fifo['counts'] and v['sum_gap']==fifo['sum_gap']
            assert v['max_gap']<=R and fifo['squares']<=v['squares']<=lifo['squares']
            assert fifo['ideal_bits_per_jump']>=v['ideal_bits_per_jump']>=lifo['ideal_bits_per_jump']
            variants[R]=v
            cp=capped(pair,idx,R)
            assert P==sum(abs(s(c)-s(t)) for c,t in cp)
            z,zr=unpack(L,U,rank,cp)
            assert z['counts']==fifo['counts'] and z['sum_gap']==fifo['sum_gap']
            assert z['max_gap']<=R and fifo['squares']<=z['squares']<=lifo['squares']
            assert fifo['ideal_bits_per_jump']>=z['ideal_bits_per_jump']>=lifo['ideal_bits_per_jump']
            caps[R]=z
            if R==fifo['max_gap']:
                with (ROOT/'CappedDictionary.csv').open('w',newline='') as f:
                    wri=csv.writer(f)
                    wri.writerow(['pattern','split','cycle_1','cycle_2','prime_positions_inclusive','cost_approx'])
                    for word,t,p,q,span,fee in sorted(zr,key=lambda row:row[1]):wri.writerow([word,t,p,q,span,format(fee/Q,'.14g')])
                with (ROOT/'CappedPairs.csv').open('w',newline='') as f:
                    wri=csv.writer(f)
                    wri.writerow(['cycle_site','split_slot','boundary','cost_approx'])
                    for p,t in cp:wri.writerow([p,t,int(p in (L,U) or t in (L,U)),format(abs(s(p)-s(t))/Q,'.14g')])
                with (ROOT/'BlockDictionary.csv').open('w',newline='') as f:
                    wri=csv.writer(f)
                    wri.writerow(['pattern','split','cycle_1','cycle_2','prime_positions_inclusive','cost_approx'])
                    for word,t,p,q,span,fee in sorted(vr,key=lambda row:row[1]):wri.writerow([word,t,p,q,span,format(fee/Q,'.14g')])
                with (ROOT/'BlockPairs.csv').open('w',newline='') as f:
                    wri=csv.writer(f)
                    wri.writerow(['cycle_site','split_slot','boundary','cost_approx'])
                    for p,t in hp:wri.writerow([p,t,int(p in (L,U) or t in (L,U)),format(abs(s(p)-s(t))/Q,'.14g')])
        with (ROOT/'RecencyDictionary.csv').open('w',newline='') as f:
            wri=csv.writer(f)
            wri.writerow(['pattern','split','cycle_1','cycle_2','prime_positions_inclusive','cost_approx'])
            for word,t,p,q,span,fee in sorted(lr,key=lambda row:row[1]):wri.writerow([word,t,p,q,span,format(fee/Q,'.14g')])
        with (ROOT/'RecencyPairs.csv').open('w',newline='') as f:
            wri=csv.writer(f)
            wri.writerow(['cycle_site','split_slot','boundary','cost_approx'])
            for p,t in stack:wri.writerow([p,t,int(p in (L,U) or t in (L,U)),format(abs(s(p)-s(t))/Q,'.14g')])
        with (ROOT/'CubicDictionary.csv').open('w',newline='') as f:
            wri=csv.writer(f)
            wri.writerow(['pattern','split','cycle_1','cycle_2','prime_positions_inclusive','cost_approx'])
            for word,t,p,q,span,fee in rows:wri.writerow([word,t,p,q,span,format(fee/Q,'.14g')])
        with (ROOT/'CubicPairs.csv').open('w',newline='') as f:
            wri=csv.writer(f)
            wri.writerow(['cycle_site','split_slot','boundary','cost_approx'])
            for p,t in pair:wri.writerow([p,t,int(p in (L,U) or t in (L,U)),format(abs(s(p)-s(t))/Q,'.14g')])
    return dict(L=L,U=U,C=len(C),S=len(S),T=len(points)-len(C)-len(S),residual=D,blocks=variants,caps=caps,
        median=m,raw=price(0),opt=certificate,pairs=len(pair),boundary_pairs=abs(m)+abs(D-m),fifo=fifo,lifo=lifo,
        boundary_touching_cost=band(P-internal,len(pair)-2*n),complete=n,patterns=stats,buckets=buckets)
def main():
    if not __debug__:raise RuntimeError("enable assertions")
    a=read()
    windows=[window(a,B) for B in [4,6,8,10,12,16,20,25,32,40,50,64,80,90,100]]
    report=dict(scale=Q,windows=windows,
        hashes={f:sha(f) for f in ['PrimeWords.py','Transport.py','primes.csv','CubicDictionary.csv',
        'CubicPairs.csv','RecencyDictionary.csv','RecencyPairs.csv','BlockDictionary.csv','BlockPairs.csv',
        'CappedDictionary.csv','CappedPairs.csv']})
    (ROOT/'PrimeWords.json').write_text(json.dumps(report,indent=2)+'\n')
    for d in windows:
        print(d['L'],d['C'],d['S'],d['T'],d['median'],d['residual'],d['complete'],
              round(d['raw'][0]/Q,7),round(d['opt'][0]/Q,7))
    for k,v in windows[-1]['caps'].items():
        print(k, v['median'],v['maximum'],v['p90'],v['max_gap'],v['ideal_bits_per_jump'],v['buckets'][0])
if __name__=='__main__':main()
