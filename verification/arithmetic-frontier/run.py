"""Finite arithmetic frontier experiments. No RH premise, Lean proof, or asymptotic claim.
Pinned source definitions: PrimeHornRankArrivals, PrimeHornCrossingGaps,
CylinderPrimePairOverlap, Discriminant23CubicGcd, DedekindRelativePrimePrefix.
Only the modular root counts and integer exponents are exact; logs/areas are floating-point diagnostics.
"""
import argparse
import bisect
import csv
import gzip
import hashlib
import json
import math
import os
from pathlib import Path

# coefficients in ascending order; (polynomial, discriminant, splitting-field degree)
FIELDS = [
    ((-1, -1, 0, 1), -23, 6),
    ((-1, 0, -1, 1), -31, 6),
    ((-1, -1, 0, 0, 1), -283, 24),
]
LIMIT = 1 << 21
SOURCE_PIN = "2da4ea73eb65c3f2dbce606afa36e34188c264e6"
EPS = (0., .01, .05, .1, .25)
EXPECTED = {f"{kind}-{i}" for kind, count in
            (("rank",4),("excursion",4),("pair",4),("gcd",2),("field",2))
            for i in range(count)}

def dump(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, allow_nan=False)+"\n", encoding="utf-8")

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def primes(n):
    sieve = bytearray(b"\x01")*(n+1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\x00"*((n-p*p)//p+1)
    return (p for p in range(2,n+1) if sieve[p])

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def rem(a, b, p):
    a = trim([x%p for x in a])
    b = trim([x%p for x in b])
    if not b:
        raise ZeroDivisionError
    inv = pow(b[-1], -1, p)
    while len(a)>=len(b):
        k = len(a)-len(b)
        v = a[-1]*inv%p
        for j,c in enumerate(b):
            a[k+j] = (a[k+j]-v*c)%p
        trim(a)
    return a

def mulmod(a,b,f,p):
    if not a or not b:
        return []
    t = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            t[i+j] += x*y
    return rem(t, f, p)

def root_count(f,p):
    # gcd(f, X^p-X) counts distinct linear factors.
    a, b, e = [1], [0,1], p
    while e:
        if e&1:
            a = mulmod(a,b,f,p)
        e >>= 1
        if e:
            b = mulmod(b,b,f,p)
    a += [0]*max(0,2-len(a))
    a[1] -= 1
    u,v = trim([c%p for c in f]), trim([c%p for c in a])
    while v:
        u,v = v,rem(u,v,p)
    return len(u)-1

def base_split(D,p):
    if D%p == 0:
        return False
    if p == 2:
        return D%8 in (1,7)
    return pow(D%p,(p-1)//2,p) == 1

def direct_gcd(x, ps):
    # independent small-integer crosscheck of the pinned cubic gcd identity
    b=x//2
    M=math.prod(p**exponent(x,p) for p in ps if p<=2*x and p!=23)
    values=math.prod(abs(j**3-j-1) for j in range(2*x))
    a,c,d=1,0,0
    for j in range(2*x):
        a,c,d=d-j*a,a+d-j*c,c-j*d
    content=math.gcd(a,c,d)
    return M, math.gcd(M,values**b)*math.gcd(M,content**b)**2

def exponent(x,p):
    # floor(2 floor(x/2) min(1/2,max(0,x/p-1/2))) exactly for integer x
    b=x//2
    return min(b,max(0,b*(2*x-p)//p))

def selftest():
    ps=list(primes(307))
    for f,D,n in FIELDS:
        for p in ps:
            brute=sum(sum(c*pow(t,i,p) for i,c in enumerate(f))%p==0 for t in range(p))
            assert root_count(f,p)==brute,(D,p)
            if n==6 and D%p:
                assert base_split(D,p)==(brute in (0,3))
    # S3: irreducible cubics mod 2, nonsquare discriminants.
    assert all(root_count(f,2)==0 for f,_,n in FIELDS if n==6)
    # S4: irreducible quartic mod 2 (no linear or irreducible quadratic factor);
    # factorization 1+3 mod 7 gives a 3-cycle. Transitive group has a 4-cycle
    # and 3-cycle, hence order 24.
    f,D,n=FIELDS[2]
    assert root_count(f,2)==0 and rem(f,[1,1,1],2)
    assert D%7!=0 and root_count(f,7)==1
    f=FIELDS[0][0]
    assert all(root_count(f,p)==3 for p in (59,101,167,173,211,223,271,307))
    for x in (2,3,7,16,31,59):
        M,G=direct_gcd(x,ps)
        expected=math.prod(p**(exponent(x,p)*root_count(f,p))
                           for p in ps if p<=2*x and p!=23)
        assert G==expected,(x,M,G,expected)
    print("EXACT_SMALL_ARITHMETIC_FIXTURES_PASS",flush=True)

def dataset(out, limit):
    selftest()
    out.mkdir(parents=True,exist_ok=True)
    path=out/"primes.csv.gz"
    counts=[{} for _ in FIELDS]
    n=0
    with gzip.open(path,"wt",newline="",encoding="ascii") as stream:
        w=csv.writer(stream)
        w.writerow(["p","roots_m23","roots_m31","roots_m283"])
        for p in primes(limit):
            row=[]
            for i,(f,D,degree) in enumerate(FIELDS):
                r=-1 if D%p==0 else root_count(f,p)
                if r>=0 and degree==6:
                    assert r in (0,1,3) and base_split(D,p)==(r in (0,3))
                if r==len(f)-1:
                    assert base_split(D,p)
                counts[i][str(r)]=counts[i].get(str(r),0)+1
                row.append(r)
            w.writerow([p,*row])
            n+=1
            if n%20000==0:
                print("PRIME_CLASSIFICATIONS",n,p,flush=True)
    dump(out/"dataset.json",{"limit":limit,"primes":n,"root_counts":counts,
        "fields":[{"coefficients":f,"discriminant":D,"splitting_field_degree":n} for f,D,n in FIELDS],
        "excluded":"primes dividing polynomial discriminant; -1 sentinel",
        "sha256":sha(path),"source_pin":SOURCE_PIN,"workflow_commit":os.getenv("GITHUB_SHA"),
        "method":"exact finite field polynomial gcd with X^p-X"})
    print("SHARED_EXACT_PRIME_DATASET_READY",n,flush=True)

def load(path):
    meta=json.loads((path/"dataset.json").read_text())
    file=path/"primes.csv.gz"
    assert sha(file)==meta["sha256"]
    with gzip.open(file,"rt",encoding="ascii") as f:
        rows=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
    assert len(rows)==meta["primes"]
    return rows,meta

def logwindow(i):
    # fixed logarithmic relative width delta=1/4, rounded right endpoint
    k=(10,12,14,16)[i]
    return 1<<k, math.isqrt(math.isqrt(1<<(5*k)))

def rank(rows,i,out):
    lo,hi=1<<(16+i),1<<(17+i)
    c=[p for p,r,*_ in rows if r==0]
    g=[p for p,r,*_ in rows if r==3]
    maxima={side:{str(e):0. for e in EPS} for side in ("cycle_to_green","green_to_cycle")}
    censored={side:0 for side in maxima}
    matched={side:0 for side in maxima}
    worst={}
    with gzip.open(out/"arrivals.csv.gz","wt",newline="") as f:
        w=csv.writer(f);w.writerow(["side","rank","trigger_prime","target_prime","trigger_prefix_index","target_prefix_index","nonnegative_wait"])
        for side,triggers,targets in (("cycle_to_green",c[::2],g),("green_to_cycle",g,c[1::2])):
            for j,p in enumerate(triggers):
                if not lo<=p<hi: continue
                if j>=len(targets):
                    censored[side]+=1
                    w.writerow([side,j+1,p,"",p+1,"",""])
                    continue
                q=targets[j]
                wait=max(0,q-p)
                matched[side]+=1
                w.writerow([side,j+1,p,q,p+1,q+1,wait])
                for e in EPS:
                    v=wait/(p+1)**(.5+e)
                    if v>maxima[side][str(e)]:
                        maxima[side][str(e)]=v
                        if e==0:
                            worst[side]={"rank":j+1,"trigger":p,"target":q,"wait":wait}
    counts=[(p,bisect.bisect_right(c,p)-2*bisect.bisect_right(g,p)) for p,r,*_ in rows if lo<=p<hi]
    return {"band":[lo,hi],"matched":matched,"right_censored":censored,
        "max_wait_over_prefix_power":maxima,"worst_sqrt_wait":worst,
        "max_abs_count_backlog":max((abs(v) for _,v in counts),default=0),
        "prefix_convention":"traceCount uses range m, so a prime p enters at m=p+1"}

def signed_segments(rows,hi):
    events=[]
    for p,r,*_ in rows:
        if p>hi: break
        if r not in (0,3): continue
        w=(1-r)*math.log(p)
        events.append((p,w,1))
        if 2*p<=hi:
            events.append((2*p,-w,-1))
    events.sort()
    raw=comp=0.;active=0;prev=1;j=0
    while j<len(events):
        x=events[j][0]
        if x>prev:
            yield prev,x,raw,active
        while j<len(events) and events[j][0]==x:
            _,w,k=events[j]
            v=w-comp
            t=raw+v
            comp=(t-raw)-v
            raw=t;active+=k;j+=1
        if active==0:
            raw=comp=0.
        prev=x
    if prev<hi: yield prev,hi,raw,active

def pulse(l,r,a,b):
    lo=max(l,a);hi=min(r,b)
    return 0. if hi<=lo else 2*(1/math.sqrt(lo)-1/math.sqrt(hi))

def excursion(rows,i,out=None):
    a,b=logwindow(i)
    positive=[];negative=[]
    last={1:None,-1:None};gap={1:0.,-1:0.};unknown={1:0,-1:0}
    worst={};ambiguous=0
    stream=gzip.open(out/"segments.csv.gz","wt",newline="") if out else None
    try:
        w=csv.writer(stream) if stream else None
        if w: w.writerow(["left","right","raw_signed_log_weight","active_signed_primes"])
        for l,r,raw,active in signed_segments(rows,b):
            if r>a and l<b:
                v=raw*pulse(l,r,a,b)
                positive.append(max(0.,v));negative.append(max(0.,-v))
                if w: w.writerow([max(l,a),min(r,b),raw,active])
            if active and abs(raw)<1e-8:
                if r>a: ambiguous+=1
                # No certified sign inferred from an unresolved near-zero reading.
                if r>a:
                    for s in (1,-1): unknown[s]+=1
                continue
            for s in (1,-1):
                if s*raw<=0:
                    last[s]=r
                elif r>a:
                    if last[s] is None:
                        unknown[s]+=1
                    else:
                        ratio=(r-last[s])/math.sqrt(r)
                        if ratio>gap[s]:
                            gap[s]=ratio
                            worst[str(s)]=[last[s],r]
    finally:
        if stream: stream.close()
    P,N=math.fsum(positive),math.fsum(negative)
    area=min(P,N)
    return {"window":[a,b],"delta":.25,"positive_area":P,"negative_area":N,"smaller_area":area,
        "volume_exponent":math.log(max(1.,area))/math.log(a),
        "max_gap_over_sqrt_cutoff":{str(s):v for s,v in gap.items()},
        "unknown_gap_segments":{str(s):v for s,v in unknown.items()},
        "worst_gap_endpoints":worst,"ambiguous_sign_segments":ambiguous,
        "sign_convention":"p < x <= 2p; numerical event-sweep with open-left segments"}

def allocate(P,N,a,b,reverse):
    P=sorted(P,reverse=reverse);N=sorted(N,reverse=reverse)
    i=j=0;rp=P[0][1] if P else 0.;rn=N[0][1] if N else 0.
    matches=[]
    while i<len(P) and j<len(N):
        p,_=P[i];q,_=N[j]
        volume=pulse(max(p,q),min(2*p,2*q),a,b)
        if volume==0:
            # Inputs are clipped to windows; discard disjoint endpoint in scan direction.
            skip_p=(p<q) != reverse
            if skip_p:
                i+=1;rp=P[i][1] if i<len(P) else 0.
            else:
                j+=1;rn=N[j][1] if j<len(N) else 0.
            continue
        v=min(rp,rn)
        matches.append((p,q,v,v*volume))
        rp-=v;rn-=v
        if rp<=1e-12:
            i+=1;rp=P[i][1] if i<len(P) else 0.
        if rn<=1e-12:
            j+=1;rn=N[j][1] if j<len(N) else 0.
    return math.fsum(v for _,_,_,v in matches),matches

def pair(rows,i,out):
    a,b=logwindow(i)
    P=[(p,math.log(p)) for p,r,*_ in rows if r==0 and a<2*p and p<b]
    N=[(p,2*math.log(p)) for p,r,*_ in rows if r==3 and a<2*p and p<b]
    gp=math.fsum(w*pulse(p,2*p,a,b) for p,w in P)
    gn=math.fsum(w*pulse(p,2*p,a,b) for p,w in N)
    tests=[allocate(P,N,a,b,r) for r in (False,True)]
    best=max(range(2),key=lambda j:tests[j][0])
    saving,matches=tests[best]
    usedp={};usedn={}
    for p,q,v,_ in matches:
        usedp[p]=usedp.get(p,0.)+v
        usedn[q]=usedn.get(q,0.)+v
    capP,capN=dict(P),dict(N)
    assert all(v<=capP[p]+1e-8 for p,v in usedp.items())
    assert all(v<=capN[q]+1e-8 for q,v in usedn.items())
    residual=min(gp,gn)-saving
    actual=excursion(rows,i)["smaller_area"]
    assert residual+1e-7*max(1.,gp,gn)>=actual
    with gzip.open(out/"allocation.csv.gz","wt",newline="") as f:
        w=csv.writer(f);w.writerow(["cycle","green","allocated_log_weight","overlap_area"]);w.writerows(matches)
    return {"window":[a,b],"gross_positive":gp,"gross_negative":gn,"savings":[t[0] for t in tests],
        "best_order":["ascending","descending"][best],"allocated_pairs":len(matches),
        "residual_bound_candidate":residual,"actual_smaller_area":actual,
        "residual_over_actual":residual/actual if actual else None,
        "qualification":"floating-point allocation diagnostics; not a certified upper bound"}

def gcd_job(rows,i,out):
    # Exact valuation vector of log M-log G. Integer x; sample separated bands.
    lo,hi=(8,14) if i==0 else (14,20)
    xs=sorted({int(2**(k/8)) for k in range(8*lo,8*hi)})
    ps=[p for p,*_ in rows]
    records=[]
    with gzip.open(out/"cutoffs.csv.gz","wt",newline="") as f:
        w=csv.writer(f)
        w.writerow(["x","order","cycle_exponent_sum","green_exponent_sum","log_ratio","normalized_log_ratio","normalized_over_sqrt_x","rounding_difference"])
        for x in xs:
            b=x//2
            pos=[];neg=[];ideal=[];ce=ge=0
            for p,r,*_ in rows[:bisect.bisect_right(ps,2*x)]:
                if r not in (0,3):continue
                e=exponent(x,p)
                if r==0: ce+=e;pos.append(e*math.log(p))
                else: ge+=e;neg.append(2*e*math.log(p))
                t=min(1.,max(0.,2*x/p-1.))
                ideal.append((1-r)*t*math.log(p))
            val=math.fsum(pos)-math.fsum(neg)
            norm=val/b
            err=norm-math.fsum(ideal)
            w.writerow([x,b,ce,ge,val,norm,norm/math.sqrt(x),err])
            records.append((x,norm,err))
    return {"integer_cutoff_band":[1<<lo,1<<hi],"sample_count":len(xs),
            "max_normalized_log_ratio_over_x_power":{str(e):max(v/x**(.5+e) for x,v,_ in records) for e in EPS},
            "max_abs_rounding_difference":max(abs(e) for _,_,e in records),
            "max_abs_rounding_over_log_2x":max(abs(e)/math.log(2*x) for x,_,e in records),
            "method":"exact prime valuation exponents; floating-point logarithmic evaluation"}

def field_job(rows,i,out):
    # Two additional nonabelian splitting fields. Maximal abelian subfield:
    # quadratic sign field for S3 or S4. Score = 2 I_base - d_L I_top.
    f,D,degree=FIELDS[i+1]
    windows=[logwindow(j) for j in range(4)]
    report=[{"window":[a,b],"max_prefix_over_x_power":{str(e):None for e in EPS}} for a,b in windows]
    total=comp=0.;prev=1;base_n=top_n=0
    def observe(n,value):
        for (a,b),r in zip(windows,report):
            if a<=n<=b:
                for e in EPS:
                    s=str(e);v=value/n**(.5+e)
                    old=r["max_prefix_over_x_power"][s]
                    if old is None or v>old:r["max_prefix_over_x_power"][s]=v
    with gzip.open(out/"prefixes.csv.gz","wt",newline="") as stream:
        w=csv.writer(stream);w.writerow(["p","root_count","base_splits","top_splits","integer_log_coefficient","signed_prefix"])
        for row in rows:
            p=row[0];r=row[i+2]
            for a,b in windows:
                if prev<a<p:observe(a,total)
                if prev<b<p:observe(b,total)
            observe(p-1,total)
            base=r>=0 and base_split(D,p)
            top=r==len(f)-1
            assert not top or base
            c=2*int(base)-degree*int(top)
            v=c*math.log(p)-comp
            t=total+v;comp=(t-total)-v;total=t
            base_n+=int(base);top_n+=int(top)
            observe(p,total)
            w.writerow([p,r,int(base),int(top),c,total])
            prev=p
    return {"polynomial_coefficients":f,"discriminant":D,"degree":degree,"base_degree":2,
        "base_split_count":base_n,"top_split_count":top_n,"windows":report,
        "score":"2*I(base split) - degree*I(top split), times log p; excludes polynomial-discriminant primes",
        "qualification":"finite samples for two nonabelian fields, not universal all-field bounds"}

def worker(data,kind,index,out):
    out.mkdir(parents=True,exist_ok=True)
    rows,meta=load(data)
    assert meta["limit"]>=LIMIT
    fn={"rank":rank,"excursion":excursion,"pair":pair,"gcd":gcd_job,"field":field_job}[kind]
    print("FRONTIER_WORKER_START",kind,index,flush=True)
    result=fn(rows,index,out)
    dump(out/"report.json",{"worker":f"{kind}-{index}","dataset_sha256":meta["sha256"],
        "source_pin":SOURCE_PIN,"workflow_commit":os.getenv("GITHUB_SHA"),"result":result,
        "proof_accepted":False,"finite_numerical_evidence_only":True,
        "files":{p.name:sha(p) for p in out.iterdir() if p.is_file()}})
    print("FRONTIER_WORKER_COMPLETE",kind,index,flush=True)

def aggregate(inputs,out):
    out.mkdir(parents=True,exist_ok=True)
    reports={}
    for p in sorted(inputs.rglob("report.json")):
        r=json.loads(p.read_text())
        assert r["worker"] not in reports and r["worker"] in EXPECTED
        for name,digest in r["files"].items():
            assert sha(p.parent/name)==digest
        reports[r["worker"]]=r
    hashes={r["dataset_sha256"] for r in reports.values()}
    missing=sorted(EXPECTED-reports.keys())
    dump(out/"summary.json",{"expected_workers":sorted(EXPECTED),"completed_workers":sorted(reports),
        "missing_workers":missing,"dataset_hashes":sorted(hashes),"reports":reports,
        "complete":not missing and len(hashes)==1,"proof_accepted":False})
    print("FRONTIER_AGGREGATE",len(reports),"/",len(EXPECTED),flush=True)
    if missing or len(hashes)!=1:raise SystemExit("Incomplete or inconsistent evidence")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest="command",required=True)
    d=sub.add_parser("dataset");d.add_argument("--out",type=Path,required=True);d.add_argument("--limit",type=int,default=LIMIT)
    w=sub.add_parser("worker");w.add_argument("--data",type=Path,required=True);w.add_argument("--kind",choices=("rank","excursion","pair","gcd","field"),required=True);w.add_argument("--index",type=int,required=True);w.add_argument("--out",type=Path,required=True)
    a=sub.add_parser("aggregate");a.add_argument("--inputs",type=Path,required=True);a.add_argument("--out",type=Path,required=True)
    sub.add_parser("selftest")
    args=p.parse_args()
    if args.command=="dataset":dataset(args.out,args.limit)
    elif args.command=="worker":worker(args.data,args.kind,args.index,args.out)
    elif args.command=="aggregate":aggregate(args.inputs,args.out)
    else:selftest()
