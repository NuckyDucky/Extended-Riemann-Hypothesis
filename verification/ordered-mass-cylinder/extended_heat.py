"""Extend the authenticated two-cubic prime stream; compare signed heat
prefixes on fixed-relative-width windows beyond the previous heat audit.
No proof acceptance from numerical results."""
import argparse
import csv
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE/"smoothing.py"))
OLD = S["OLD"]
AR = OLD["OLD"]
LIMIT = 2**24
SHARDS = 8
BASE = 2**21
KS = (14, 15, 16)
FIELDS = tuple(S["FIELDS"])
PIN = "6ee343e5e922f0a9659c363da6aa6026e6532f7b"

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def dump(p,d):
    S["dump"](p,d)

def bounds(i):
    return BASE+1+(LIMIT-BASE)*i//SHARDS, BASE+1+(LIMIT-BASE)*(i+1)//SHARDS

def shard(args):
    rows,meta = OLD["read_data"](args.data)
    ext, cap = OLD["append_extension"](rows,args.extension)
    assert cap == 6000000
    prior = {p:a for p,a,*_ in ext[len(rows):]}
    assert list(prior)==[p for p in AR["primes"](cap) if p>BASE]
    lo,hi=bounds(args.index)
    args.out.mkdir(parents=True,exist_ok=True)
    path=args.out/"extension.csv.gz"
    count=reused=0
    with gzip.open(path,"wt",newline="",encoding="ascii") as f:
        w=csv.writer(f)
        w.writerow(["p","roots_m23","roots_m31","roots_m283"])
        for p in AR["primes"](hi-1):
            if p<lo:
                continue
            if p in prior:
                a=prior[p]
                reused+=1
            else:
                a=AR["root_count"](AR["FIELDS"][0][0],p)
            b=AR["root_count"](AR["FIELDS"][1][0],p)
            assert a in (0,1,3) and b in (0,1,3)
            assert AR["base_split"](-23,p)==(a in (0,3))
            assert AR["base_split"](-31,p)==(b in (0,3))
            w.writerow([p,a,b,-2])
            count+=1
            if count%20000==0:
                print("EXTENSION_PROGRESS",args.index,count,p,flush=True)
    dump(args.out/"report.json",{"index":args.index,"range":[lo,hi],
        "count":count,"reused_m23":reused,"sha256":sha(path),
        "base_sha256":meta["sha256"],"prior_sha256":sha(args.extension/"extension.csv.gz"),
        "workflow_commit":os.environ.get("GITHUB_SHA"),"source_checkpoint":PIN})
    print("TWO_CUBIC_SHARD_PASS",args.index,count,reused,flush=True)

def merge(args):
    rows,meta=OLD["read_data"](args.data)
    args.out.mkdir(parents=True,exist_ok=True)
    path=args.out/"primes.csv.gz"
    expected=iter(AR["primes"](LIMIT))
    total=0
    receipts=[]
    with gzip.open(path,"wt",newline="",encoding="ascii") as f:
        w=csv.writer(f)
        w.writerow(["p","roots_m23","roots_m31","roots_m283"])
        for row in rows:
            assert row[0]==next(expected)
            w.writerow(row)
            total+=1
        for i in range(SHARDS):
            d=args.root/f"heat-extension-{i}"
            r=json.loads((d/"report.json").read_text())
            p=d/"extension.csv.gz"
            assert r["index"]==i and r["range"]==list(bounds(i))
            assert r["sha256"]==sha(p) and r["base_sha256"]==meta["sha256"]
            assert r["workflow_commit"]==os.environ.get("GITHUB_SHA")
            assert r["source_checkpoint"]==PIN
            count=0
            with gzip.open(p,"rt",newline="",encoding="ascii") as s:
                for row in csv.DictReader(s):
                    prime,a,b,c=(int(row[k]) for k in ("p","roots_m23","roots_m31","roots_m283"))
                    assert prime==next(expected) and bounds(i)[0]<=prime<bounds(i)[1]
                    assert a in (0,1,3) and b in (0,1,3) and c==-2
                    w.writerow([prime,a,b,c])
                    count+=1
                    total+=1
            assert count==r["count"]
            receipts.append(r)
        assert next(expected,None) is None
    assert len({r["prior_sha256"] for r in receipts})==1
    dump(args.out/"dataset.json",{"limit":LIMIT,"primes":total,
        "sha256":sha(path),"base_sha256":meta["sha256"],
        "source_checkpoint":PIN,"workflow_commit":os.environ.get("GITHUB_SHA"),
        "fields":["-23","-31"],"shards":receipts,
        "third_field":"unchanged below original limit; -2 sentinel above"})
    print("EXTENDED_TWO_CUBIC_DATASET_PASS",total,flush=True)

def worker(args):
    import numpy as np
    H=runpy.run_path(str(HERE/"heat_prefix.py"))
    m=json.loads((args.data/"dataset.json").read_text())
    path=args.data/"primes.csv.gz"
    assert m["limit"]==LIMIT and m["sha256"]==sha(path)
    assert m["base_sha256"]==OLD["SHA"] and m["source_checkpoint"]==PIN
    assert m["workflow_commit"]==os.environ.get("GITHUB_SHA")
    with gzip.open(path,"rt",newline="",encoding="ascii") as stream:
        rows=[tuple(map(int,z)) for z in list(csv.reader(stream))[1:]]
    assert len(rows)==m["primes"]
    r,d=S["FIELDS"][args.field]
    K=args.K
    n,k,v,raw=H["terms"](rows,args.field,LIMIT)
    del rows,raw
    A=np.cumsum(v)
    a,b=2**K,2**(1.25*K)
    us=np.linspace(K*math.log(2),1.25*K*math.log(2),K*64+1)
    xs=np.exp(us)
    xs[0],xs[-1]=a,b
    # One fixed truncation across the entire log window; the old panel
    # bound then controls interpolation and the infinite tail separately.
    cap=min(LIMIT,math.ceil(40*b))
    j=int(np.searchsorted(n,cap,side="right"))
    nn,kk,vv,AA=n[:j],k[:j],v[:j],A[:j]
    fixed=[]
    anchored=[]
    for i,x in enumerate(xs):
        x=float(x)
        sample=H["sample"](nn,kk,vv,AA,x,cap,r)
        w=np.exp(-nn/x)*(-np.expm1(-nn/x))/math.sqrt(x)
        pivot=int(np.searchsorted(nn,x*math.log(2),side="right"))-1
        anchor=float(AA[pivot]) if pivot>=0 else 0.
        terms=(AA[:-1]-anchor)*(w[:-1]-w[1:])
        last=(AA[-1]-anchor)*w[-1]
        first=anchor*w[0]
        recon=float(terms.sum()+last+first)
        assert abs(recon-sample[3])<1e-7*max(1.,abs(sample[3]))
        upper=float(np.maximum(terms,0).sum()+max(last,0)+first)
        assert recon<=upper+1e-7
        fixed.append(sample)
        anchored.append((x,anchor,upper,cap))
        if i%256==0: print("HEAT_PROGRESS",args.field,K,i,len(xs),flush=True)
    fine=H["area_panels"](fixed,us)
    coarse=H["area_panels"](fixed[::4],us[::4])
    # Compare the heat result with the sharp reading without truncating
    # any active prime-power atom.
    full=[(int(t),float(z)) for t,z in zip(n[n<b],v[n<b])]
    prime=[(int(t),float(z)) for t,z in zip(n[(k==1)&(n<b)],v[(k==1)&(n<b)])]
    args.out.mkdir(parents=True,exist_ok=True)
    with (args.out/"heat.csv").open("w",newline="") as f:
        w=csv.writer(f)
        w.writerow(["x","prime_heat","square_heat","full_heat","single_heat",
                    "abel_upper","tail_upper","abs_half_heat","peak_prefix",
                    "anchored_upper","anchor_cap"])
        for z,h in zip(fixed,anchored): w.writerow([*z,*h[1:]])
    report={"field":args.field,"degree":d*r,"K":K,"window":[a,b],
        "delta":.25,"dataset_sha256":m["sha256"],"source_checkpoint":PIN,
        "workflow_commit":os.environ.get("GITHUB_SHA"),"fixed_cutoff":cap,
        "sharp_prime_area":S["sharp_area"](prime,a,b)[0],
        "sharp_full_area":S["sharp_area"](full,a,b)[0],
        "fine":fine,"coarse":coarse,
        "full_heat_min":min(z[3] for z in fixed),"full_heat_max":max(z[3] for z in fixed),
        "square_min":min(z[2] for z in fixed),"square_max":max(z[2] for z in fixed),
        "anchored_upper_area":float(sum((us[i+1]-us[i])*H["positive_linear"](
            anchored[i][2],anchored[i+1][2]) for i in range(len(us)-1))),
        "proof_accepted":False,
        "status":"finite floating point; unramified coefficients only; numerical panel allowances not outward-rounded"}
    dump(args.out/"report.json",report)
    print("EXTENDED_HEAT_WINDOW_PASS",json.dumps(report,allow_nan=False),flush=True)

def aggregate(args):
    expected={(f,k) for f in FIELDS for k in KS}
    reports=[]
    for p in sorted(args.root.glob("extended-heat-*/report.json")):
        d=json.loads(p.read_text())
        key=(d["field"],d["K"])
        assert key in expected and d["source_checkpoint"]==PIN
        assert d["workflow_commit"]==os.environ.get("GITHUB_SHA")
        assert not d["proof_accepted"]
        f=d["fine"]
        assert f["panels"]==d["K"]*64 and f["full_lower"]<=f["full"]<=f["full_upper"]
        expected.remove(key)
        reports.append(d)
    assert not expected,expected
    assert len({x["dataset_sha256"] for x in reports})==1
    args.out.mkdir(parents=True,exist_ok=True)
    dump(args.out/"summary.json",{"complete":True,"reports":reports,"proof_accepted":False})
    print("ALL_NINE_EXTENDED_HEAT_WINDOWS_PASS",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest="cmd",required=True)
    s=sub.add_parser("shard")
    s.add_argument("--data",type=Path,required=True)
    s.add_argument("--extension",type=Path,required=True)
    s.add_argument("--index",type=int,choices=range(SHARDS),required=True)
    s.add_argument("--out",type=Path,required=True)
    s=sub.add_parser("merge")
    s.add_argument("--data",type=Path,required=True)
    s.add_argument("--root",type=Path,required=True)
    s.add_argument("--out",type=Path,required=True)
    s=sub.add_parser("worker")
    s.add_argument("--data",type=Path,required=True)
    s.add_argument("--field",choices=FIELDS,required=True)
    s.add_argument("--K",type=int,choices=KS,required=True)
    s.add_argument("--out",type=Path,required=True)
    s=sub.add_parser("aggregate")
    s.add_argument("--root",type=Path,required=True)
    s.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    {"shard":shard,"merge":merge,"worker":worker,"aggregate":aggregate}[a.cmd](a)
