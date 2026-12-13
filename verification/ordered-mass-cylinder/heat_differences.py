"""Compare fixed higher-order dyadic heat differences on the authenticated
two-cubic prime-power stream.

A fixed order m has Mellin factor Gamma(s)*(1-2**(-s))**m. Higher
differences need not have nonnegative kernel weights. No cofinal claim,
formal proof acceptance, or outward-rounded interval arithmetic is made.
"""
import argparse
import csv
import gzip
import json
import math
import os
from pathlib import Path
import runpy
import numpy as np

HERE=Path(__file__).resolve().parent
E=runpy.run_path(str(HERE/"extended_heat.py"))
H=runpy.run_path(str(HERE/"heat_prefix.py"))
FIELDS=E["FIELDS"]
KS=(14,15,16)
ORDERS=(1,2,3,4)
DATA_COMMIT="da6daf280190beb4cbff21584219134582092765"
LEAN_CHECKPOINT="3acfa109fc66a8c826b0a0a0508dc13d4a11be62"

def read(args):
    m=json.loads((args.data/"dataset.json").read_text())
    p=args.data/"primes.csv.gz"
    assert m["limit"]==E["LIMIT"] and m["sha256"]==E["sha"](p)
    assert m["source_checkpoint"]==E["PIN"]
    assert m["workflow_commit"]==DATA_COMMIT
    assert m["base_sha256"]==E["OLD"]["SHA"]
    with gzip.open(p,"rt",newline="",encoding="ascii") as f:
        reader=csv.reader(f)
        assert next(reader)==["p","roots_m23","roots_m31","roots_m283"]
        rows=[tuple(map(int,row)) for row in reader]
    assert len(rows)==m["primes"]==1077871
    return rows,m

def worker(args):
    rows,meta=read(args)
    K=args.K
    r,d=E["S"]["FIELDS"][args.field]
    a,b=2**K,2**(1.25*K)
    cap=min(E["LIMIT"],math.ceil(40*b))
    n,k,v,raw=H["terms"](rows,args.field,cap)
    del rows,raw
    A=np.cumsum(v)
    us=np.linspace(K*math.log(2),1.25*K*math.log(2),K*64+1)
    xs=np.exp(us)
    xs[0],xs[-1]=a,b
    data=[]
    for i,x in enumerate(xs):
        x=float(x)
        y=n/x
        e=np.exp(-y)
        waves=[e]
        for _ in ORDERS:
            waves.append(waves[-1]**2)
        half_abs=float(np.abs(v)@np.exp(-y/2))
        vals=[]
        for m in ORDERS:
            waves=[a-b for a,b in zip(waves,waves[1:])]
            w=waves[0]/math.sqrt(x)
            full=float(v@w)
            prime=float(v[k==1]@w[k==1])
            square=float(v[k==2]@w[k==2])
            # Same signed-prefix identity, now for the fixed difference.
            parts=A[:-1]*(w[:-1]-w[1:])
            last=A[-1]*w[-1]
            assert abs(float(parts.sum()+last)-full)<1e-7*max(1.,abs(full))
            upper=float(np.maximum(parts,0).sum()+max(last,0))
            assert full<=upper+1e-7
            vals.append((full,prime,square,upper))
        if i in (0,len(xs)//2,len(xs)-1):
            # Independent direct binomial evaluation, no recursive differencing.
            for m,z in zip(ORDERS,vals):
                direct=math.fsum((-1)**j*math.comb(m,j)*float(v@np.exp(-(2**j)*y))
                    for j in range(m+1))/math.sqrt(x)
                assert abs(direct-z[0])<1e-7*max(1.,abs(z[0]))
        data.append((x,half_abs,H["tail"](x,cap,r),vals))
        if i%256==0: print("DIFFERENCE_PROGRESS",args.field,K,i,len(xs),flush=True)
    args.out.mkdir(parents=True,exist_ok=True)
    reports=[]
    for j,m in enumerate(ORDERS):
        lower=[];upper=[];area=[];signed=[];envelope=[];negative=0
        for i,(p,q) in enumerate(zip(data,data[1:])):
            du=float(us[i+1]-us[i])
            # D^2 of each normalized exponential has the polynomial
            # y^2-2*y+1/4; |poly(y)|e^-y <= 4e^(-y/2).
            # Sum binomial absolute weights before the interpolation estimate.
            err=(2**(m-1))*q[1]/math.sqrt(p[0])*du**2
            err+=(2**m)*q[2]*math.sqrt(q[0]/p[0])
            l,rr=p[3][j][0],q[3][j][0]
            area.append(du*H["positive_linear"](l,rr))
            lower.append(du*H["positive_linear"](l-err,rr-err))
            upper.append(du*H["positive_linear"](l+err,rr+err))
            signed.append(du*(l+rr)/2)
            envelope.append(du*H["positive_linear"](p[3][j][3],q[3][j][3]))
            if max(l,rr)+err<0: negative+=1
        row={"order":m,"positive_area":math.fsum(area),
            "lower":math.fsum(lower),"upper":math.fsum(upper),
            "signed_area":math.fsum(signed),"abel_envelope":math.fsum(envelope),
            "negative_panels_with_allowance":negative,
            "panels":len(data)-1,
            "minimum":min(z[3][j][0] for z in data),
            "maximum":max(z[3][j][0] for z in data)}
        assert row["lower"]<=row["positive_area"]<=row["upper"]
        reports.append(row)
        print("FIXED_HEAT_DIFFERENCE_RESULT",args.field,K,json.dumps(row),flush=True)
    with (args.out/"samples.csv").open("w",newline="") as f:
        w=csv.writer(f)
        w.writerow(["x","order","full","prime","square","abel_upper"])
        for x,_,_,vals in data:
            for m,z in zip(ORDERS,vals): w.writerow([x,m,*z])
    E["dump"](args.out/"report.json",{"field":args.field,"degree":r*d,
        "K":K,"window":[a,b],"delta":.25,"fixed_cutoff":cap,
        "dataset_sha256":meta["sha256"],"dataset_commit":DATA_COMMIT,
        "lean_checkpoint":LEAN_CHECKPOINT,"workflow_commit":os.environ.get("GITHUB_SHA"),
        "reports":reports,"proof_accepted":False,
        "status":"unramified arithmetic only; finite floating-point estimates; fixed orders"})
    print("FIXED_HEAT_DIFFERENCES_PASS",args.field,K,flush=True)

def aggregate(args):
    expected={(f,k) for f in FIELDS for k in KS}
    reports=[]
    for p in sorted(args.root.glob("fixed-heat-*/report.json")):
        d=json.loads(p.read_text())
        key=(d["field"],d["K"])
        assert key in expected and d["dataset_commit"]==DATA_COMMIT
        assert d["lean_checkpoint"]==LEAN_CHECKPOINT
        assert d["workflow_commit"]==os.environ.get("GITHUB_SHA")
        assert d["proof_accepted"] is False
        assert [r["order"] for r in d["reports"]]==list(ORDERS)
        for r in d["reports"]:
            assert r["lower"]<=r["positive_area"]<=r["upper"]
            assert r["panels"]==d["K"]*64
        expected.remove(key);reports.append(d)
    assert not expected,expected
    assert len({d["dataset_sha256"] for d in reports})==1
    args.out.mkdir(parents=True,exist_ok=True)
    E["dump"](args.out/"summary.json",{"complete":True,"reports":reports,
        "proof_accepted":False})
    print("ALL_36_FIXED_HEAT_DIFFERENCES_PASS",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    s=p.add_subparsers(dest="cmd",required=True)
    w=s.add_parser("worker")
    w.add_argument("--field",choices=FIELDS,required=True)
    w.add_argument("--K",choices=KS,type=int,required=True)
    w.add_argument("--data",type=Path,required=True)
    w.add_argument("--out",type=Path,required=True)
    a=s.add_parser("aggregate")
    a.add_argument("--root",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    (worker if args.cmd=="worker" else aggregate)(args)
