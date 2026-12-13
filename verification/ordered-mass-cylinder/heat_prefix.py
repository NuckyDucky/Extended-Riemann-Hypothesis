"""Signed-prefix Abel and heat-averaged cylinder diagnostics.

All prime-power classes are taken from the authenticated original prime
dataset. The heat shell is a positive average of the original dyadic
shells. Broad heat smoothing is NOT the square-root compact smoothing
of CylinderSmoothingBound; it needs its own Mellin/Landau receiver.
All numerical results are floating point, including the interpolation
and tail envelopes. They are not outward-rounded or Lean certificates.
"""
import argparse
import csv
import json
import math
import os
from pathlib import Path
import numpy as np
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE/"smoothing.py"))
OLD = S["OLD"]
FIELDS = S["FIELDS"]
KS = (8, 12, 13)

def terms(rows, field, cap):
    r, d = FIELDS[field]
    terms = []
    for p, a, b, *_ in rows:
        if p > cap:
            break
        o = S["orders"](field, p, a, b)
        if o is None:
            continue
        f, l = o
        n, k = p, 1
        while n <= cap:
            c = int(k % f == 0) - r*int(k % l == 0)
            if c:
                terms.append((n, p, k, c))
            n *= p
            k += 1
    terms.sort()
    assert len({v[0] for v in terms}) == len(terms)
    t = np.asarray(terms, dtype=np.int64)
    n, p, k, c = t.T
    v = c * np.log(p)
    assert np.all(np.abs(c) <= r)
    return n, k, v, t

def tail(x, N, r):
    # log(N+1+j) <= log(N+1) + j/(N+1).
    # Sum the geometric series and its first moment. This bounds every
    # omitted unramified coefficient, not just the known primes.
    q = math.exp(-1/x)
    d = -math.expm1(-1/x)
    # Avoid silently rounding a very small positive tail down to zero.
    e = math.exp(max(-700., -(N+1)/x))
    return r*e*(math.log(N+1)/d+q/((N+1)*d*d))/math.sqrt(x)

def positive_linear(a, b):
    if a >= 0 and b >= 0:
        return (a+b)/2
    if a <= 0 and b <= 0:
        return 0.
    return max(a,b)**2/(2*abs(a-b))

def sample(n,k,v,A,x,N,r):
    y = n/x
    e = np.exp(-y)
    w = e*(-np.expm1(-y))/math.sqrt(x)
    P = float(v[k==1] @ w[k==1])
    Q = float(v[k==2] @ w[k==2])
    H = float(v @ w)
    G = float(v @ e)/math.sqrt(x)
    parts = A[:-1]*(w[:-1]-w[1:])
    last = A[-1]*w[-1]
    abel = float(parts.sum()+last)
    assert abs(H-abel) <= 1e-8*max(1.,abs(H)), (x,H,abel)
    upper = float(np.maximum(parts,0).sum()+max(last,0))
    assert H <= upper+1e-8
    # Upper bound for the second log-coordinate derivative on a panel
    # starting at a and ending at x is 8 * half_abs(x) / sqrt(a).
    # For each heat term the derivative polynomial is y^2-2y+1/4;
    # its absolute value times exp(-y) is <= 4 exp(-y/2).
    half_abs = float(np.abs(v) @ np.exp(-y/2))
    return (x,P,Q,H,G,upper,tail(x,N,r),half_abs)

def area_panels(data, us):
    result = {k:[] for k in ("prime","full","single_heat","abel_envelope",
          "full_lower","full_upper")}
    certified_negative = 0
    max_error = 0.
    for i in range(len(data)-1):
        a,b = data[i],data[i+1]
        du = us[i+1]-us[i]
        # Linear interpolation on each log panel. Exact-real inequality:
        # interpolation error <= sup |H''| * du^2/8, plus infinite tail.
        error = b[7]/math.sqrt(a[0])*du**2 + b[6]*math.sqrt(b[0]/a[0])
        max_error = max(max_error,error)
        if max(a[3],b[3])+error < 0:
            certified_negative += 1
        for name,j in (("prime",1),("full",3),("single_heat",4),("abel_envelope",5)):
            result[name].append(du*positive_linear(a[j],b[j]))
        result["full_lower"].append(du*positive_linear(a[3]-error,b[3]-error))
        result["full_upper"].append(du*positive_linear(a[3]+error,b[3]+error))
    return {**{k:math.fsum(v) for k,v in result.items()},
        "negative_panels_with_numerical_allowance":certified_negative,
        "max_panel_error":max_error, "panels":len(data)-1}

def worker(args):
    rows,meta = OLD["read_data"](args.data)
    N = meta["limit"]
    r,d = FIELDS[args.field]
    n,k,v,raw = terms(rows,args.field,N)
    A = np.cumsum(v)
    prime = [(int(t),float(z)) for t,z in zip(n[k==1],v[k==1])]
    full = [(int(t),float(z)) for t,z in zip(n,v)]
    args.out.mkdir(parents=True,exist_ok=True)
    reports = []
    for K in KS:
        u0,u1 = K*math.log(2),1.25*K*math.log(2)
        # 256 panels per factor of 2 in cutoff coordinates.
        us = np.linspace(u0,u1,K*64+1)
        xs = np.exp(us)
        a,b = 2**K,2**(1.25*K)
        xs[0],xs[-1] = a,b
        data = [sample(n,k,v,A,float(x),N,r) for x in xs]
        fine = area_panels(data,us)
        coarse = area_panels(data[::4],us[::4])
        sharp_prime = S["sharp_area"](prime,a,b)[0]
        sharp_full = S["sharp_area"](full,a,b)[0]
        f = args.out/f"heat-K{K}.csv"
        with f.open("w",newline="",encoding="utf-8") as stream:
            w = csv.writer(stream)
            w.writerow(["x","prime_heat","square_heat","full_heat","single_heat",
                "signed_abel_upper","tail_upper","absolute_half_heat"])
            w.writerows(data)
        report = {"K":K,"window":[a,b],"delta":.25,
            "sharp_prime_area":sharp_prime,"sharp_full_area":sharp_full,
            "coarse":coarse,"fine":fine,
            "full_heat_min":min(z[3] for z in data),
            "full_heat_max":max(z[3] for z in data),
            "square_heat_min":min(z[2] for z in data),
            "square_heat_max":max(z[2] for z in data),
            "tail_at_right_end":data[-1][6],
            "samples":len(data),"sample_file":f.name}
        reports.append(report)
        print("HEAT_PREFIX_WINDOW",args.field,K,json.dumps(report,allow_nan=False),flush=True)
    S["dump"](args.out/"report.json",{"field":args.field,"degree":r*d,
        "base_degree":d,"relative_degree":r,"dataset_sha256":meta["sha256"],
        "source_pin":meta["source_pin"],"workflow_commit":os.getenv("GITHUB_SHA"),
        "prime_power_terms":len(raw),"reports":reports,"proof_accepted":False,
        "status":"finite floating point; excludes all powers of ramified primes; numerical allowances not outward rounded"})
    print("HEAT_PREFIX_DIAGNOSTICS_PASS",args.field,flush=True)

def aggregate(args):
    reports=[]
    expected=set(FIELDS)
    for p in sorted(args.root.glob("heat-prefix-*/report.json")):
        d=json.loads(p.read_text())
        assert d["field"] in expected
        expected.remove(d["field"])
        assert d["dataset_sha256"]==OLD["SHA"] and d["source_pin"]==OLD["SOURCE"]
        assert d["workflow_commit"]==os.getenv("GITHUB_SHA")
        assert d["proof_accepted"] is False
        assert [r["K"] for r in d["reports"]]==list(KS)
        for r in d["reports"]:
            f=r["fine"]
            assert f["full_lower"] <= f["full"] <= f["full_upper"]
            assert f["panels"]==r["K"]*64
        reports.append(d)
    assert not expected,expected
    args.out.mkdir(parents=True,exist_ok=True)
    S["dump"](args.out/"summary.json",{"reports":reports,
        "complete":True,"proof_accepted":False})
    print("ALL_NINE_HEAT_PREFIX_WINDOWS_PASS",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    s=p.add_subparsers(dest="cmd",required=True)
    w=s.add_parser("worker")
    w.add_argument("--field",choices=FIELDS,required=True)
    w.add_argument("--data",type=Path,required=True)
    w.add_argument("--out",type=Path,required=True)
    a=s.add_parser("aggregate")
    a.add_argument("--root",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    (worker if args.cmd=="worker" else aggregate)(args)
