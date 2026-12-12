"""Finite, floating-point diagnostics; not Lean certificates or asymptotic proof."""
import argparse
from collections import defaultdict
import hashlib
import json
import math
import os
from pathlib import Path
import random
import runpy

HERE=Path(__file__).resolve().parent
OLD=runpy.run_path(str(HERE/"run.py"))
EXPECTED={f"{kind}-{i}" for kind in ("original","wide","lp") for i in range(4)}

def dump(p,d):
    p.write_text(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+"\n",encoding="utf-8")

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def penalty(c,l,h,s):
    return min(c,max(0.,l-s,s-h))

def loss(cells,s):
    return math.fsum(w*penalty(c,l,h,s) for c,l,h,w in cells)

def sweep(cells):
    """Piecewise-linear sweep; only evaluate 0 and crossing endpoints for minima."""
    delta=defaultdict(list)
    delta[0.].append(0.)
    candidates={0.}
    for c,l,h,w in cells:
        assert c>=0 and l<=h and w>=0
        candidates.update((l,h))
        delta[l-c].append(-w); delta[l].append(w)
        delta[h].append(w); delta[h+c].append(-w)
    base=math.fsum(c*w for c,l,h,w in cells)
    value=base; slope=0.; prev=min(delta)
    best=(math.inf,0.)
    for x,ds in sorted(delta.items()):
        value+=slope*(x-prev)
        if x in candidates and value<best[0]:
            best=(value,x)
        slope=math.fsum((slope,math.fsum(ds)))
        prev=x
    tol=2e-7*max(1.,base)
    assert abs(value-base)<=tol,(value,base)
    assert abs(slope)<=2e-8*max(1.,math.fsum(w for c,l,h,w in cells))
    check=loss(cells,best[1])
    assert abs(check-best[0])<=tol,(best,check,base)
    return best[1],check,len(candidates)

def selftest():
    rng=random.Random(19023)
    for _ in range(100):
        cells=[]
        for _ in range(rng.randrange(0,25)):
            l=rng.randrange(-20,20);h=l+rng.randrange(0,15)
            cells.append((rng.randrange(0,15),l,h,rng.random()))
        s,f,n=sweep(cells)
        brute=min(loss(cells,z) for z in ({0.}|{x for _,l,h,_ in cells for x in (l,h)}))
        assert abs(f-brute)<=1e-9,(s,f,brute,n)
    assert abs(sweep([(3.,0.,1.,4.),(3.,4.,5.,1.)])[1]-3.)<1e-9

def cells_from_segments(segs):
    cells=[]
    for x,y,c,d,g,h,w in segs:
        cap=max(0.,min(d-c,h-g))
        l,h2=sorted((c-g,d-h))
        cells.append((cap,l,h2,w))
    return cells

def count_excursions(rows,a,b):
    F=low=high=rise=drop=0
    for p,r,*_ in rows:
        if p>=b:break
        if 2*p<a or r<0:continue
        F+=1-r
        rise=max(rise,F-low)
        drop=max(drop,high-F)
        low=min(low,F);high=max(high,F)
    return rise,drop

def window(rows,a,b):
    segs=OLD["segs"](rows,a,b,0)
    cells=cells_from_segments(segs)
    alpha=max(l for _,l,_,_ in cells)
    beta=min(h for _,_,h,_ in cells)
    center=(alpha+beta)/2
    radius=max(0.,alpha-beta)/2
    opt,optimal_loss,num=sweep(cells)
    shifts={"zero":0.,"weighted_endpoint_median":OLD["median"](segs),
            "minimax":center,"integrated_optimum":opt}
    comparisons={}
    for name,s in shifts.items():
        r=OLD["evaluate"](segs,s)
        d=loss(cells,s)
        tol=2e-7*max(1.,r["gross_positive"],r["gross_negative"])
        assert abs(r["residual"]-r["actual_smaller_area"]-d)<=tol
        assert optimal_loss<=d+tol
        comparisons[name]={**r,"matching_loss":d}
    rise,drop=count_excursions(rows,a,b)
    ev=4*min(rise,drop)*(math.log(a)+2)/math.sqrt(a)
    radius_bound=2*radius*(1/math.sqrt(a)-1/math.sqrt(b))
    assert comparisons["minimax"]["matching_loss"]<=radius_bound+1e-7*max(1.,radius_bound)
    assert comparisons["zero"]["actual_smaller_area"]<=ev+1e-7*max(1.,ev)
    return {"window_x":[a,b],"window_log":[math.log(a),math.log(b)],
            "segments":len(segs),"endpoint_candidates":num,"crossing_radius":radius,
            "minimax_matching_loss_bound":radius_bound,"historical_count_rise":rise,
            "historical_count_drop":drop,"historical_area_bound":ev,
            "comparisons":comparisons,
            "coordinate_note":"window-local shift; translate both prefix origins consistently",
            "proof_accepted":False}

def lp(rows,a,b,out):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    pos=[(p,math.log(p)) for p,r,*_ in rows if r==0 and p<b and 2*p>a]
    neg=[(p,2*math.log(p)) for p,r,*_ in rows if r==3 and p<b and 2*p>a]
    edges=[]
    for i,(p,_) in enumerate(pos):
        for j,(q,_) in enumerate(neg):
            v=OLD["pulse"](max(p,q),min(2*p,2*q),a,b)
            if v>0:edges.append((i,j,v))
    assert len(edges)<=250000,"LP size cap"
    win=window(rows,a,b)
    gross=min(win["comparisons"]["zero"]["gross_positive"],win["comparisons"]["zero"]["gross_negative"])
    if not edges:
        return {"window":win,"lp":{"edges":0,"overlap":0.,"residual":gross}}
    caps=np.array([w for _,w in pos+neg],dtype=float)
    vals=np.array([v for _,_,v in edges],dtype=float)
    ridx=np.array([i for i,j,v in edges]+[len(pos)+j for i,j,v in edges])
    cidx=np.tile(np.arange(len(edges)),2)
    mat=coo_matrix((np.ones(len(ridx)),(ridx,cidx)),shape=(len(caps),len(edges))).tocsc()
    res=linprog(-vals,A_ub=mat,b_ub=caps,bounds=(0,None),method="highs",
                options={"primal_feasibility_tolerance":1e-8,"dual_feasibility_tolerance":1e-8})
    assert res.success,res.message
    x=np.maximum(0.,res.x)
    usage=mat@x
    # Scale the primal downward when a solver tolerance slightly exceeds a cap.
    # This is only a floating-point repair, not an exact certificate.
    factor=min(1.,min((float(c)/float(u) for c,u in zip(caps,usage) if u>0),default=1.))
    x*=factor
    y=np.maximum(0.,-res.ineqlin.marginals)
    violation=max(0.,max(float(v-y[i]-y[len(pos)+j]) for i,j,v in edges))
    y[:len(pos)]+=violation
    primal=float(vals@x); dual=float(caps@y)
    scale=max(1.,gross,primal)
    tol=1e-6*scale
    assert float(np.max(mat@x-caps))<=tol
    assert max(float(v-y[i]-y[len(pos)+j]) for i,j,v in edges)<=tol
    assert primal<=dual+tol and dual-primal<=tol,(primal,dual)
    fixed=win["comparisons"]["integrated_optimum"]["residual"]
    assert gross-primal<=fixed+tol,(gross-primal,fixed)
    area=win["comparisons"]["zero"]["actual_smaller_area"]
    assert area<=gross-primal+tol,(area,gross-primal)
    dump(out/"transport-candidate.json",{
        "qualification":"floating-point primal and dual candidates; zero-capacity vertices and exact interval certification not included",
        "positive":[{"prime":p,"capacity":w,"dual":float(y[i])} for i,(p,w) in enumerate(pos)],
        "negative":[{"prime":p,"capacity":w,"dual":float(y[len(pos)+j])} for j,(p,w) in enumerate(neg)],
        "allocation":[{"p":pos[i][0],"q":neg[j][0],"amount":float(z),"pulse":v}
                      for (i,j,v),z in zip(edges,x) if z>0],
        "primal_overlap":primal,"dual_overlap_upper_candidate":dual})
    return {"window":win,"lp":{"positive_vertices":len(pos),"negative_vertices":len(neg),
          "edges":len(edges),"primal_overlap":primal,"dual_overlap_upper_candidate":dual,
          "numerical_duality_gap":dual-primal,"residual_upper_candidate":gross-primal,
          "residual_lower_candidate":gross-dual,"actual_area":area,
          "fixed_shift_residual":fixed,"additional_gain_from_unrestricted_allocation":fixed-(gross-primal),
          "proof_accepted":False}}

def worker(args):
    selftest()
    rows,meta=OLD["read_data"](args.data)
    out=args.out;out.mkdir(parents=True,exist_ok=True)
    i=args.index
    if args.kind=="original": result=window(rows,*OLD["old_window"](i))
    elif args.kind=="wide":
        a,b=[(2**15,2**18),(2**16,2**19),(2**17,2**20),(2**18,2**21)][i]
        result=window(rows,a,b)
    elif args.kind=="lp":
        a,b=[(128,512),(512,1024),(1024,2048),(1024,5792)][i]
        result=lp(rows,a,b,out)
    else: raise ValueError(args.kind)
    dump(out/"report.json",{"worker":f"{args.kind}-{i}","dataset_sha256":meta["sha256"],
        "workflow_commit":os.environ.get("GITHUB_SHA"),"finite_numerical_evidence_only":True,
        "proof_accepted":False,"result":result,
        "files":{p.name:sha(p) for p in out.iterdir() if p.is_file() and p.name!="report.json"}})
    print("OPTIMIZATION_WORKER_COMPLETE",args.kind,i,flush=True)

def aggregate(root,out):
    reports={}; errors={}
    for p in sorted(root.rglob("report.json")):
        try:
            r=json.loads(p.read_text())
            name=r["worker"]
            assert name in EXPECTED and name not in reports
            assert r["dataset_sha256"]==OLD["SHA"]
            assert r["proof_accepted"] is False
            for fn,h in r["files"].items():assert sha(p.parent/fn)==h
            reports[name]=r
        except Exception as exc: errors[str(p)]=str(exc)
    missing=sorted(EXPECTED-reports.keys())
    complete=not missing and not errors
    out.mkdir(parents=True,exist_ok=True)
    dump(out/"summary.json",{"complete":complete,"missing":missing,"errors":errors,
        "proof_accepted":False,"reports":reports})
    print("OPTIMIZATION_AGGREGATE",len(reports),"/",len(EXPECTED),flush=True)
    assert complete

if __name__=="__main__":
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest="command",required=True)
    w=sub.add_parser("worker")
    w.add_argument("--data",type=Path,required=True)
    w.add_argument("--out",type=Path,required=True)
    w.add_argument("--kind",choices=("original","wide","lp"),required=True)
    w.add_argument("--index",type=int,choices=range(4),required=True)
    a=sub.add_parser("aggregate")
    a.add_argument("--root",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    if args.command=="worker":worker(args)
    else:aggregate(args.root,args.out)
