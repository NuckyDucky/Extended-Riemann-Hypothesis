"""Finite cylinder smoothing diagnostics, not a Lean or asymptotic certificate.

Reuse the authenticated exact prime data. The three fields are the -23 S3
splitting field, its compositum with Q(zeta_12), and the compositum of the
-23 and -31 S3 splitting fields and Q(zeta_12). The distinct quadratic
subfields give disjoint S3 extensions; their joint abelianization supplies
the base field. All ramified primes are omitted from both readings.
"""
import argparse
import bisect
import hashlib
import json
import math
import os
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
OLD = runpy.run_path(str(HERE / "run.py"))
FIELDS = {
    "sextic": (3, 2),
    "cyclotomic": (3, 8),
    "joint": (9, 16),
}
WINDOWS = [(2**k, 2**(5*k//4)) for k in (8, 12, 16)]

def dump(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False)+"\n",
                    encoding="utf-8")

def orders(field, p, a, b):
    if a < 0 or (field != "sextic" and p in (2, 3)) or (field == "joint" and b < 0):
        return None
    order = {0: 3, 1: 2, 3: 1}
    f, l = (2 if a == 1 else 1), order[a]
    if field != "sextic":
        c = 1 if p % 12 == 1 else 2
        f, l = math.lcm(f, c), math.lcm(l, c)
    if field == "joint":
        f, l = math.lcm(f, 2 if b == 1 else 1), math.lcm(l, order[b])
    assert l % f == 0
    return f, l

def coefficients(rows, field, cap):
    r, _ = FIELDS[field]
    prime, higher = [], []
    for p, a, b, *_ in rows:
        if p > cap:
            break
        o = orders(field, p, a, b)
        if o is None:
            continue
        f, l = o
        logp = math.log(p)
        c = int(f == 1) - r * int(l == 1)
        if c:
            prime.append((p, c*logp))
        n, k = p*p, 2
        while n <= cap:
            c = int(k % f == 0) - r * int(k % l == 0)
            if c:
                higher.append((n, c*logp))
            n *= p
            k += 1
    higher.sort()
    return prime, higher

def pulse(a, b):
    # Integral of x^(-3/2) dx, stable when adjacent.
    return 2*(b-a)/(math.sqrt(a)*math.sqrt(b)*(math.sqrt(a)+math.sqrt(b)))

def sharp_area(events, a, b):
    # [x/2,x) has its changes at p and 2p; individual endpoints have measure zero.
    changes = {a: [], b: []}
    for p, v in events:
        if p >= b:
            break
        if 2*p <= a:
            continue
        changes.setdefault(max(a,p), []).append(v)
        changes.setdefault(min(b,2*p), []).append(-v)
    points = sorted(changes)
    running = 0.
    pos, neg = [], []
    for x, y in zip(points, points[1:]):
        running = math.fsum((running, math.fsum(changes[x])))
        w = pulse(x,y)
        pos.append(w*max(0.,running))
        neg.append(w*max(0.,-running))
    running = math.fsum((running, math.fsum(changes[b])))
    assert abs(running) < 1e-7*max(1.,len(events))
    return math.fsum(pos), math.fsum(neg), len(points)-1

def step(t):
    if t <= 0: return 0.
    if t >= 1: return 1.
    a,b = math.exp(-1/t), math.exp(-1/(1-t))
    return a/(a+b)

def factors(p,x):
    h=math.sqrt(x)
    return step(.5+(p-x/2)/(2*h)),step(.5+(x-p)/(2*h))

class Prefix:
    def __init__(self,events):
        self.p=[p for p,_ in events]
        self.v=[v for _,v in events]
        self.s=[0.]
        for v in self.v:
            self.s.append(self.s[-1]+v)

    def panel(self,a,b):
        """Lower/upper/midpoint score. The lower-edge factor decreases
        with x, the upper-edge factor increases. Products are bounded
        using opposite panel endpoints. Only boundary indices need weights.
        """
        pa,pb=math.sqrt(a),math.sqrt(b)
        i=bisect.bisect_left(self.p,a/2-pa)
        j=bisect.bisect_right(self.p,b+pb)
        u=bisect.bisect_left(self.p,b/2+pb,i,j)
        v=bisect.bisect_right(self.p,a-pa,u,j)
        core=self.s[v]-self.s[u]
        lo,hi,mid=core,core,core
        x=(a+b)/2
        for k in range(i,u):
            p,c=self.p[k],self.v[k]
            la,ua=factors(p,a);lb,ub=factors(p,b)
            t0,t1=lb*ua,la*ub
            lm,um=factors(p,x)
            lo+=min(c*t0,c*t1);hi+=max(c*t0,c*t1);mid+=c*lm*um
        for k in range(v,j):
            p,c=self.p[k],self.v[k]
            la,ua=factors(p,a);lb,ub=factors(p,b)
            t0,t1=lb*ua,la*ub
            lm,um=factors(p,x)
            lo+=min(c*t0,c*t1);hi+=max(c*t0,c*t1);mid+=c*lm*um
        assert lo <= mid+1e-7 and mid <= hi+1e-7
        return lo,hi,mid

def smooth_area(prime,higher,a,b,mesh):
    p,q=Prefix(prime),Prefix(higher)
    # Panels are subdivisions in x; integrate the x^-3/2 weight exactly.
    accum={k:[] for k in ("prime_lower","prime_upper","prime_midpoint",
                           "full_lower","full_upper","full_midpoint",
                           "higher_abs_upper")}
    panels=0
    x=float(a)
    while x<b:
        y=min(b,x+math.sqrt(x)/mesh)
        l,u,m=p.panel(x,y)
        L,U,M=q.panel(x,y)
        w=pulse(x,y)
        for k,val in (("prime_lower",l),("prime_upper",u),("prime_midpoint",m),
                      ("full_lower",l+L),("full_upper",u+U),("full_midpoint",m+M),
                      ("higher_abs_upper",max(abs(L),abs(U)))):
            accum[k].append(w*max(0.,val))
        panels+=1
        x=y
    return {**{k:math.fsum(v) for k,v in accum.items()}, "panels":panels, "mesh":mesh}

def selftest():
    events=[(3,2.),(5,-1.),(7,3.),(11,-4.)]
    p=Prefix(events)
    for a,b in ((16.,16.2),(20.,20.2),(25.,26.)):
        lo,hi,mid=p.panel(a,b)
        for i in range(11):
            x=a+(b-a)*i/10
            z=math.fsum(c*math.prod(factors(n,x)) for n,c in events)
            assert lo-1e-10<=z<=hi+1e-10
        assert abs(mid-math.fsum(c*math.prod(factors(n,(a+b)/2)) for n,c in events))<1e-10
    assert abs(pulse(16,64)-.25)<1e-14
    print("SMOOTH_PANEL_SELFTEST_PASS",flush=True)

def worker(args):
    selftest()
    rows,meta=OLD["read_data"](args.data)
    a,b=WINDOWS[args.index]
    cap=math.ceil(b+math.sqrt(b))
    assert cap<=meta["limit"]
    r,d=FIELDS[args.field]
    prime,higher=coefficients(rows,args.field,cap)
    pos,neg,cells=sharp_area(prime,a,b)
    fullpos,fullneg,_=sharp_area(sorted(prime+higher),a,b)
    # Refine twice on the same deterministic mesh rule, retaining the
    # interval widths so loose quadrature is not mistaken for cancellation.
    results=[smooth_area(prime,higher,a,b,j) for j in (8,32)]
    # For the compact transition, the at-most 4*sqrt(x)+4 integer
    # positions and |coefficient| <= r give this integrated envelope.
    boundary=4*r*(1+1/math.sqrt(a))*math.log(2*b)*math.log(b/a)
    for s in results:
        assert pos<=s["prime_upper"]+boundary+1e-7
        assert s["prime_lower"]<=pos+boundary+1e-7
        assert s["full_lower"]<=s["prime_upper"]+s["higher_abs_upper"]+1e-7
        assert s["prime_lower"]<=s["full_upper"]+s["higher_abs_upper"]+1e-7
    args.out.mkdir(parents=True,exist_ok=True)
    report={"field":args.field,"index":args.index,"degree":r*d,"base_degree":d,
      "relative_degree":r,"window":[a,b],"delta":.25,
      "dataset_sha256":meta["sha256"],"source_pin":meta["source_pin"],
      "workflow_commit":os.environ.get("GITHUB_SHA"),"prime_terms":len(prime),
      "higher_prime_power_terms":len(higher),"sharp_positive_area":pos,
      "sharp_negative_area":neg,"sharp_full_positive_area":fullpos,
      "sharp_full_negative_area":fullneg,"event_cells":cells,
      "smooth_panels":results,"theoretical_integrated_boundary_envelope":boundary,
      "normalization":"relative coefficients divided by base degree; x^(-3/2) dx",
      "status":"finite floating-point diagnostics; panel inequalities exact in real arithmetic; not outward-rounded",
      "proof_accepted":False}
    dump(args.out/"report.json",report)
    print("SMOOTHING_DIAGNOSTICS_PASS",args.field,args.index,json.dumps(report),flush=True)

def aggregate(args):
    reports=[]
    expected={(f,i) for f in FIELDS for i in range(len(WINDOWS))}
    for p in sorted(args.root.glob("smooth-*/report.json")):
        d=json.loads(p.read_text())
        key=(d["field"],d["index"])
        assert key in expected and d["window"]==list(WINDOWS[key[1]])
        assert d["dataset_sha256"]==OLD["SHA"] and d["source_pin"]==OLD["SOURCE"]
        assert d["workflow_commit"]==os.environ.get("GITHUB_SHA")
        assert d["proof_accepted"] is False and len(d["smooth_panels"])==2
        expected.remove(key)
        reports.append(d)
    assert not expected,sorted(expected)
    args.out.mkdir(parents=True,exist_ok=True)
    dump(args.out/"summary.json",{"reports":reports,"complete":True,"proof_accepted":False})
    print("ALL_NINE_SMOOTHING_REPORTS_PASS",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    s=p.add_subparsers(dest="cmd",required=True)
    w=s.add_parser("worker")
    w.add_argument("--field",choices=FIELDS,required=True)
    w.add_argument("--index",type=int,choices=range(len(WINDOWS)),required=True)
    w.add_argument("--data",type=Path,required=True)
    w.add_argument("--out",type=Path,required=True)
    a=s.add_parser("aggregate")
    a.add_argument("--root",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    (worker if args.cmd=="worker" else aggregate)(args)
