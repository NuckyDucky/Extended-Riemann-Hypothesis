"""Exact rational enclosures for the four preserved transport candidates.

Uses only the Python standard library. No floating point arithmetic is
used in the bounds or feasibility checks. The classification is checked
by enumerating the roots of x^3-x-1 mod each active prime.

This is arithmetic certificate evidence for the restricted active graph,
not a Lean kernel receipt. To apply CylinderTransportDual, lift the
restricted potentials to all indices or use a capacity-restricted dual.

Usage: python certify_transport.py --input DIRECTORY --out DIRECTORY
Input contains optimization-lp-{0,1,2,3}.zip from run 48214774359.
"""
import argparse
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from math import isqrt
from pathlib import Path
import zipfile

D = 10**12
M = 32
COMMIT = "10f2ee81d7a2976954ac38dc0c1beaab609e7a33"
DATA_SHA = "74e2dec1063de2acea51892b0c5c2823c5267c942e9d02c22e48944137d579c1"
WINDOWS = [(128, 512), (512, 1024), (1024, 2048), (1024, 5792)]
HASHES = [
    "103394dcd27847e81020dcce70b4449c4147ee8369e745339ca9e9527515223a",
    "b687abb35aafaef8034ea90a92e2ab7d63ee523e303b80a6034e0802d7692f43",
    "a077b4be6d1ae86c1e4b6f646799bc0c3673a7c46731d5b6d93f5065284af633",
    "60a6794d7885a36e097727cdf1944674532fe3730b47eb4171b825ba86a6c980",
]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def floorf(x):
    return x.numerator // x.denominator

def ceilf(x):
    return -floorf(-x)

def logseries(y):
    # log(y) = 2 sum_{j>=0} t^(2j+1)/(2j+1), t=(y-1)/(y+1).
    # On 1 <= y <= 2, 0 <= t <= 1/3. Bound the omitted positive
    # terms by a geometric series with denominator 2*M+1.
    require(1 <= y <= 2, "log range")
    t = (y-1)/(y+1)
    s = 2*sum((t**(2*j+1)/(2*j+1) for j in range(M)), F(0))
    rem = 2*t**(2*M+1)/((2*M+1)*(1-t*t))
    return s, s+rem

LN2 = logseries(F(2))

@lru_cache(None)
def log_bounds(n):
    k = n.bit_length()-1
    lo, hi = logseries(F(n, 2**k))
    return floorf(D*(k*LN2[0]+lo)), ceilf(D*(k*LN2[1]+hi))

@lru_cache(None)
def invsqrt_bounds(n):
    # k <= D/sqrt(n) < k+1, with integer-only checks.
    k = isqrt(D*D//n)
    require(k*k*n <= D*D < (k+1)**2*n, "inverse square root")
    return k, k+1

def pulse_bounds(a,b,p,q=None):
    l = max(a,p,p if q is None else q)
    h = min(b,2*p,2*p if q is None else 2*q)
    if h <= l:
        return 0,0
    ll,lh = invsqrt_bounds(l)
    hl,hh = invsqrt_bounds(h)
    return max(0,2*(ll-hh)),2*(lh-hl)

def classes(a,b):
    sieve = [True]*b
    sieve[:2] = [False,False]
    for p in range(2,isqrt(b-1)+1):
        if sieve[p]:
            sieve[p*p:b:p] = [False]*len(range(p*p,b,p))
    pos,neg = [],[]
    for p in range(max(2,a//2+1),b):
        if not sieve[p] or p == 23:
            continue
        r = sum((x*x*x-x-1)%p == 0 for x in range(p))
        if r == 0:
            pos.append(p)
        elif r == 3:
            neg.append(p)
        else:
            require(r == 1, "unexpected root count")
    return pos,neg

def certify(i,source):
    a,b = WINDOWS[i]
    with zipfile.ZipFile(source) as z:
        raw = z.read("transport-candidate.json")
        report = json.loads(z.read("report.json"))
    digest = hashlib.sha256(raw).hexdigest()
    require(digest == HASHES[i] == report["files"]["transport-candidate.json"],
            "candidate hash mismatch")
    require(report["worker"] == f"lp-{i}" and report["workflow_commit"] == COMMIT
            and report["dataset_sha256"] == DATA_SHA, "source identity mismatch")
    require(report["result"]["window"]["window_x"] == [a,b], "window mismatch")
    v = json.loads(raw,parse_float=Decimal)
    pos,neg = classes(a,b)
    require(pos == [x["prime"] for x in v["positive"]], "positive classification")
    require(neg == [x["prime"] for x in v["negative"]], "negative classification")
    cap = {p:log_bounds(p) for p in pos}
    cap.update({q:tuple(2*x for x in log_bounds(q)) for q in neg})
    remaining = {p:c[0] for p,c in cap.items()}
    amounts = []
    primal = 0
    for e in v["allocation"]:
        p,q = e["p"],e["q"]
        require(p in pos and q in neg, "invalid primal edge")
        am = min(max(0,floorf(F(e["amount"])*D)),remaining[p],remaining[q])
        remaining[p] -= am
        remaining[q] -= am
        primal += am*pulse_bounds(a,b,p,q)[0]
        if am:
            amounts.append([p,q,am])
    usage = defaultdict(int)
    for p,q,am in amounts:
        require(am >= 0, "negative primal amount")
        usage[p] += am
        usage[q] += am
    require(all(usage[p] <= cap[p][0] for p in cap), "primal capacity")
    f = {x["prime"]:max(0,ceilf(F(x["dual"])*D)) for x in v["positive"]}
    g = {x["prime"]:max(0,ceilf(F(x["dual"])*D)) for x in v["negative"]}
    for p in pos:
        f[p] += max(0,max(pulse_bounds(a,b,p,q)[1]-f[p]-g[q] for q in neg))
    require(all(f[p]+g[q] >= pulse_bounds(a,b,p,q)[1]
                for p in pos for q in neg), "dual edge feasibility")
    dual = sum(cap[p][1]*f[p] for p in pos)+sum(cap[q][1]*g[q] for q in neg)
    grosses = [(sum(cap[p][0]*pulse_bounds(a,b,p)[0] for p in side),
                sum(cap[p][1]*pulse_bounds(a,b,p)[1] for p in side))
                for side in (pos,neg)]
    grosslo = min(x[0] for x in grosses)
    grosshi = min(x[1] for x in grosses)
    require(dual >= primal, "negative duality gap")
    return {
        "window": [a,b], "candidate_sha256": digest,
        "workflow_commit": COMMIT, "dataset_sha256": DATA_SHA,
        "scale": D, "objective_denominator": D**2,
        "primal_overlap_lower": primal, "dual_overlap_upper": dual,
        "gross_lower": grosslo, "gross_upper": grosshi,
        "residual_lower": grosslo-dual, "residual_upper": grosshi-primal,
        "positive_potentials": f, "negative_potentials": g,
        "allocation": amounts, "capacity_bounds": cap,
        "restricted_active_graph": True, "lean_kernel_verified": False,
    }

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--input",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    args = p.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    reports = []
    for i in range(len(WINDOWS)):
        c = certify(i,args.input/f"optimization-lp-{i}.zip")
        (args.out/f"certificate-{i}.json").write_text(
            json.dumps(c,indent=2,sort_keys=True)+"\n",encoding="utf-8")
        reports.append({k:c[k] for k in (
            "window","candidate_sha256","objective_denominator",
            "primal_overlap_lower","dual_overlap_upper","residual_lower","residual_upper")})
        print("RATIONAL_TRANSPORT_CERTIFICATE",i,c["residual_lower"],
              c["residual_upper"],c["objective_denominator"],flush=True)
    (args.out/"certificate-summary.json").write_text(json.dumps({
        "complete": True, "lean_kernel_verified": False, "reports": reports
    },indent=2,sort_keys=True)+"\n",encoding="utf-8")

if __name__ == "__main__":
    main()
