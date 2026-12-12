#!/usr/bin/env python3
"""Finite exploration of the original corner interaction, before summation.

Reproduce PrimeHornFrobenius.cubicMove and slotsBefore. Per-prime marks
are exact integers. Weighted log-window sums are floating point and are
not Lean proofs, interval certificates, or asymptotic conclusions.
"""
import argparse
import csv
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

MARKS = [(0, 1, -1, 0), (0, 0, 1, 1), (0, -1, 0, -1)]
PERM = {"fixed": (0, 1, 2), "turn": (1, 2, 0),
        "reverseTurn": (2, 0, 1), "swap": (0, 2, 1),
        "ramified": (0, 1, 2)}
COEFF = {"fixed": -2, "turn": 1, "reverseTurn": 1,
         "swap": 0, "ramified": 0}
DIRECTION = {"fixed": 0, "turn": 1, "reverseTurn": -1,
             "swap": 0, "ramified": 0}


def primes_through(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b"\x00" * ((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]


def cubic_move(p):
    if p == 23:
        return "ramified"
    roots = sum((x*x*x-x-1)%p == 0 for x in range(p))
    if roots == 3:
        return "fixed"
    if roots != 0:
        assert roots == 1, (p, roots)
        return "swap"
    # T_m is the first coordinate after m shifts of the original recurrence.
    a,b,c = 3%p,0,2%p
    tp2 = None
    for n in range(1,2*p+2):
        a,b,c = b,c,(a+b)%p
        if n == p+2:
            tp2 = a
    discrim = (a-tp2)%p
    small = next((x for x in range(p) if (x*x+23)%p == 0),0)
    return "turn" if discrim == small else "reverseTurn"


def mul(q,r):
    w,x,y,z = q
    v,a,b,c = r
    return (w*v-x*a-y*b-z*c, w*a+x*v+y*c-z*b,
            w*b-x*c+y*v+z*a, w*c+x*b-y*a+z*v)


def corner_terms(kind, slots):
    if kind == "ramified":
        return [(0,0,0,0)]*3
    return [mul(MARKS[PERM[kind][s]], MARKS[s]) for s in slots]


def sumq(rows):
    return tuple(map(sum,zip(*rows)))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=8192)
    p.add_argument("--out",type=Path,required=True)
    a = p.parse_args()
    assert 853 <= a.limit <= 65536
    a.out.mkdir(parents=True,exist_ok=True)
    slots = (0,1,2)
    counts = Counter()
    records = {}
    events = defaultdict(list)
    for p in primes_through(a.limit):
        kind = cubic_move(p)
        terms = corner_terms(kind,slots)
        total = sumq(terms)
        d = DIRECTION[kind]
        assert total == (3*COEFF[kind],3*d,3*d,-3*d), (p,kind,terms)
        records[p] = {"kind":kind,"incomingSlots":slots,"terms":terms,"sum":total}
        counts[kind] += 1
        events[p].append((p,1,terms))
        if 2*p <= a.limit:
            events[2*p].append((p,-1,terms))
        slots = tuple(PERM[kind][s] for s in slots)
    assert records[827]["incomingSlots"] == (1,0,2)
    assert records[839]["incomingSlots"] == (2,0,1)
    assert records[829]["kind"] == "fixed"
    assert records[827]["sum"] == records[839]["sum"] == (0,0,0,0)
    assert records[827]["terms"] == list(reversed(records[839]["terms"]))
    (a.out/"prime-terms.json").write_text(json.dumps(records,indent=2)+"\n")
    rolling = [[0.0]*4 for _ in range(3)]
    snapshots = {}
    max_contrast = 0.0
    swap_contrast = [0.0]*3
    max_normalized_contrast = 0.0
    max_swap_reconstruction_error = 0.0
    pairs = [(0,1),(0,2),(1,2)]
    with (a.out/"windows.csv").open("w",newline="") as f:
        wr = csv.writer(f)
        wr.writerow(["m","strict_cutoff","scalar_score","direction",
                     *[label+coord for label in "ABC" for coord in ("_re","_i","_j","_k")],
                     "AB_j","AC_j","BC_j","cube_comm_j","cube_comm_k",
                     "square_comm_j","square_comm_k"])
        for m in range(1,a.limit+1):
            for p,sign,terms in events[m]:
                weight = sign*math.log(p)
                if records[p]["kind"] == "swap":
                    for k,(i,j) in enumerate(pairs):
                        swap_contrast[k] += weight*(terms[i][2]-terms[j][2])
                else:
                    assert terms[0] == terms[1] == terms[2], (p,terms)
                for i,q in enumerate(terms):
                    for j,v in enumerate(q):
                        rolling[i][j] += weight*v
            total = [v/3 for v in sumq(rolling)]
            w,x,y,z = total
            assert abs(x-y) < 1e-8 and abs(x+z) < 1e-8
            contrasts = [rolling[i][2]-rolling[j][2] for i,j in [(0,1),(0,2),(1,2)]]
            max_contrast = max(max_contrast,*(abs(v) for v in contrasts))
            max_normalized_contrast = max(max_normalized_contrast,*(abs(v)/math.sqrt(m+1) for v in contrasts))
            error = max(abs(a-b) for a,b in zip(contrasts,swap_contrast))
            max_swap_reconstruction_error = max(max_swap_reconstruction_error,error)
            assert error < 1e-7, (m,error)
            wr.writerow([m,m+1,w,x,*[v for row in rolling for v in row],
                         *contrasts,z,-y,math.sqrt(2)*z,-math.sqrt(2)*y])
            if m in (826,827,828,829,838,839,852):
                snapshots[m] = {"scalar":w,"direction":x,
                                "corners":[q.copy() for q in rolling],
                                "contrasts":contrasts}
    left,right = snapshots[828],snapshots[829]
    assert left["scalar"] > 0 > right["scalar"]
    assert abs(left["direction"]-right["direction"]) < 1e-9
    assert abs((right["scalar"]-left["scalar"])+2*math.log(829)) < 1e-9
    report = {"scope":"finite exact integer marks; floating-point logarithmic windows",
              "limit":a.limit,"primeCount":len(records),"moveCounts":counts,
              "swap827":records[827],"split829":records[829],
              "swap839":records[839],"windows":snapshots,
              "maxAbsCornerJContrast":max_contrast,
              "maxNormalizedCornerJContrast":max_normalized_contrast,
              "maxSwapOnlyReconstructionError":max_swap_reconstruction_error}
    (a.out/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
