"""Compare consecutive all-roots-fixed markers with a dual Green edge reading."""
import argparse
from array import array
from bisect import bisect_right
import json
from math import sqrt
from pathlib import Path

from check_late_cylinder import (DISC, FINE, SCALE, SCAN_STARTS, SCAN_WIDTH, Motion,
                                 ceil_div, fine_reciprocal_sqrt_bounds, put_json, read_scan)

HERE = Path(__file__).resolve().parent


def apply_move(slots, action):
    return tuple(((s+1)%3 if action=="+" else (s-1)%3 if action=="-" else
                  (-s)%3 if action=="s" else s) for s in slots)


def routes(marks, full):
    swap = (0,2,1)
    end = apply_move(marks[-1][2],marks[-1][1])
    slots = tuple(swap[end[full.index(s)]] for s in swap)
    reverse = []
    for p, action, _ in reversed(marks):
        reverse.append((-p,action,slots))
        slots = apply_move(slots,action)
    return Motion(marks), Motion(reverse)


def retrograde(motion, sign, a, b, subdivisions):
    """Integrated backward rail distance in display units, with increasing cutoff."""
    sums = [0.,0.,0.]
    for k in range((b-a)*subdivisions):
        t = sign*(a+(k+.5)/subdivisions)
        for label in range(3):
            v = motion.measure(t,"blended",label)["axialVelocity"]
            sums[label] += max(0., -(DISC + sign*(v-DISC)))
    return [v/subdivisions for v in sums]


def normalized_interval(lo, hi, denominator, x):
    """Outward endpoints in millionths of raw score / sqrt(x)."""
    roots = fine_reciprocal_sqrt_bounds(x)
    vals = [s*r*10**6 for s in (lo,hi) for r in roots]
    return [min(vals)//(denominator*FINE), ceil_div(max(vals),denominator*FINE)]


def dual_bounds(x,field,lows,highs):
    # Use only the dual jump coefficients (multiplied by -2) and prime positions.
    # Equal panels on (x/2,x], with exact rational boundaries even when x is odd.
    n = bisect_right(field.primes,x)-1
    lo = hi = 0
    ranges = []
    for j in reversed(range(64)):
        panel_lo, panel_hi = lo, hi
        while n>=0 and 128*field.primes[n] > (64+j)*x:
            lo += lows[n]
            hi += highs[n]
            panel_lo = min(panel_lo,lo)
            panel_hi = max(panel_hi,hi)
            n -= 1
        ranges.append((panel_lo,panel_hi))
    caps = {}
    for count in (1,8,64):
        group = 64//count
        low_sum = high_sum = 0
        for start in range(0,64,group):
            cells = ranges[start:start+group]
            low_sum += min(v[0] for v in cells)
            high_sum += max(v[1] for v in cells)
        caps[str(count)] = normalized_interval(x*(count*lo+low_sum),x*(count*hi+high_sum),
                                               2*count*FINE,x)
    for coarse,fine in [('1','8'),('8','64')]:
        assert caps[coarse][0]<=caps[fine][0]<=caps[fine][1]<=caps[coarse][1]
    # Compare only after producing the bounds without the raw endpoint.
    actual = normalized_interval(*field.score(x),SCALE,x)
    assert caps['64'][0]<=actual[0]<=actual[1]<=caps['64'][1]
    return {"normalizedScoreMicro":actual,"dualBoundsMicro":caps}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan",type=Path)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    motion,field,meta = read_scan(args.scan,whole=True)
    lows, highs = array('q'), array('q')
    for p,lo,hi in zip(field.primes,field.lows,field.highs):
        lows.append(lo*(FINE//SCALE)//p)
        highs.append(ceil_div(hi*(FINE//SCALE),p))
    bands = []
    for start in SCAN_STARTS:
        marks = [m for m in motion if start-512<=m[0]<=start+SCAN_WIDTH+512]
        green = [p for p,act,_ in marks if act=="f" and start<=p<=start+SCAN_WIDTH][:65]
        assert len(green)==65
        forward,backward = routes(marks,meta["CumulativeSlotsAfterLastPrime"])
        up_slots = {p:"".join("ABC"[s] for s in perm) for p,_,perm in marks}
        down_slots = {-p:"".join("ABC"[s] for s in perm) for p,_,perm in backward.marks}
        pvals = [m[0] for m in marks]
        cumulative = [[0.,0.,0.] for _ in range(2)]
        coarse = [[0.,0.,0.] for _ in range(2)]
        rows, gaps = [], []
        for index,(a,b) in enumerate(zip(green,green[1:]),1):
            gap = {"left":a,"right":b,"primes":bisect_right(pvals,b)-bisect_right(pvals,a)}
            gap["upSlots"] = [up_slots[a],up_slots[b]]
            gap["downSlots"] = [down_slots[a],down_slots[b]]
            for side,(route,sign) in enumerate([(forward,1),(backward,-1)]):
                for label in range(3):
                    assert abs(route.measure(sign*b,"blended",label)["C_axialLead"])<1e-10
                for resolution,total in [(4,coarse),(8,cumulative)]:
                    vals = retrograde(route,sign,a,b,resolution)
                    total[side] = [u+v for u,v in zip(total[side],vals)]
                    if resolution==8:
                        gap[("ascending","descending")[side]] = [round(v,5) for v in vals]
            gaps.append(gap)
            if index in (1,4,16,64):
                rows.append({"greenGaps":index,"right":b,"primesAfterLeft":bisect_right(pvals,b)-bisect_right(pvals,green[0]),
                             "retrogradeDistance":[[round(v,5) for v in r] for r in cumulative],
                             "maxGridChange":round(max(abs(u-v) for r,s in zip(cumulative,coarse) for u,v in zip(r,s)),6),
                             **dual_bounds(b,field,lows,highs)})
        bands.append({"start":start,"firstGreen":green[0],"greenGaps":gaps,"nestedWindows":rows})
    result = {"classifiedThrough":meta["classifiedThrough"],"geometry":"blended; backward distance as physical cutoff increases; display units",
              "dual":"entry-only open normalized Green edges, nilpotent unit added to raw transverse coordinate",
              "arithmetic":"inclusive micro-units of signed score/sqrt(x); active primes x/2 < p <= x",
              "bands":bands}
    output = HERE/"dual-green-windows.json"
    if args.check:
        assert result == json.loads(output.read_text())
    else:
        put_json(output,result)
    print("DUAL_GREEN_PASS",len(bands),"bands, 256 consecutive gaps, 16 signed endpoint enclosures")


if __name__=="__main__":
    main()
