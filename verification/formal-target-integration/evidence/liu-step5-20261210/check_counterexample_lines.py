"""Check finite rank matching on four archived green endpoints, with outward bounds."""
import argparse
import json
from math import isqrt
from pathlib import Path
from check_late_cylinder import FINE, SCALE, ceil_div, fine_reciprocal_sqrt_bounds, log_bounds, put_json, read_scan
from check_restricted_area import root_count

HERE = Path(__file__).resolve().parent


def small_controls():
    p,q,r=97,109,157
    assert all(v%12==1 and all(v%d for d in range(2,isqrt(v)+1)) for v in (p,q,r))
    assert 158/2<p<q<r<=158 and q*r>p*p and p*q<r*r
    # Count roots independently on the complete (60,120] shell for four masks.
    masks={str(v):[] for v in (1,5,7,11)}
    for prime in range(61,121):
        if any(prime%d==0 for d in range(2,isqrt(prime)+1)):
            continue
        count=root_count(prime)
        masks[str(prime%12)].append([prime,8*(1-count)])
    assert [r for r in masks["1"] if r[1]]==[[73,8]]
    assert [r for r in masks["5"] if r[1]]==[[101,-16]]
    return {"syntheticPrimes":[p,q,r],"fixedFirstRatio":[q*r,p*p],
            "fixedLastRatio":[p*q,r*r],"actualCutoff120":masks}


def measure(field,x):
    active=field.active(x)
    turns=[i for i in active if field.coefficients[i]==8]
    fixed=[i for i in active if field.coefficients[i]==-16]
    count=min(len(turns)//2,len(fixed))
    # Earliest remaining turns are paired with the earliest remaining fixed prime.
    # Enclose each triple's score using only its span in log prime position.
    span_upper=0
    openings=[]
    closings=[]
    def log_interval(i):
        coefficient=field.coefficients[i]
        # Both stored endpoints are exact multiples of this signed coefficient.
        return sorted((field.lows[i]//coefficient, field.highs[i]//coefficient))

    for j in range(count):
        pair=turns[2*j:2*j+2]
        left=min(pair[0],fixed[j])
        right=max(pair[1],fixed[j])
        span_upper+=log_interval(right)[1]-log_interval(left)[0]
        openings.append(left)
        closings.append(right)
    # Endpoints within each of the two lists are already sorted by rank.
    closed=depth=0
    for index,left in enumerate(openings,1):
        while closings[closed]<left:
            closed+=1
        depth=max(depth,index-closed)
    extra_turns,extra_fixed=len(turns)-2*count,len(fixed)-count
    unmatched=(8*extra_turns+16*extra_fixed)*log_bounds(x)[1]
    score=field.score(x)
    scale_hi=fine_reciprocal_sqrt_bounds(x)[1]
    absolute_upper=max(-score[0],score[1])
    span_bound=16*span_upper+unmatched
    depth_bound=16*depth*log_bounds(2)[1]+unmatched
    assert absolute_upper<=min(span_bound,depth_bound)
    def micro(value):
        return ceil_div(value*scale_hi*10**6,SCALE*FINE)
    return {"x":x,"groups":count,"extraTurns":extra_turns,"extraFixed":extra_fixed,
            "maximumOverlap":depth,"signedScoreScaled":score,
            "absoluteHeightUpperMicro":micro(absolute_upper),"spanBudgetUpperMicro":micro(16*span_upper),
            "unmatchedBudgetUpperMicro":micro(unmatched),"boundBySpansMicro":micro(span_bound),
            "boundByDepthMicro":micro(depth_bound)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan",type=Path)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    _,field,meta=read_scan(args.scan,whole=True)
    source=json.loads((HERE/"dual-green-windows.json").read_text())
    result={"scale":SCALE,"classifiedThrough":meta["classifiedThrough"],"controls":small_controls(),
            "shell":"x/2 < p <= x; real tower uses p = 1 mod 12",
            "realEndpoints":[measure(field,b["nestedWindows"][-1]["right"]) for b in source["bands"]]}
    path=HERE/"counterexample-lines.json"
    if args.check:
        assert json.loads(json.dumps(result))==json.loads(path.read_text())
    else:
        put_json(path,result)
    print("COUNTEREXAMPLE_LINES_OK",result["realEndpoints"])


if __name__=="__main__":
    main()
