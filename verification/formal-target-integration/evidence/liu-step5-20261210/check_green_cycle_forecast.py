"""Chronological replay. Targets are changes to the next all-roots-fixed marker.

First 16 gaps per band are warmup, then one prediction per gap, before revealing
its end or score. No descending path, next-gap length or future prime label is
available to the predictor. This is retrospective testing on existing bands.
"""
import argparse
from collections import defaultdict
import json
from math import log,sqrt
from pathlib import Path
from statistics import fmean
from check_late_cylinder import SCAN_STARTS, SCAN_WIDTH, SCALE, put_json, read_scan

HERE = Path(__file__).resolve().parent


def forecasts(signature, history):
    # Match the longest ending word of at most six already observed prime moves.
    # Empty match gives the expanding historical mean. Ties average all examples.
    if not history:
        return {"persistence":0., "historicalMean":0., "cycleWord":0.}
    def match(previous):
        for n in range(min(len(signature),len(previous)),0,-1):
            if previous[-n:]==signature[-n:]:
                return n
        return 0
    lengths = [match(prev) for prev,_ in history]
    longest = max(lengths)
    return {"persistence":0., "historicalMean":fmean(value for _,value in history),
            "cycleWord":fmean(value for length,(_,value) in zip(lengths,history) if length==longest)}


def summarize(errors):
    return {name:{"maeRaw":round(fmean(raw for raw,_ in values),6),
                  "maeOverRootLeftCutoff":round(fmean(norm for _,norm in values),9)}
            for name,values in errors.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan",type=Path)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    motion,field,_=read_scan(args.scan,whole=True)
    pooled=defaultdict(list)
    bands=[]
    for start in SCAN_STARTS:
        marks=[(p,act) for p,act,_ in motion if start-512<=p<=start+SCAN_WIDTH]
        green=[n for n,(p,act) in enumerate(marks) if p>=start and act=="f"][:65]
        assert len(green)==65 and green[0]>=5
        history=[]
        errors=defaultdict(list)
        predictions=[]
        for k,index in enumerate(green[:-1]):
            a=marks[index][0]
            signature="".join(act for _,act in marks[index-5:index+1])
            estimates=forecasts(signature,history)
            # Reveal only after every candidate estimate has been computed.
            b=marks[green[k+1]][0]
            change=sum(sign*(field.lows[n]+field.highs[n]) for _,n,sign in field.events(a,b+1))/(2*SCALE)
            if k>=16:
                scaled={name:value*log(a) for name,value in estimates.items()}
                for name,value in scaled.items():
                    error=abs(value-change)
                    errors[name].append((error,error/sqrt(a)))
                    pooled[name].append((error,error/sqrt(a)))
                predictions.append({"left":a,"right":b,"pastWord":signature,"rawChange":round(change,6),
                                    "cycleForecast":round(scaled["cycleWord"],6)})
            history.append((signature,change/log(a)))
        bands.append({"start":start,"results":summarize(errors),"forecasts":predictions})
    result={"warmupPerBand":16,"heldOutPerBand":48,"pooled":summarize(pooled),"bands":bands}
    path=HERE/"green-cycle-forecast.json"
    if args.check:
        assert result==json.loads(path.read_text())
    else:
        put_json(path,result)
    print("GREEN_FORECAST_OK 192 chronological predictions",result["pooled"])


if __name__=="__main__":
    main()
