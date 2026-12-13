"""Compare full-magnitude axial paints on the 32-event late-window anchors.

Run the scanner with its optional orientation output, then pass both paths.
Integer shell sums use inclusive fixed-point log bounds for each prime.
"""
import argparse
from array import array
import json
from cmath import rect
from math import hypot, pi, sin, sqrt
from pathlib import Path

from check_late_cylinder import SCALE, put_json, read_scan

HERE = Path(__file__).resolve().parent
GAINS = {"seven": abs(sin(6*pi/7)), "spire": abs(sin(pi/12))}
PROBES = [(rect(1,a),rect(1,b)) for a,b in [(2*pi/7,-4*pi/7),(-pi/6,-pi/4)]]


def orientation_table(path, field):
    directions = array("b")
    with path.open() as stream:
        for n, line in enumerate(stream):
            p, action = line.split()
            assert int(p) == field.primes[n]
            assert field.coefficients[n] == (-16 if action == "f" else 8)
            directions.append({"+": 1, "-": -1, "f": 0}[action])
    assert len(directions) == len(field.primes)
    return directions


def running_totals(field, directions, cuts, reverse):
    """Prefix through each cut, or independently the strict suffix above it."""
    last = len(directions)-1
    n = last if reverse else 0
    s_lo = s_hi = d_lo = d_hi = 0
    totals = {}
    for cut in sorted(cuts, reverse=reverse):
        while (n >= 0 and field.primes[n] > cut if reverse
               else n <= last and field.primes[n] <= cut):
            lo, hi = field.lows[n], field.highs[n]
            s_lo += lo
            s_hi += hi
            if directions[n] == 1:
                d_lo += lo
                d_hi += hi
            elif directions[n] == -1:
                d_lo -= hi
                d_hi -= lo
            n += -1 if reverse else 1
        totals[cut] = s_lo, s_hi, d_lo, d_hi
    return totals


def describe(x, box):
    sl, sh, dl, dh = box
    s, d = (sl+sh)/(2*SCALE), (dl+dh)/(2*SCALE)
    mag = hypot(s, d, d, d)
    return {"cutoff": x, "scoreScaled": [sl, sh], "directionScaled": [dl, dh],
            "magnitudeApprox": round(mag, 6),"scoreOverRootXApprox":round(s/sqrt(x),9),
            "signedUnitComponentApprox":round(s/mag,9) if mag else 0,
            "halfDifferenceNormApprox": {
                name: round(hypot(d,d)*gain, 6) for name, gain in GAINS.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("orientations", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    _, field, metadata = read_scan(args.scan, whole=True)
    reference = json.loads((HERE/"late-cylinder-envelopes.json").read_text())
    assert metadata == reference["proofInputs"]
    directions = orientation_table(args.orientations, field)
    partitions = {}
    for row in reference["windows"]:
        a, b = row["cutoffStart"], row["cutoffEnd"]
        endpoints = [a]
        for n, (cut, _, _) in enumerate(field.events(a,b+1), 1):
            if n % 32 == 0:
                endpoints.append(cut)
        if endpoints[-1] != b:
            endpoints.append(b)
        assert len(endpoints) == row["partitions"][0]["blockCount"]+1
        partitions[row["t"]] = endpoints
    small = json.loads((HERE/"smooth-turn-examples.json").read_text())
    late = json.loads((HERE/"late-cylinder-excerpts.json").read_text())["excerpts"]
    trails = [(r["lo"],r["focus"],r["hi"]) for r in small]
    trails += [(r["cutoffStart"],r["target"]["cutoff"],r["cutoffEnd"]) for r in late]
    # Last fixed-prime arrival: two actual shell scores with identical odd paint.
    fixed = next(field.primes[n] for n in range(len(directions)-1,-1,-1) if not directions[n])
    anchors = {x for nodes in partitions.values() for x in nodes} | {x for triple in trails for x in triple} | {fixed-1,fixed}
    assert min(anchors)//2 >= 2**18
    cuts = anchors | {x//2 for x in anchors}
    up = running_totals(field,directions,cuts,False)
    down = running_totals(field,directions,cuts,True)
    def box(x):
        # Each component sums the same per-prime interval endpoint, cancelling
        # common terms exactly before interpreting the four entries as bounds.
        ascending = tuple(a-b for a,b in zip(up[x],up[x//2]))
        descending = tuple(a-b for a,b in zip(down[x//2],down[x]))
        assert ascending == descending
        return ascending
    # Q = z + v*j (two complex components). For axial unit probes u,v,
    # left/right multiplication on the second component conjugates the right probe.
    for x in anchors:
        sl,sh,dl,dh = box(x)
        s,d = (sl+sh)/(2*SCALE),(dl+dh)/(2*SCALE)
        parallel, transverse = complex(s,d), complex(d,-d)
        mag = hypot(s,d,d,d)
        for u,v in PROBES:
            left = (u*parallel*v,u*transverse*v.conjugate())
            right = (v*parallel*u,v*transverse*u.conjugate())
            odd = hypot(abs(left[0]-right[0]),abs(left[1]-right[1]))/2
            gain = abs((u*v.conjugate()).imag)
            assert abs(hypot(abs(left[0]),abs(left[1]))-mag) < 1e-8
            assert abs(hypot(abs(right[0]),abs(right[1]))-mag) < 1e-8
            assert abs(odd/gain-abs(transverse)) < 1e-8
            assert abs((mag**2-1.5*(odd/gain)**2-s*s)/x) < 1e-8
    windows = []
    for row in reference["windows"]:
        t = row["t"]
        for sample in row["partitions"][0]["anchorSamples"]:
            assert list(box(sample["cutoff"])[:2]) == sample["scoreScaled"]
        nodes = partitions[t]
        # Extremes selected by interval midpoints; recomputed in both directions.
        values = [(x,box(x)) for x in nodes]
        biggest = max(values,key=lambda item:abs(sum(item[1][:2])))
        highest = max(values,key=lambda item:sum(item[1][:2])/sqrt(item[0]))
        quiet = min(values,key=lambda item:abs(sum(item[1][2:]))/max(1,abs(sum(item[1][:2]))))
        windows.append({"t":t,"anchors":len(nodes),"left":describe(*values[0]),
                        "right":describe(*values[-1]),"largestAbsScore":describe(*biggest),
                        "highestNormalizedScore":describe(*highest),
                        "smallestDirectionToAbsScore":describe(*quiet)})
    before, after = box(fixed-1), box(fixed)
    assert before[2:]==after[2:] and after[1]<before[0]
    result = {"scale":SCALE,"scan":metadata,"shell":"x/2 < p <= x, p = 1 mod 12",
              "orientation":"archived + or - cubic action with weight 8 log p; fixed contributes only to scalar",
              "windows":windows,"trails":[[describe(x,box(x)) for x in triple] for triple in trails],
              "fixedEntry":[describe(fixed-1,before),describe(fixed,after)]}
    path = HERE/"late-cycle-paint.json"
    if args.check:
        assert result == json.loads(path.read_text())
    else:
        put_json(path,result)
    print("LATE_CYCLE_PAINT",len(anchors),"distinct anchors, both orders; fixed prime",fixed,flush=True)


if __name__ == "__main__":
    main()
