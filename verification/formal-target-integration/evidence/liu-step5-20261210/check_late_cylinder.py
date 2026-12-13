"""Measure the original shared smoothstep motion and enclose its restricted field areas.

From this directory, build and run the dependency-free scanner:

    c++ -std=c++17 -O2 scan_late_cylinder.cpp -o scan_late_cylinder
    ./scan_late_cylinder 254803968 /tmp/late-cylinder.tsv
    python check_late_cylinder.py /tmp/late-cylinder.tsv --check

Supply --original-html with the hashed sextic-primes-to-120.html to rerun the direct
Node comparison as well. Use --out for an alternate fixture directory.
"""
import argparse
from array import array
from bisect import bisect_left, bisect_right
from hashlib import sha256
from heapq import merge
import json
from math import cos, isclose, isqrt, pi, sin, sqrt
from pathlib import Path
import subprocess

from check_restricted_area import multiply_mod_cubic, root_count
from check_rational_riesz import SCALE, log_bounds as reference_log_bounds

HERE = Path(__file__).resolve().parent
SCAN_STARTS = (2**25, 2**26, 2**27, 240_000_000)
SCAN_WIDTH = 16_384
MOTION_SHA256 = "784917693517d39c673cac3d4eca92f097edf52c5dbad6c7ca116d10e54c5aaa"
WHOLE_WINDOWS = (32, 36, 40, 48)
FINE = 10**18
DISC = .074
RADIUS = .85
ANGLES = {"s": pi, "+": 2*pi/3, "-": -2*pi/3, "f": 0, "r": 0}
NAMES = {"s": "swap", "+": "+", "-": "-", "f": "still", "r": "ramified"}
VERTICES = ((0, RADIUS, 0), (0, -RADIUS/2, RADIUS*sqrt(3)/2),
            (0, -RADIUS/2, -RADIUS*sqrt(3)/2))


def ceil_div(n, d):
    return -(-n // d)


def ratio_log_bounds(n, d):
    """Integer outward bounds for log(n/d), with 1 <= n/d <= 2."""
    zl = FINE*(n-d)//(n+d)
    zh = ceil_div(FINE*(n-d), n+d)
    z2l = zl*zl//FINE
    z2h = ceil_div(zh*zh, FINE)
    pl, ph = zl, zh
    lo = hi = 0
    for denominator in range(1, 32, 2):
        lo += 2*pl//denominator
        hi += ceil_div(2*ph, denominator)
        pl = pl*z2l//FINE
        ph = ceil_div(ph*z2h, FINE)
    # 2*z**33 / (33*(1-z*z)) <= (3/44)*z**33 because z <= 1/3.
    return lo, hi + ceil_div(3*ph, 44)


TWO_LO, TWO_HI = ratio_log_bounds(2, 1)


def fine_log_bounds(n):
    exponent = n.bit_length()-1
    lo, hi = ratio_log_bounds(n, 1 << exponent)
    return exponent*TWO_LO+lo, exponent*TWO_HI+hi


def log_bounds(n):
    lo, hi = fine_log_bounds(n)
    divisor = FINE//SCALE
    return lo//divisor, ceil_div(hi, divisor)


def fine_reciprocal_sqrt_bounds(n):
    lo = isqrt(FINE*FINE//n)
    return lo, lo + (lo*lo*n != FINE*FINE)


def put_json(path, payload):
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")


def upward_sqrt(n):
    lo = isqrt(n)
    return lo + (lo*lo != n)


class Excursions:
    """Accumulate one directed bound for the actual positive runs in log cutoff."""

    def __init__(self, upper):
        self.upper = upper
        self.divide = ceil_div if upper else int.__floordiv__
        self.square_root = upward_sqrt if upper else isqrt
        self.start = None
        self.duration = self.moment = self.height = self.count = 0
        self.caps = self.cauchy = self.run_height = self.run_moment = 0

    def close(self, x):
        if self.start is None:
            return
        left_lo, left_hi = fine_log_bounds(self.start)
        right_lo, right_hi = fine_log_bounds(x)
        duration = right_hi-left_lo if self.upper else max(0, right_lo-left_hi)
        self.duration += duration
        self.height = max(self.height, self.run_height)
        self.moment += self.run_moment
        self.caps += self.divide(self.run_height*duration, FINE)
        self.cauchy += self.square_root(self.run_moment*duration)
        self.count += 1
        self.start = None
        self.run_height = self.run_moment = 0

    def record(self, left, right, score, reciprocal_sqrt):
        if score <= 0:
            self.close(left)
            return
        if self.start is None:
            self.start = left
        height = self.divide(score*reciprocal_sqrt, SCALE)
        # Integrate (score/sqrt(x))^2 d(log x) on the constant-score cell.
        second_moment = self.divide(score*score*(right-left)*FINE, SCALE*SCALE*left*right)
        self.run_height = max(self.run_height, height)
        self.run_moment += second_moment

    def global_cap(self):
        return self.divide(self.height*self.duration, FINE)

    def global_cauchy(self):
        return self.square_root(self.moment*self.duration)


class Field:
    def __init__(self):
        self.primes = array("I")
        self.coefficients = array("b")
        self.lows = array("q")
        self.highs = array("q")

    def append(self, prime, coefficient):
        lo, hi = log_bounds(prime)
        lo, hi = sorted((coefficient*lo, coefficient*hi))
        self.primes.append(prime)
        self.coefficients.append(coefficient)
        self.lows.append(lo)
        self.highs.append(hi)

    def active(self, x):
        # Right-hand score at x. The archived point value is the left-hand score at jumps.
        return range(bisect_right(self.primes, x/2), bisect_right(self.primes, x))

    def score(self, x):
        active = self.active(x)
        return sum(self.lows[j] for j in active), sum(self.highs[j] for j in active)

    def events(self, start, stop):
        arrivals = range(bisect_right(self.primes, start), bisect_left(self.primes, stop))
        departures = range(bisect_right(self.primes, start/2), bisect_left(self.primes, stop/2))
        return merge(((self.primes[j], j, 1) for j in arrivals),
                     ((2*self.primes[j], j, -1) for j in departures))

    def area(self, start, stop):
        lo, hi = self.score(start)
        left = start
        old_min, old_max = fine_reciprocal_sqrt_bounds(left)
        positive_lo = positive_hi = negative_lo = negative_hi = cells = 0
        positive_cells = negative_cells = 0
        events = self.events(start, stop)
        definite, possible = Excursions(upper=False), Excursions(upper=True)
        # The two stored endpoints for a prime are removed together at 2p.
        for stop_cell, index, sign in merge(events, ((stop, None, 0),)):
            assert lo <= hi and left < stop_cell
            new_min, new_max = fine_reciprocal_sqrt_bounds(stop_cell)
            weight_lo = 2*max(0, old_min-new_max)
            weight_hi = 2*(old_max-new_min)
            positive_lo += max(0, lo)*weight_lo//SCALE
            positive_hi += ceil_div(max(0, hi)*weight_hi, SCALE)
            negative_lo += max(0, -hi)*weight_lo//SCALE
            negative_hi += ceil_div(max(0, -lo)*weight_hi, SCALE)
            positive_cells += (stop_cell-left)*(lo > 0)
            negative_cells += (stop_cell-left)*(hi < 0)
            definite.record(left, stop_cell, lo, old_min)
            possible.record(left, stop_cell, hi, old_max)
            cells += 1
            left, old_min, old_max = stop_cell, new_min, new_max
            if index is not None:
                lo += sign*self.lows[index]
                hi += sign*self.highs[index]
        definite.close(stop)
        possible.close(stop)
        divisor = FINE//SCALE

        def outward(lo, hi):
            assert lo <= hi
            return [lo//divisor, ceil_div(hi, divisor)]

        caps = {
            "maxPositiveHeightScaled": outward(definite.height, possible.height),
            "totalPositiveLogDurationScaled": outward(definite.duration, possible.duration),
            "positiveSecondMomentScaled": outward(definite.moment, possible.moment),
            "globalHeightTimesDurationScaled": outward(definite.global_cap(), possible.global_cap()),
            "globalCauchyScaled": outward(definite.global_cauchy(), possible.global_cauchy()),
            "sumExcursionHeightTimesDurationScaled": outward(definite.caps, possible.caps),
            "sumExcursionCauchyScaled": outward(definite.cauchy, possible.cauchy),
        }
        assert all(positive_lo <= caps[key][1]*divisor for key in ("globalHeightTimesDurationScaled",
                       "globalCauchyScaled", "sumExcursionHeightTimesDurationScaled", "sumExcursionCauchyScaled"))
        return {"cutoffStart": start, "cutoffEnd": stop, "constantScoreIntervals": cells,
                "strictlyPositiveCells": positive_cells, "strictlyNegativeCells": negative_cells,
                "positiveAreaScaled": outward(positive_lo, positive_hi),
                "negativeAreaScaled": outward(negative_lo, negative_hi),
                "definitePositiveRuns": definite.count, "possiblePositiveRuns": possible.count,
                "positiveBudgetBounds": caps}


def read_scan(path, whole):
    motion = []
    field = Field()
    summary = None
    with path.open(encoding="utf-8") as input_file:
        for row in input_file:
            kind, *tokens = row.split()
            if kind == "motion":
                p, action, slots = tokens
                motion.append((int(p), action, tuple(map(int, slots))))
            elif kind == "field":
                p, coefficient = map(int, tokens)
                if whole or any(start/2-1024 <= p <= start+SCAN_WIDTH+1024 for start in SCAN_STARTS):
                    field.append(p, coefficient)
            else:
                assert kind == "end" and summary is None
                cutoff, count, slots = tokens
                summary = {"classifiedThrough": int(cutoff), "allPrimesClassified": int(count),
                           "CumulativeSlotsAfterLastPrime": list(map(int, slots))}
    assert summary is not None and summary["classifiedThrough"] >= WHOLE_WINDOWS[-1]**5
    assert all(a < b for a, b in zip(field.primes, field.primes[1:]))
    return motion, field, summary


def rotate(axis, angle, point):
    x, y, z = point
    c, s = cos(angle), sin(angle)
    if axis == "s":
        return x*c+z*s, y, -x*s+z*c
    return x, y*c-z*s, y*s+z*c


class Motion:
    def __init__(self, marks, lower=None, upper=None):
        self.marks = marks
        self.primes = [p for p, _, _ in marks]
        borders = [self.primes[0] if lower is None else lower]
        borders.extend((a+b)/2 for a, b in zip(self.primes, self.primes[1:]))
        borders.append(self.primes[-1] if upper is None else upper)
        self.sequential = list(zip(borders, borders[1:]))
        self.blended = [list(pair) for pair in self.sequential]
        for j, ((_, before, _), (_, after, _)) in enumerate(zip(marks, marks[1:])):
            if ANGLES[before] and ANGLES[after] and (before == "s") != (after == "s"):
                l, shared, r = borders[j:j+3]
                width = .4*min(shared-l, r-shared)
                self.blended[j][1] += width
                self.blended[j+1][0] -= width
        self.starts = {name: [l for l, _ in getattr(self, name)] for name in ("sequential", "blended")}

    def options(self, x, mode):
        windows = getattr(self, mode)
        j = bisect_right(self.starts[mode], x)-1
        if j > 0 and x < windows[j-1][1]:
            j -= 1
        active = [j]
        if j+1 < len(windows) and windows[j+1][0] <= x:
            active.append(j+1)
        return windows, active

    def measure(self, x, mode, label=2):
        windows, active = self.options(x, mode)
        point = VERTICES[self.marks[active[0]][2][label]]
        derivative = (0., 0., 0.)
        for j in active:
            l, r = windows[j]
            move = self.marks[j][1]
            fraction = min(1, max(0, (x-l)/(r-l)))
            angle = ANGLES[move]*fraction*fraction*(3-2*fraction)
            angular_speed = ANGLES[move]*6*fraction*(1-fraction)/(r-l)
            point = rotate(move, angle, point)
            dx, dy, dz = rotate(move, angle, derivative)
            px, py, pz = point
            derivative = ((dx+angular_speed*pz, dy, dz-angular_speed*px) if move == "s"
                          else (dx, dy-angular_speed*pz, dz+angular_speed*py))
        return {"axialVelocity": DISC+derivative[0], "C_axialLead": point[0],
                "railDistance": sqrt(max(0, RADIUS**2-point[0]**2)),
                "activeMarks": [self.primes[j] for j in active if ANGLES[self.marks[j][1]]]}


def validate_original(path, all_marks):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == MOTION_SHA256
    marks = [mark for mark in all_marks if mark[0] <= 120]
    p, action, slots = marks[-1]
    if action == "+":
        slots = tuple((s+1)%3 for s in slots)
    elif action == "-":
        slots = tuple((s-1)%3 for s in slots)
    elif action == "s":
        slots = tuple(3-s if s else 0 for s in slots)
    small = Motion([*marks, (120, "f", slots)])
    command = r"""
const fs = require('node:fs'), vm = require('node:vm');
const html = fs.readFileSync(process.argv[1], 'utf8');
const take = (a,b) => html.slice(html.indexOf(a), html.indexOf(b));
const text = take('  const clamp', '  const moves') +
 take('  const ease', '  const motionBoundaries') +
 take('  function expandWindows', '  function buildTrace') +
 `\nconst marks = [...primeNames, upper];
 const borders = [lower,...marks.slice(1).map((p,j)=>(p+marks[j])/2),upper];
 const steps = marks.map((p,j)=>({from:borders[j],to:borders[j+1],move:p===upper?still:primeAction(p)}));
 const modes = [steps,expandWindows(steps).windows];
 const cells = modes.map(windows=>Array.from({length:459},(_,j)=>{
  const x=2.375+j/4, eps=1e-5;
  const along=(t,label)=>rotate(poseAt(windows,t),start[label])[0];
  return [x,...[0,1,2].map(label=>[along(x,label),.074+(along(x+eps,label)-along(x-eps,label))/(2*eps)])];
 }));
 [primeNames.map(p=>[p,primeAction(p).label]),cells];`;
process.stdout.write(JSON.stringify(vm.runInNewContext(text)));
"""
    result = subprocess.run(["node", "-e", command, str(path)], check=True, capture_output=True)
    actions, cells = json.loads(result.stdout)
    labels = {"f": "All roots fixed", "s": "180° swap", "+": "+120° turn",
              "-": "−120° turn", "r": "Ramified"}
    assert actions == [[p, labels[move]] for p, move, _ in marks]
    worst_lead = worst_velocity = 0.
    for mode, samples in zip(("sequential", "blended"), cells):
        for x, *expected in samples:
            for label, (lead, speed) in enumerate(expected):
                measured = small.measure(x, mode, label)
                worst_lead = max(worst_lead, abs(measured["C_axialLead"]-lead))
                worst_velocity = max(worst_velocity, abs(measured["axialVelocity"]-speed))
    assert worst_lead < 1e-12 and worst_velocity < 2e-7
    return {"sourceSHA256": MOTION_SHA256, "primeActions": len(actions),
            "positionsAndDerivatives": sum(map(len, cells))*3,
            "maxLeadDifference": worst_lead, "maxVelocityDifference": worst_velocity}


def finding(field, motion, event):
    x, index, sign = event
    p = field.primes[index]
    velocity = {mode: motion.measure(x, mode)["axialVelocity"] for mode in ("sequential", "blended")}
    return {"cutoff": x, "prime": p, "coefficient": sign*field.coefficients[index],
            "kind": "entry" if sign == 1 else "exit", "velocity": velocity}


def signed_motion_span(motion, cutoff, lo, hi, mode):
    """Estimate the neighboring velocity zeros and C's displacement between them."""
    speed = lambda x: motion.measure(x, mode)["axialVelocity"]
    sign = -1 if speed(cutoff) < 0 else 1

    def endpoint(bound, direction):
        inner = cutoff
        while inner != bound:
            outer = direction*min(direction*bound, direction*inner+.0625)
            if sign*speed(outer) <= 0:
                for _ in range(35):
                    mid = (inner+outer)/2
                    if sign*speed(mid) <= 0:
                        outer = mid
                    else:
                        inner = mid
                return (inner+outer)/2, True
            inner = outer
        return bound, False

    left, left_zero = endpoint(lo, -1)
    right, right_zero = endpoint(hi, 1)
    first = motion.measure(left, mode)
    last = motion.measure(right, mode)
    return {"sign": sign, "cutoffStart": left, "cutoffEnd": right, "duration": right-left,
            "bothEndsAtVelocityZeros": left_zero and right_zero,
            "C_signedAxialDisplacement": DISC*(right-left)+last["C_axialLead"]-first["C_axialLead"],
            "C_railDistanceStart": first["railDistance"], "C_railDistanceEnd": last["railDistance"]}


def excerpt(field, motion, event, name):
    cutoff = event["cutoff"]
    j = bisect_left(motion.primes, cutoff)
    # Keep enough context to reconstruct every overlap at each visible cutoff.
    first, last = max(1, j-5), min(len(motion.primes)-2, j+5)
    display_from, display_to = motion.primes[first+1], motion.primes[last-1]
    marks = motion.marks[first:last+1]
    events = [finding(field, motion, e) for e in field.events(display_from, display_to+1)]
    probes = sorted({display_from, cutoff-.125, cutoff, cutoff+.125, display_to})
    anchors = []
    for x in probes:
        readings = {mode: motion.measure(x, mode) for mode in ("sequential", "blended")}
        anchors.append({"cutoff": x, "scoreScaled": field.score(x),
                        "velocity": {mode: r["axialVelocity"] for mode, r in readings.items()},
                        "cAxialLead": {mode: r["C_axialLead"] for mode, r in readings.items()}})
    score = field.score(display_from)
    active = field.active(display_from)
    before = field.score(cutoff-.125)
    after = field.score(cutoff)
    previous = max((e["cutoff"] for e in events if e["cutoff"] < cutoff), default=display_from)
    following = min((e["cutoff"] for e in events if e["cutoff"] > cutoff), default=display_to)
    event = {**event, "scoreBeforeScaled": before, "scoreAfterScaled": after,
             "scoreBeforeDivSqrtCutoff": [(v/SCALE)/sqrt(cutoff) for v in before],
             "scoreAfterDivSqrtCutoff": [(v/SCALE)/sqrt(cutoff) for v in after],
             "leftScoreDurationInView": cutoff-previous, "rightScoreDurationInView": following-cutoff,
             "C_motionSpan": {mode: signed_motion_span(motion, cutoff, display_from, display_to, mode)
                              for mode in ("sequential", "blended")}}
    return {"id": name, "cutoffStart": display_from, "cutoffEnd": display_to,
            "railBoundaryBeforeFirst": motion.sequential[first][0],
            "railBoundaryAfterLast": motion.sequential[last][1],
            "marks": [{"prime": p, "action": NAMES[move]} for p, move, _ in marks],
            "initialSlots": marks[0][2], "events": events, "initialScoreScaled": score,
            "initialScore": (score[0]+score[1])/(2*SCALE),
            "initialActivePrimesByCoefficient": {c: sum(field.coefficients[k] == c for k in active)
                                                 for c in (-16, 8)},
            "target": event, "anchors": anchors, "wholeExcerptFieldArea": field.area(display_from, display_to)}


def certified_windows(field):
    rows = []
    for t in WHOLE_WINDOWS:
        row = field.area(t**4, t**5)
        lo, hi = row["positiveAreaScaled"]
        verdict = "below" if hi <= t*SCALE else "above" if lo > t*SCALE else "unresolved"
        bound_verdicts = {}
        for key in ("globalHeightTimesDurationScaled", "globalCauchyScaled",
                    "sumExcursionHeightTimesDurationScaled", "sumExcursionCauchyScaled"):
            low, high = row["positiveBudgetBounds"][key]
            bound_verdicts[key] = ("below" if high <= t*SCALE else "above" if low > t*SCALE else "unresolved")
        rows.append({"t": t, **row, "allowance": t, "verdict": verdict,
                     "budgetBoundVerdicts": bound_verdicts})
        print("AREA", t, lo, hi, verdict, flush=True)
        print("BUDGET", t, row["positiveBudgetBounds"], bound_verdicts, flush=True)
    historic = json.loads((HERE / "farther-positive-areas.json").read_text(encoding="utf-8"))
    archived = next(r for r in historic["windows"] if r["t"] == WHOLE_WINDOWS[0])
    current = rows[0]
    assert archived["constantScoreIntervals"] == current["constantScoreIntervals"]
    assert archived["verdict"] == current["verdict"]
    assert max(archived["positiveAreaScaled"][0], current["positiveAreaScaled"][0]) <= min(
        archived["positiveAreaScaled"][1], current["positiveAreaScaled"][1])
    return rows


def validate_integer_arithmetic(field, marks):
    log_probes = {*range(2, 4096, 29), 254803968}
    for n in (2**k for k in range(2, 28)):
        log_probes.update((n-1, n, n+1))
    for n in log_probes:
        lo, hi = log_bounds(n)
        exact_lo, exact_hi = reference_log_bounds(n)
        assert lo <= exact_lo <= exact_hi <= hi
    step = max(1, len(field.primes)//257)
    for p, coefficient in zip(field.primes[::step], field.coefficients[::step]):
        assert coefficient == 8*(1-root_count(p))
    # Independently evaluate the original three-conjugate Vandermonde, without the trace shortcut.
    action_checks = 0
    for p, action, _ in marks:
        if action not in ("+", "-"):
            continue

        def power(a):
            b = (1, 0, 0)
            exponent = p
            while exponent:
                if exponent & 1:
                    b = multiply_mod_cubic(b, a, p)
                a = multiply_mod_cubic(a, a, p)
                exponent >>= 1
            return b

        a = (0, 1, 0)
        b = power(a)
        c = power(b)
        sub = lambda u, v: tuple((x-y)%p for x, y in zip(u, v))
        delta = multiply_mod_cubic(multiply_mod_cubic(sub(a, b), sub(b, c), p), sub(c, a), p)
        assert delta[1:] == (0, 0) and (delta[0]**2+23)%p == 0
        assert (2*delta[0] <= p) == (action == "+")
        action_checks += 1
    return {"independentRationalLogChecks": len(log_probes),
            "independentCubicRootCountChecks": len(field.primes[::step]),
            "directConjugateActionChecks": action_checks}


def fixture_equal(saved, rebuilt):
    if type(saved) is not type(rebuilt):
        return False
    if isinstance(saved, float):
        # Numerical motion anchors can differ slightly across libm/V8 builds.
        return isclose(saved, rebuilt, rel_tol=1e-11, abs_tol=5e-9)
    if isinstance(saved, list):
        return len(saved) == len(rebuilt) and all(fixture_equal(a, b) for a, b in zip(saved, rebuilt))
    if isinstance(saved, dict):
        return saved.keys() == rebuilt.keys() and all(fixture_equal(value, rebuilt[key])
                                                      for key, value in saved.items())
    return saved == rebuilt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("--original-html", type=Path)
    parser.add_argument("--excerpts-only", action="store_true")
    parser.add_argument("--out", type=Path, default=HERE)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    all_marks, field, summary = read_scan(args.scan, whole=not args.excerpts_only)
    if args.original_html:
        calibration = validate_original(args.original_html, all_marks)
    elif args.check:
        archived_excerpts = json.loads((args.out / "late-cylinder-excerpts.json").read_text(encoding="utf-8"))
        calibration = archived_excerpts["calibration"]
        print("Retaining the archived HTML comparison. Supply --original-html to replay it.", flush=True)
    else:
        calibration = None
    integer_checks = validate_integer_arithmetic(field, all_marks)
    ordinary_scores = []
    picked = []
    for start in SCAN_STARTS:
        motion = Motion([m for m in all_marks if start-512 <= m[0] <= start+SCAN_WIDTH+512])
        changing = [finding(field, motion, e) for e in field.events(start, start+SCAN_WIDTH)]
        active_blends = [event for event in changing
                         if len(motion.measure(event["cutoff"], "blended")["activeMarks"]) == 2]
        assert active_blends
        back = min(active_blends, key=lambda event: event["velocity"]["blended"])
        forward = max(active_blends, key=lambda event: event["velocity"]["blended"])
        assert back["velocity"]["blended"] < 0 < forward["velocity"]["blended"]
        ordinary_scores.append({"scanStart": start, "scanEnd": start+SCAN_WIDTH,
                                "fieldChanges": len(changing), "inActiveBlend": len(active_blends),
                                "backwardBlendMinimum": back, "forwardBlendMaximum": forward,
                                "sequentialMinimum": min(changing, key=lambda e: e["velocity"]["sequential"]),
                                "sequentialMaximum": max(changing, key=lambda e: e["velocity"]["sequential"])})
        if start in (2**25, 2**27):
            picked.append(excerpt(field, motion, back, f"backward-{start}"))
        if start == 240_000_000:
            picked.append(excerpt(field, motion, forward, f"forward-{start}"))
    def publish(filename, result):
        path = args.out / filename
        if args.check:
            assert fixture_equal(json.loads(path.read_text(encoding="utf-8")), json.loads(json.dumps(result))), filename
        else:
            put_json(path, result)

    publish("late-cylinder-excerpts.json",
            {"roundingScale": SCALE, "orientation": "ascending complete prime prefix from 2",
             "scoreConvention": "right-hand interior score at a cutoff",
             "calibration": calibration, "excerpts": picked})
    for row in ordinary_scores:
        print(row["scanStart"], row["backwardBlendMinimum"], row["forwardBlendMaximum"], flush=True)
    if not args.excerpts_only:
        publish("late-cylinder-areas.json",
                {"fixedPointScale": SCALE, "delta": "1/4", "eta": "1/4",
                 "area": "integral over x of max(0, restricted score) divided by x^(3/2)",
                 "intervals": "inclusive integer endpoints divided by fixedPointScale",
                 "budgetCoordinates": "u=log x and height=max(0, restricted score)/sqrt(x)",
                 "positiveRuns": "contiguous cells; definite if score lower endpoint > 0, possible if upper endpoint > 0",
                 "budgetBounds": "global H*T and sqrt(T*E2), and their sums over positive runs",
                 "proofInputs": summary, "arithmeticCrossChecks": integer_checks,
                 "geometryScans": ordinary_scores, "wholeWindows": certified_windows(field)})


if __name__ == "__main__":
    main()
