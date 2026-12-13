"""Verify center-only sign choices with rational interval arithmetic."""
import argparse
import json
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, floor
from pathlib import Path


HERE = Path(__file__).resolve().parent
LEAN_RECTANGLES = {
    203: ((3787, 3788), (148086, 148087)),
    204: ((355383, 355384), (952347, 952348)),
}


def load(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def add(u, v):
    return u[0]+v[0], u[1]+v[1]


def subtract(u, v):
    return u[0]-v[1], u[1]-v[0]


def multiply(u, v):
    values = [a*b for a in u for b in v]
    return min(values), max(values)


def square(u):
    lo, hi = sorted(x*x for x in u)
    return (Q(0) if u[0] <= 0 <= u[1] else lo), hi


def divide(u, v):
    assert 0 < v[0] <= v[1]
    return multiply(u, (1/v[1], 1/v[0]))


def model_log_derivative(data):
    error = Q(data["uniform_error"])
    radius = Q(data["radius"])
    derivative_error = error/radius
    re_c, im_c = ((Q(x)-error, Q(x)+error) for x in data["coefficients"][0])
    re_d, im_d = ((Q(x)-derivative_error, Q(x)+derivative_error)
                  for x in data["coefficients"][1])
    divisor = add(square(re_c), square(im_c))
    return (
        divide(add(multiply(re_d, re_c), multiply(im_d, im_c)), divisor),
        divide(subtract(multiply(im_d, re_c), multiply(re_d, im_c)), divisor),
    )


def rounded_eighth(interval):
    lo, hi = (round(8*Q(x)) for x in interval)
    assert lo == hi
    return Q(lo, 8)


def outward(interval, scale=10**12):
    return [str(Q(floor(interval[0]*scale), scale)), str(Q(ceil(interval[1]*scale), scale))]


def result_at(height, h):
    filename = "field_model.json" if height == 203 else "field_model_204.json"
    data = load(filename)
    base = tuple(map(rounded_eighth, data["quadratic_log_derivative"]))
    if height == 204:
        assert base == tuple(map(Q, load("field_freeze_204.json")["slopes"]["base_only"]))
    quotients = model_log_derivative(data)
    analytic = tuple(tuple(map(Q, part)) for part in data["full_log_derivative"])
    for computed, factored, (lo, hi) in zip(quotients, analytic, LEAN_RECTANGLES[height]):
        assert Q(lo, 10000) <= computed[0] <= computed[1] <= Q(hi, 10000)
        assert computed[0] <= factored[0] <= factored[1] <= computed[1]
    d = [subtract(value, (b, b)) for value, b in zip(quotients, base)]
    sign = add(*(multiply(value, (hh, hh)) for value, hh in zip(d, h)))
    scaled = multiply(sign, (Q(8), Q(8)))
    assert sign[1] < 0 if height == 203 else sign[0] > 0
    return {
        "height": height,
        "model_sha256": sha256((HERE / filename).read_bytes()).hexdigest(),
        "rounded_base": list(map(str, base)),
        "full_log_derivative": list(map(outward, quotients)),
        "lean_rectangle_denominator": 10000,
        "lean_rectangle_numerators": [list(pair) for pair in LEAN_RECTANGLES[height]],
        "Re_d_times_conj_h": outward(sign),
        "minus_squared_residual_minus_plus_squared_residual": outward(scaled),
        "better_center_predictor": "base_minus_two_spires" if sign[1] < 0 else "base_plus_two_spires",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    spire = load("spire_predictor.json")
    h = tuple(Q(spire[f"predictor_{axis}"]["numerator"], spire[f"predictor_{axis}"]["denominator"])
              for axis in ("real", "imag"))
    assert h == (Q(-9, 8), Q(-5, 8))
    result = {
        "scope": "center residual only for the two affine predictors",
        "spire_h": list(map(str, h)),
        "method": "rational complex division from model coefficients and Cauchy derivative error E/rho",
        "tie": "the squared center residuals agree exactly when Re(d*conj(h))=0",
        "windows": [result_at(height, h) for height in (203, 204)],
    }
    path = HERE / "paired_paint_slopes.json"
    payload = json.dumps(result, indent=2)+"\n"
    if args.check:
        assert path.read_text(encoding="utf-8") == payload
    else:
        path.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")


if __name__ == "__main__":
    main()
