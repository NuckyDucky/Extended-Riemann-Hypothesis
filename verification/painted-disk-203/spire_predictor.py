#!/usr/bin/env python3
"""Enclose the original spire logarithmic derivative and freeze its eighths."""

import argparse
from fractions import Fraction
import json

from flint import __version__, acb, arb, ctx, fmpq


CENTER_RE = Fraction(129, 256)
CENTER_IM = 203
FIELD_DISK_RADIUS = Fraction(31, 8192)
CAUCHY_RADIUS = Fraction(15, 512)


def ball(value):
    value = Fraction(value)
    return arb(fmpq(value.numerator, value.denominator))


def closed_interval(lower, upper):
    return arb(ball((lower + upper) / 2), ball((upper - lower) / 2))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def root_real_and_angle(height):
    angle = (-height / height.sinh()).acos()
    return height.cosh() * angle.sin(), angle


def first_level_residual(height):
    real, angle = root_real_and_angle(ball(height))
    return 2 * (angle + real) - 3 * arb.pi()


def first_upper_root():
    low, high = Fraction(1806, 1000), Fraction(1813, 1000)
    require(first_level_residual(low) < 0 < first_level_residual(high),
            "The original first quartet level is not bracketed")
    for _ in range(72):
        mid = (low + high) / 2
        sign = first_level_residual(mid)
        if sign < 0:
            low = mid
        elif sign > 0:
            high = mid
        else:
            raise ArithmeticError("Increase precision to separate a bisection sign")
    height = closed_interval(low, high)
    real, _ = root_real_and_angle(height)
    require(real > 0 and height > 0, "The root must be in the first quadrant")
    return acb(real, height), low, high


def rounded_eighth(enclosure):
    # The midpoint only nominates a grid point. Arb certifies that every
    # possible input is strictly within its nearest-eighth cell.
    numerator = round(float((8 * enclosure).mid()))
    center = Fraction(numerator, 8)
    half_width = Fraction(1, 16)
    require(enclosure > ball(center - half_width)
            and enclosure < ball(center + half_width),
            "The enclosure does not determine a unique nearest eighth")
    return {"numerator": numerator, "denominator": 8,
            "lower_rounding_boundary": str(center - half_width),
            "upper_rounding_boundary": str(center + half_width)}


def compute(bits):
    require(bits >= 128, "Use at least 128 bits for the 72-step root bracket")
    ctx.prec = bits
    root, low, high = first_upper_root()
    root_log = root.log()
    require(root_log.real > 0, "The leading root norm must exceed one")

    s_real = CENTER_RE / 2
    s_imag = Fraction(CENTER_IM, 2)
    r = CAUCHY_RADIUS
    require(Fraction(7, 32) <= s_real - r <= s_real + r <= Fraction(9, 32)
            and s_imag - r >= 100, "The Cauchy disk leaves the proved outer band")
    t = closed_interval(s_imag - r, s_imag + r)

    # The proved absolute remainder is 70 (t + 2) exp(11 t / 10).
    # Divide by |u_1^(-2s)| = exp(-2 Re(s) log|u_1| + 2t arg(u_1)),
    # and bound Re(s) above by 9/32 throughout the Cauchy disk.
    relative_error = 70 * (t + 2) * (
        (ball(Fraction(11, 10)) - 2 * root_log.imag) * t
        + ball(Fraction(9, 16)) * root_log.real
    ).exp()
    require(relative_error < 1, "First-root dominance does not ensure nonvanishing")

    # Cauchy bounds |e'(c/2)| by M/r. The factor 1/2 is from w = 2s.
    derivative_error = relative_error / (2 * ball(r) * (1 - relative_error))
    error_interval = closed_interval(-Fraction(1, 38), Fraction(1, 38))
    require(derivative_error < ball(Fraction(1, 38)),
            "The logarithmic derivative error does not fit the rational disk")
    slope_real = -root_log.real + error_interval
    slope_imag = -root_log.imag + error_interval
    real_bounds = (Fraction(-23, 20), Fraction(-109, 100))
    imag_bounds = (Fraction(-33, 50), Fraction(-3, 5))
    for enclosure, (lower, upper) in ((slope_real, real_bounds), (slope_imag, imag_bounds)):
        require(ball(lower) < enclosure < ball(upper),
                "The logarithmic derivative does not fit the stated rational rectangle")

    return {
        "method": "Arb on the original unit-coupling first root and its proved outer-band remainder",
        "python_flint": __version__,
        "precision_bits": bits,
        "target": {"center_real": str(CENTER_RE), "center_imag": str(CENTER_IM),
                   "radius": str(FIELD_DISK_RADIUS), "coordinate": "w=2s"},
        "first_root_height_bracket": [str(low), str(high)],
        "first_upper_root_arb": str(root),
        "first_upper_root_log_arb": str(root_log),
        "cauchy_radius_in_s": str(r),
        "relative_error_bound_arb": str(relative_error),
        "log_derivative_error_bound_arb": str(derivative_error),
        "log_derivative_error_rational_radius": "1/38",
        "log_derivative_real_interval": [str(value) for value in real_bounds],
        "log_derivative_imag_interval": [str(value) for value in imag_bounds],
        "rounding_rule": "nearest multiple of 1/8 per component, ties to even",
        "predictor_real": rounded_eighth(closed_interval(*real_bounds)),
        "predictor_imag": rounded_eighth(closed_interval(*imag_bounds)),
        "field_inputs": [],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=192)
    print(json.dumps(compute(parser.parse_args().bits), indent=2))
