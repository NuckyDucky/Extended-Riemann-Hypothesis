"""Reproduce the coefficient table and cover at 33 or diagnose the same mesh at 34."""

import argparse
from fractions import Fraction
import json
from math import ceil, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "height32-class-count"))
from generate_height32_cover import SCALE, find_cover, high_precision_tables, polynomial_box, table_source


def analytic_allowance(height):
    outer = ceil(Fraction(3 * (height + 1), 4))
    inner = ceil(Fraction(height + 1, 4))
    error = (Fraction(1, 10**23)
             + 20880 * Fraction(11, 4)**outer * Fraction(1, 6)**48
             + 6960 * Fraction(11, 4)**inner / 10**30
             + 8352 * 2 * Fraction(5, 2)**36 / factorial(36))
    return outer, inner, ceil(SCALE * error)


def diagnose(values, height, outer, inner, margin):
    passing, failing = -1, margin
    while passing + 1 < failing:
        test = (passing + failing) // 2
        try:
            find_cover(values, height - 1, test)
        except ValueError:
            failing = test
        else:
            passing = test
    points = {}
    for y in (32 * height - 16, 32 * height):
        real, _ = polynomial_box(values[height], height, False, (16, 16, y, y))
        points[str(Fraction(y, 32))] = real
    return {
        "ceiling": height, "units": "1e-24", "outer": outer, "inner": inner,
        "provedIntegerAllowance": margin, "largestPassingSearchAllowance": None if passing < 0 else passing,
        "firstFailingSearchAllowance": failing, "valuePolynomialRealIntervalsOnCriticalLine": points,
        "meaning": "The interval is for the degree-35 covering polynomial. The analytic allowance must be added to enclose the actual reading.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="dedekind-mixed-theta source directory")
    parser.add_argument("out", type=Path)
    parser.add_argument("--height", type=int, choices=(33, 34), default=33)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    height = args.height
    outer, inner, margin = analytic_allowance(height)
    _, lower = high_precision_tables(args.source, height - 1)
    weights, upper = high_precision_tables(args.source, height)
    values = {height - 1: lower, height: upper}
    try:
        cells = find_cover(values, height - 1, margin)
    except ValueError:
        if height != 34:
            raise
        report = diagnose(values, height, outer, inner, margin)
        name = f"diagnostic-{height}"
    else:
        name = f"cells-{height}"
        report = {"ceiling": height, "outer": outer, "inner": inner, "margin": margin, "cells": cells}
        (args.out / f"Gauss23Height32HiValues{height}.lean").write_text(
            table_source(height, upper, weights), encoding="utf-8")
    (args.out / f"{name}.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
