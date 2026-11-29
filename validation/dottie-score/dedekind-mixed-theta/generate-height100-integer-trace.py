"""Generate the exact-integer witness for the 64-panel height-100 disk."""

import argparse
import re
from decimal import Decimal, localcontext
from math import factorial
from pathlib import Path


SOURCE = Path(__file__).resolve().parent
PANELS = 64
PANELS_PER_BLOCK = 2
BLOCKS_PER_FILE = 4
DEGREES = 64
GRID = 2**320
SAVED_GRID = 2**384
PHASES = ((-1, 400), (-3, -400), (-4, 0))
COMBINATIONS = (2, -1)


def multiply_scaled(left, right, denominator):
    a, b = left
    c, d = right
    return (a * c - b * d) // denominator, (a * d + b * c) // denominator


def fixed_point_exp(argument, denominator, squarings):
    denominator *= 2**squarings
    term = (GRID, 0)
    real, imaginary = 0, 0
    for degree in range(1, 81):
        real += term[0]
        imaginary += term[1]
        term = multiply_scaled(argument, term, denominator * degree)
    result = (real, imaginary)
    for _ in range(squarings):
        result = multiply_scaled(result, result, GRID)
    return result


def theta_value(heat, coefficients):
    clipped = max(0, min(GRID, heat))
    value = 0
    for coefficient in reversed(coefficients):
        value = coefficient * GRID + clipped * value // GRID
    return value


def read_data():
    table = (SOURCE / "Chebyshev96ExactPanel.lean").read_text(encoding="utf-8")
    node_scale = int(re.search(r"def chebyshev96NodeDenominator : ℕ :=\s*(\d+)", table)[1])
    weight_scale = int(re.search(r"def chebyshev96WeightDenominator : ℕ :=\s*(\d+)", table)[1])
    half = [tuple(map(int, row)) for row in re.findall(r"^  \((\d+), (\d+)\),?$", table, re.M)]
    if len(half) != 48:
        raise ValueError("Expected 48 positive-side nodes")
    nodes = half + [(-x, w) for x, w in reversed(half)]
    theta_scale = (SOURCE / "Discriminant23ThetaScale320.lean").read_text(encoding="utf-8")
    alpha = int(re.search(r"def discriminant23ThetaScale320Numerator : ℕ :=\s*(\d+)", theta_scale)[1])
    theta = (SOURCE / "Discriminant23Height100Theta.lean").read_text(encoding="utf-8")
    coefficients = tuple([int(n) for n in re.findall(r"\d+", re.search(
        rf"def {name}Coefficients : Array ℕ := #\[(.*?)\]", theta, re.S)[1])]
        for name in ("principal", "other"))
    if any(len(series) != 201 for series in coefficients):
        raise ValueError("Expected 201 cutoff coefficients for each theta series")
    saved = (SOURCE / "Height100ExactDiskData.lean").read_text(encoding="utf-8")
    saved = saved.split("def height100TaylorTable ", 1)[1].split("]", 1)[0]
    values = [tuple(map(int, pair)) for pair in re.findall(r"⟨(-?\d+),\s*(-?\d+)⟩", saved)]
    if len(values) != 2 * DEGREES:
        raise ValueError(f"Expected {2 * DEGREES} saved coefficients, found {len(values)}")
    return nodes, node_scale, weight_scale, alpha, coefficients, values


def compute_trace(nodes, node_scale, alpha, coefficients):
    node_denominator = 2 * PANELS * node_scale

    def phase_seed(x):
        offset = 5 * (node_scale + x)
        return tuple(fixed_point_exp((a * offset, b * offset), 4 * node_denominator, 4)
                     for a, b in PHASES)

    start = [phase_seed(x) for x, _ in nodes]
    step = phase_seed(node_scale)
    phases = start
    panels = []
    for _ in range(PANELS):
        panel = []
        for triple in phases:
            exp_node = GRID * GRID // abs(triple[2][0])
            heat = fixed_point_exp((-alpha * exp_node, 0), GRID * GRID, 10)[0]
            panel.append((triple, exp_node, heat, *(theta_value(heat, a) for a in coefficients)))
        panels.append(panel)
        phases = [tuple(multiply_scaled(a, b, GRID) for a, b in zip(step, triple)) for triple in phases]
    return start, step, panels


def compute_blocks(nodes, node_scale, weight_scale, panels):
    node_denominator = 2 * PANELS * node_scale
    denominators = [4 * PANELS * weight_scale * GRID**3 * node_denominator**k * factorial(k)
                    for k in range(DEGREES)]
    blocks = []
    for first in range(0, PANELS, PANELS_PER_BLOCK):
        sums = [[0, 0, 0, 0] for _ in range(DEGREES)]
        for p in range(first, first + PANELS_PER_BLOCK):
            for (x, weight), row in zip(nodes, panels[p]):
                node = 5 * ((2 * p + 1) * node_scale + x)
                (plus, minus, _), exp_node, _, principal, other = row
                base, character = [5 * weight * exp_node * (principal + b * other) for b in COMBINATIONS]
                power = 1
                for k, total in enumerate(sums):
                    sign = 1 if k % 2 == 0 else -1
                    real = power * (plus[0] + sign * minus[0])
                    imaginary = power * (plus[1] + sign * minus[1])
                    total[0] += real * base
                    total[1] += imaginary * base
                    total[2] += real * character
                    total[3] += imaginary * character
                    power *= node
        blocks.append([((a * SAVED_GRID // d, b * SAVED_GRID // d),
                        (c * SAVED_GRID // d, e * SAVED_GRID // d))
                       for (a, b, c, e), d in zip(sums, denominators)])
    return blocks


def verify_blocks(blocks, saved):
    maximum = 0
    for k in range(DEGREES):
        for j, b in enumerate(COMBINATIONS):
            total = tuple(sum(block[k][j][coord] for block in blocks) for coord in range(2))
            difference = sum(abs(x - y) for x, y in zip(total, saved[2 * k + j]))
            if difference * 10**74 > SAVED_GRID:
                raise ValueError(f"Degree {k}, class {b} misses the dyadic comparison")
            maximum = max(maximum, difference)
    return maximum


def gaussian_literal(value):
    return f"⟨{value[0]}, {value[1]}⟩"


def phases_literal(triple):
    return "⟨" + ", ".join(map(gaussian_literal, triple)) + "⟩"


def trace_literal(row):
    phases, *values = row
    return f"⟨{phases_literal(phases)}, {', '.join(map(str, values))}⟩"


def write_candidates(directory, start, step, panels, blocks):
    directory.mkdir(parents=True, exist_ok=True)
    preamble = "import Discriminant23GaussArithmetic\n\nnamespace FieldTarget\n\n"
    seeds = preamble + "def height100InitialPhaseData : Array GaussPhaseTriple := #[\n"
    seeds += "".join(f"  {phases_literal(triple)},\n" for triple in start)
    seeds += f"]\n\ndef height100ArchivedPhaseStep : GaussPhaseTriple :=\n  {phases_literal(step)}\n"
    (directory / "Seeds.lean").write_text(seeds + "\nend FieldTarget\n", encoding="utf-8")
    for first in range(0, len(blocks), BLOCKS_PER_FILE):
        lines = [preamble]
        for g in range(first, first + BLOCKS_PER_FILE):
            lines.append(f"def height100TraceData{g:02d} : Array (Array GaussPanelTrace) := #[\n")
            lower = g * PANELS_PER_BLOCK
            for panel in panels[lower : lower + PANELS_PER_BLOCK]:
                lines.append("  #[\n")
                lines.extend(f"    {trace_literal(row)},\n" for row in panel)
                lines.append("  ],\n")
            lines.append(f"]\n\ndef height100BlockData{g:02d} : Array (GaussianInt × GaussianInt) := #[\n")
            lines.extend(f"  ({gaussian_literal(a)}, {gaussian_literal(b)}),\n" for a, b in blocks[g])
            lines.append("]\n\n")
        lines.append("end FieldTarget\n")
        (directory / f"Panels{first // BLOCKS_PER_FILE:02d}.lean").write_text("".join(lines), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="Write the witness data modules here")
    args = parser.parse_args()
    nodes, d, b, alpha, coefficients, saved = read_data()
    start, step, panels = compute_trace(nodes, d, alpha, coefficients)
    blocks = compute_blocks(nodes, d, b, panels)
    maximum = verify_blocks(blocks, saved)
    with localcontext() as context:
        context.prec = 12
        print(f"{2 * DEGREES} integer candidates. Maximum L1 discrepancy: "
              f"{Decimal(maximum) / Decimal(SAVED_GRID):.5E}")
    if args.emit is not None:
        write_candidates(args.emit, start, step, panels, blocks)


if __name__ == "__main__":
    main()
