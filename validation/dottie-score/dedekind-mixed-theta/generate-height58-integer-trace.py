"""Generate integer witnesses for the height-58 Taylor coefficient enclosures."""

import argparse
import math
import re
from decimal import Decimal, localcontext
from pathlib import Path


SOURCE = Path(__file__).resolve().parent
PANELS = 128
PANELS_PER_BLOCK = 4
BLOCKS_PER_FILE = 8
DEGREES = 48
RULE_DENOMINATOR = 10**80
NODE_DENOMINATOR = 2 * PANELS * RULE_DENOMINATOR
GRID = 2**256
SAVED_GRID = 2**320
THETA_SCALE_DENOMINATOR = 2**240
PHASES = ((-1, 232), (-3, -232), (-4, 0))
CLASS_WEIGHTS = (2, -1)


def multiply(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def divide(a, denominator):
    return a[0] // denominator, a[1] // denominator


def phase_seed(a, b, node_numerator):
    offset = 5 * (RULE_DENOMINATOR + node_numerator)
    argument = (a * offset, b * offset)
    denominator = 4 * NODE_DENOMINATOR * 2**3
    term = (GRID, 0)
    total = (0, 0)
    for degree in range(1, 65):
        total = (total[0] + term[0], total[1] + term[1])
        term = divide(multiply(argument, term), denominator * degree)
    for _ in range(3):
        total = divide(multiply(total, total), GRID)
    return total


def heat_value(positive_exp, theta_scale):
    numerator = -theta_scale * positive_exp
    denominator = THETA_SCALE_DENOMINATOR * GRID * 2**10
    term = GRID
    total = 0
    for degree in range(1, 65):
        total += term
        term = numerator * term // (denominator * degree)
    for _ in range(10):
        total = total * total // GRID
    return total


def theta_coefficients(principal):
    cutoff = 128
    bound = math.isqrt(10 * cutoff // 9)
    coefficients = [0] * (cutoff + 1)
    for x in range(-bound, bound + 1):
        for y in range(-bound, bound + 1):
            norm = x * x + x * y + 6 * y * y if principal else 2 * x * x + x * y + 3 * y * y
            if (x != 0 or y != 0) and 0 <= norm <= cutoff:
                coefficients[norm] += 1
    return coefficients


def theta_value(heat, coefficients):
    clipped = max(0, min(GRID, heat))
    value = 0
    for coefficient in reversed(coefficients):
        value = coefficient * GRID + clipped * value // GRID
    return value


def read_data():
    table = (SOURCE / "Gauss24RefinedTable.lean").read_text(encoding="utf-8-sig")
    table = table.split("def gauss24RefinedTable ", 1)[1].split("]", 1)[0]
    nodes = [tuple(map(int, pair)) for pair in re.findall(r"\((-?\d+),\s*(\d+)\)", table)]
    if len(nodes) != 24:
        raise ValueError(f"Expected 24 quadrature nodes, found {len(nodes)}")

    scale = (SOURCE / "Discriminant23ThetaScaleFine.lean").read_text(encoding="utf-8-sig")
    theta_scale = int(re.search(r"def refinedThetaScaleNumerator : ℕ :=\s*(\d+)", scale)[1])

    saved = (SOURCE / "Height58RefinedDiskData.lean").read_text(encoding="utf-8-sig")
    saved = saved.split("def height58RefinedTaylorData ", 1)[1].split("]", 1)[0]
    values = [tuple(map(int, pair)) for pair in re.findall(r"⟨(-?\d+),\s*(-?\d+)⟩", saved)]
    if len(values) != 2 * DEGREES:
        raise ValueError(f"Expected {2 * DEGREES} saved coefficients, found {len(values)}")
    return nodes, theta_scale, values


def compute_trace(nodes, theta_scale):
    start = [tuple(phase_seed(a, b, x) for a, b in PHASES) for x, _ in nodes]
    step = tuple(phase_seed(a, b, RULE_DENOMINATOR) for a, b in PHASES)
    principal = theta_coefficients(True)
    other = theta_coefficients(False)
    phases = start
    panels = []
    for _ in range(PANELS):
        panel = []
        for triple in phases:
            positive_exp = GRID * GRID // abs(triple[2][0])
            heat = heat_value(positive_exp, theta_scale)
            panel.append((triple, positive_exp, heat, theta_value(heat, principal), theta_value(heat, other)))
        panels.append(panel)
        phases = [tuple(divide(multiply(s, t), GRID) for s, t in zip(step, triple)) for triple in phases]
    return start, step, panels


def coefficient_blocks(nodes, panels):
    weight_denominator = 4 * PANELS * RULE_DENOMINATOR
    denominator = [
        weight_denominator * GRID**3 * NODE_DENOMINATOR**k * math.factorial(k)
        for k in range(DEGREES)
    ]
    blocks = []
    for first in range(0, PANELS, PANELS_PER_BLOCK):
        sums = [[0] * 4 for _ in range(DEGREES)]
        for p in range(first, first + PANELS_PER_BLOCK):
            for (x, weight), row in zip(nodes, panels[p]):
                node = 5 * ((2 * p + 1) * RULE_DENOMINATOR + x)
                (plus, minus, _), positive_exp, _, principal, other = row
                amplitude = [5 * weight * positive_exp * (principal + b * other) for b in CLASS_WEIGHTS]
                power = 1
                for k, (re_total, im_total, re_character, im_character) in enumerate(sums):
                    sign = 1 if k % 2 == 0 else -1
                    real = power * (plus[0] + sign * minus[0])
                    imag = power * (plus[1] + sign * minus[1])
                    sums[k] = [
                        re_total + real * amplitude[0], im_total + imag * amplitude[0],
                        re_character + real * amplitude[1], im_character + imag * amplitude[1],
                    ]
                    power *= node
        blocks.append([
            ((a * SAVED_GRID // d, b * SAVED_GRID // d), (c * SAVED_GRID // d, e * SAVED_GRID // d))
            for (a, b, c, e), d in zip(sums, denominator)
        ])
    return blocks


def verify_candidate_blocks(blocks, saved):
    maximum = 0
    for k in range(DEGREES):
        for j in range(2):
            total = tuple(sum(block[k][j][coord] for block in blocks) for coord in range(2))
            expected = saved[2 * k + j]
            difference = sum(abs(x - y) for x, y in zip(total, expected))
            if difference * 10**52 > SAVED_GRID:
                raise ValueError(f"Degree {k}, class {CLASS_WEIGHTS[j]} misses the dyadic comparison")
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
    seeds = [preamble, "def height58ArchivedInitialPhases : Array GaussPhaseTriple := #[\n"]
    seeds.extend(f"  {phases_literal(triple)},\n" for triple in start)
    seeds.append(f"]\n\ndef height58ArchivedPhaseStep : GaussPhaseTriple :=\n  {phases_literal(step)}\n")
    (directory / "Seeds.lean").write_text("".join(seeds) + "\nend FieldTarget\n", encoding="utf-8")
    for first in range(0, len(blocks), BLOCKS_PER_FILE):
        lines = [preamble]
        for group in range(first, first + BLOCKS_PER_FILE):
            lines.append(f"def height58TraceData{group:02d} : Array (Array GaussPanelTrace) := #[\n")
            lower = group * PANELS_PER_BLOCK
            for panel in panels[lower : lower + PANELS_PER_BLOCK]:
                lines.append("  #[\n")
                lines.extend(f"    {trace_literal(row)},\n" for row in panel)
                lines.append("  ],\n")
            lines.append(
                f"]\n\ndef height58CoefficientData{group:02d} : Array (GaussianInt × GaussianInt) := #[\n"
            )
            lines.extend(f"  ({gaussian_literal(a)}, {gaussian_literal(b)}),\n" for a, b in blocks[group])
            lines.append("]\n\n")
        lines.append("end FieldTarget\n")
        (directory / f"Panels{first // BLOCKS_PER_FILE:02d}.lean").write_text(
            "".join(lines), encoding="utf-8"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="Write the candidate Lean data modules here")
    args = parser.parse_args()
    nodes, theta_scale, saved = read_data()
    start, step, panels = compute_trace(nodes, theta_scale)
    blocks = coefficient_blocks(nodes, panels)
    maximum = verify_candidate_blocks(blocks, saved)
    with localcontext() as context:
        context.prec = 12
        error = Decimal(maximum) / Decimal(SAVED_GRID)
        print(f"{2 * DEGREES} exact integer comparisons passed. Maximum L1 discrepancy: {error:.5E}")
    if args.emit is not None:
        write_candidates(args.emit, start, step, panels, blocks)


if __name__ == "__main__":
    main()
