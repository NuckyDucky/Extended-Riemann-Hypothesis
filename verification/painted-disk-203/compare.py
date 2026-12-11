"""Compare the frozen paint on the actual sextic using one certified field model."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from flint import acb, arb, ctx, fmpq


HERE = Path(__file__).resolve().parent
MESH = 4096


def number(value):
    value = Fraction(value)
    return arb(fmpq(value.numerator, value.denominator))


def decimal_interval(value):
    """Outward-rounded decimal endpoints, even when a value is near zero."""
    scale = 10**8
    low = int((value.lower() * scale).floor().unique_fmpz())
    high = int((value.upper() * scale).ceil().unique_fmpz())
    return [f'{Fraction(v, scale).numerator}/{Fraction(v, scale).denominator}' for v in (low, high)]


def value_at(coefficients, z):
    value = acb(0)
    for coefficient in reversed(coefficients):
        value = value * z + coefficient
    return value


def one_norm(z):
    return abs(z.real) + abs(z.imag)


def rounded_eighth(enclosure):
    lo, hi = (Fraction(str(endpoint)) for endpoint in enclosure)
    a, b = round(8 * lo), round(8 * hi)
    if a != b or lo > hi:
        raise ArithmeticError('Refine the base slope before selecting an eighth')
    return Fraction(a, 8)


def compare(field, spire, height):
    ctx.prec = 192
    if (field['center'] != ['129/256', str(height)] or field['radius'] != '63/16384'
            or field['scale'] != 'G=10^414*F' or spire['target']['center_imag'] != '203'):
        raise ValueError('Wrong center, field scaling, model radius or frozen spire seed')
    radius, outer = number('31/8192'), number('63/16384')
    model = [acb(number(x), number(y)) for x, y in field['coefficients']]
    error = number(field['uniform_error'])
    if len(model) < 2 or error < 0:
        raise ValueError('A center and a linear coefficient with a nonnegative error are required')
    uncertainty = arb(0, error)
    center = model[0] + acb(uncertainty, uncertainty)
    if not abs(center) > 0:
        raise ArithmeticError('Center enclosure contains zero')
    derivative_error = arb(0, (error / outer).upper())
    derivative = model[1] + acb(derivative_error, derivative_error)
    slopes = []
    for axis in ('real', 'imag'):
        part = spire['predictor_' + axis]
        slopes.append(Fraction(part['numerator'], part['denominator']))
    slope = acb(*map(number, slopes))
    quadrants = [acb(1), acb(0, 1), acb(-1), acb(0, -1)]
    rotations = [q for q in quadrants if all(q == p or (q * center).imag < (p * center).imag for p in quadrants)]
    if len(rotations) != 1:
        raise ArithmeticError('Refine the field center to resolve the common rotation')
    rotation = rotations[0]
    arms = {'constant': acb(0), 'frozen_spire': slope}
    if 'quadratic_log_derivative' in field:
        intervals = field['quadratic_log_derivative']
        if isinstance(intervals, dict):
            intervals = [intervals['real'], intervals['imag']]
        base = acb(*(number(rounded_eighth(v)) for v in intervals))
        arms.update(base_only=base, base_plus_two_spires=base + 2 * slope,
                    base_minus_two_spires=base - 2 * slope)
    if height == 204:
        freeze = json.loads((HERE/'field_freeze_204.json').read_text())
        fixed_arms = {name: acb(*map(number, coordinates)) for name, coordinates in freeze['slopes'].items()}
        if (arms != fixed_arms or freeze['primary_comparison'] != ['base_minus_two_spires', 'base_only']):
            raise ArithmeticError('Held-out arms must match the independently frozen center predictions')
        arms = fixed_arms

    field_bound = sum(abs(a) * outer**k for k, a in enumerate(model)) + error
    results = {}
    maxima = {name: [None, None, None] for name in arms}
    # The bound for the weighted model's derivative controls change along an arc.
    # Adjacent rational quarter-arc parameters differ by 1/m; |dz/dt| <= 2r.
    derivative_bounds = {}
    for name, h in arms.items():
        coeff = [rotation * model[0]]
        coeff += [rotation * (model[j] - h * model[j-1]) for j in range(1, len(model))]
        coeff += [-rotation * h * model[-1]]
        derivative_bounds[name] = sum(k * abs(a) * radius**(k-1) for k, a in enumerate(coeff) if k)
    for j in range(MESH + 1):
        t = acb(0, arb(j)/MESH)
        arc = radius * (1+t)/(1-t)
        for quarter in quadrants:
            z = quarter * arc
            sample = value_at(model, z)
            for name, h in arms.items():
                weight = rotation * (1-h*z)
                proj = (weight * sample).imag
                tests = [proj + one_norm(weight)*error, proj, proj - abs(weight)*error]
                for k, test in enumerate(tests):
                    prior = maxima[name][k]
                    maxima[name][k] = test if prior is None else prior.max(test)
    for name, h in arms.items():
        max_with_error, max_model, sample_lower = maxima[name]
        coefficient_bound = one_norm(rotation) + one_norm(rotation*h)*outer
        mesh_cost = 124 * coefficient_bound * field_bound / MESH
        arc_cost = derivative_bounds[name] * 2 * radius / MESH
        continuous_upper = max_model + arc_cost + abs(rotation)*(1 + abs(h)*radius)*error
        results[name] = {
            'slope_re': decimal_interval(h.real), 'slope_im': decimal_interval(h.imag),
            'center_derivative_magnitude': decimal_interval(abs(derivative-h*center)),
            'mesh_allowance': decimal_interval(mesh_cost),
            'archived_formula_margin': decimal_interval(-max_with_error - mesh_cost),
            'continuous_margin_enclosure': [decimal_interval(-continuous_upper)[0], decimal_interval(-sample_lower)[1]],
        }
    field_slope = derivative / center
    return {'field_center_height': height, 'spire_seed_height': 203,
            'scale': '10^414 times the original field reading', 'subintervals_per_quarter': MESH,
            'rotation': ['1','i','-1','-i'][quadrants.index(rotation)],
            'field_log_derivative_re': decimal_interval(field_slope.real),
            'field_log_derivative_im': decimal_interval(field_slope.imag), 'comparisons': results}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare against the saved result')
    parser.add_argument('--height', type=int, choices=(203,204), default=203)
    args = parser.parse_args()
    suffix = '' if args.height == 203 else '_204'
    result = compare(json.loads((HERE/f'field_model{suffix}.json').read_text()),
                     json.loads((HERE/'spire_predictor.json').read_text()), args.height)
    if args.check and result != json.loads((HERE/f'comparison{suffix}.json').read_text()):
        raise SystemExit('Rerun disagrees with the saved comparison')
    print(json.dumps(result, indent=2))
