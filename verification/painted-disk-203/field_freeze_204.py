"""Freeze the five height-204 prediction slopes using only the quadratic center."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

from flint import acb, acb_poly, arb, ctx

from field_check_sextic_203 import (
    PRECISION, QUADRATURE_END, TERMS, complex_error, forms, rational_rectangle, theta_tail,
)


HERE = Path(__file__).resolve().parent


def quadratic_log_derivative():
    ctx.prec = PRECISION
    w = acb(arb(129)/256, 204)
    alpha = 2*arb.pi()/arb(23).sqrt()
    assert alpha > 1
    base = acb_poly(forms()[0])
    cutoff = arb(QUADRATURE_END).exp()
    q = (-alpha).exp()
    q_end = (-alpha*cutoff).exp()

    def nonderivative(u, _analytic):
        return base((-alpha*u.exp()).exp())*((w*u).exp()+((1-w)*u).exp())/2

    def derivative(u, _analytic):
        return base((-alpha*u.exp()).exp())*u*((w*u).exp()-((1-w)*u).exp())/2

    options = dict(abs_tol=arb("1e-171"), eval_limit=500000)
    raw = acb.integral(nonderivative, 0, QUADRATURE_END, **options)
    raw_derivative = acb.integral(derivative, 0, QUADRATURE_END, **options)
    assert raw.is_finite() and raw_derivative.is_finite()
    # The extra log(t) in the derivative is bounded by t, so the t^2 majorant
    # for the base becomes t^3. Incomplete elementary exponential moments
    # bound the two tails with alpha*n >= n.
    tail = theta_tail(alpha)+48*(cutoff**2+2*cutoff+2)*q_end/(1-q_end)
    derivative_tail = (768*q**(TERMS+1)/(1-q)
                       + 48*(cutoff**3+3*cutoff**2+6*cutoff+6)*q_end/(1-q_end))
    g = w*(1-w)
    value = raw+complex_error(tail.upper())-(arb(3)/2)/g
    value_derivative = raw_derivative+complex_error(derivative_tail.upper())+(arb(3)/2)*(1-2*w)/g**2
    assert not value.contains(0)
    return value_derivative/value


def rounded_eighth(pair):
    lo, hi = map(Fraction, pair)
    left, right = round(8*lo), round(8*hi)
    assert lo <= hi and left == right
    return Fraction(left, 8)


def freeze():
    enclosure = rational_rectangle(quadratic_log_derivative())
    base = [rounded_eighth(part) for part in enclosure]
    frozen = [Fraction(-9, 8), Fraction(-5, 8)]
    return {
        "center": ["129/256", "204"],
        "measuring_radius": "31/8192", "outer_model_radius": "63/16384",
        "source": "differentiated quadratic theta integral at center only",
        "precision_bits": PRECISION, "theta_terms": TERMS,
        "base_log_derivative": enclosure,
        "rounding_rule": "nearest multiple of 1/8 per component, ties to even",
        "spire_seed_height": 203,
        "rotation_rule": "of 1, i, -1, -i, choose the one with strictly smallest imaginary center reading",
        "weight_rule": "rotation * (1 - slope * (w - center))",
        "primary_comparison": ["base_minus_two_spires", "base_only"],
        "discovery_choice": "negative sign selected after the height-203 comparison",
        "slopes": {
            "constant": ["0", "0"],
            "frozen_spire": list(map(str, frozen)),
            "base_only": list(map(str, base)),
            "base_minus_two_spires": [str(b-2*h) for b, h in zip(base, frozen)],
            "base_plus_two_spires": [str(b+2*h) for b, h in zip(base, frozen)],
        },
        "full_field_204_boundary_samples_inspected_before_freeze": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = HERE / "field_freeze_204.json"
    result = freeze()
    serialized = json.dumps(result, indent=2) + "\n"
    if args.check:
        assert serialized == path.read_text(encoding="utf-8")
    else:
        with path.open("x", encoding="utf-8", newline="\n") as output:
            output.write(serialized)
    print(serialized, end="")


if __name__ == "__main__":
    main()
