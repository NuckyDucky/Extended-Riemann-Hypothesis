"""Run with python-flint to enclose J without computing the original Z first."""

import json
from fractions import Fraction
from math import factorial
from pathlib import Path

from flint import acb, arb, ctx


ctx.prec = 224
LOW, HIGH = -144, 5


def mellin_kernel(s, terms=None):
    """M(s) in y = log(sqrt(t)) coordinates, including both integration tails."""
    sigma = s.real
    assert sigma >= 0 and sigma < 1

    def integrand(y, analytic):
        x = y.exp()
        decay = (-2 * x).exp()
        a = 4 * x**2 * decay / (1 + decay)**2
        if analytic and not (1 + a).real > 0:
            return acb("nan")
        if terms is None:
            kernel = a.log1p()
        else:
            ratio = a / (a + 2)
            kernel = sum((2 * ratio ** (2 * k + 1) / (2 * k + 1) for k in range(terms)), acb(0))
        return 2 * (-2 * s * y).exp() * kernel

    tolerance = arb(2) ** -141
    finite = sum(
        (acb.integral(integrand, left, left + 1, abs_tol=tolerance,
                      rel_tol=tolerance, eval_limit=10000)
         for left in range(LOW, HIGH)),
        acb(0),
    )

    # At the lower end log(1+x² sech² x) ≤ x². At the upper end the
    # absolute integrand in x is at most 8 x exp(-2x), since sigma ≥ 0.
    cutoff = arb(HIGH).exp()
    lower = (2 * (1 - sigma) * LOW).exp() / (1 - sigma)
    upper = (4 * cutoff + 2) * (-2 * cutoff).exp()
    radius = (lower + upper).upper()
    result = finite + acb(arb(0, radius), arb(0, radius))
    assert result.is_finite()
    return result


def correction(s, terms=None):
    pi = arb.pi()
    return s * (pi * s).sin() / pi * mellin_kernel(s, terms)


def determinant_traces(coefficients):
    """Read -n[v^n]log(det(v)) by coefficient comparison in -v det'/det."""
    traces = [Fraction(0)]
    for n in range(1, len(coefficients)):
        traces.append(
            -n * coefficients[n]
            - sum(coefficients[k] * traces[n - k] for k in range(1, n))
        )
    return traces[1:]


def main():
    zero = acb.zeta_zero(1) / 2
    cases = {
        "quarter_real": acb(arb(1) / 4),
        "half_real": acb(arb(1) / 2),
        "first_ordinary_zero_halved": zero,
        "one_hundredth_right_of_first": zero + arb(1) / 100,
    }
    rows = {}
    for label, s in cases.items():
        j = correction(s)
        assert j.real.rad() < arb("1e-28") and j.imag.rad() < arb("1e-28")
        rows[label] = {"s": str(s), "J": str(j), "abs_J": str(abs(j))}
        print(label, j.str(15), flush=True)
    second = 2 * mellin_kernel(acb(0))
    assert second.real > 0 and second.real.rad() < arb("1e-28")
    rows["second_derivative_at_origin"] = str(second)

    half_j = correction(acb(arb(1) / 2)).real
    lower = 2 * (arb(3) / 2).log() / arb.pi()
    upper = 1 / arb.pi()
    assert lower < half_j < upper
    rows["half_real_bounds"] = {"lower": str(lower), "upper": str(upper)}

    quarter = acb(arb(1) / 4)
    quarter_j = correction(quarter).real
    relative_error = (quarter_j - correction(quarter, terms=4).real) / quarter_j
    assert 0 < relative_error < arb(25) ** -4
    pi = arb.pi()
    absolute_error = abs(correction(zero) - correction(zero, terms=8))
    absolute_bound = abs(zero * (pi * zero).sin() / pi) * arb(25) ** -8 * mellin_kernel(quarter).real
    assert absolute_error < absolute_bound
    rows["positive_series_checks"] = {
        "quarter_real_four_terms_relative_error": str(relative_error),
        "quarter_real_four_terms_relative_bound": str(arb(25) ** -4),
        "first_zero_halved_eight_terms_absolute_error": str(absolute_error),
        "first_zero_halved_eight_terms_absolute_bound": str(absolute_bound),
    }

    # Read the actual traces separately from cos²(sqrt(v)) and cos²(sqrt(v)) - v.
    reference = [Fraction(1)] + [
        Fraction((-4) ** n, 2 * factorial(2 * n)) for n in range(1, 7)
    ]
    coupled = reference.copy()
    coupled[1] -= 1
    moments = [
        z - r for z, r in zip(determinant_traces(coupled), determinant_traces(reference))
    ]
    assert moments[:4] == [1, 3, 6, Fraction(503, 45)]
    rows["integer_moments_one_through_six"] = [str(moment) for moment in moments]
    Path(__file__).with_name("correction_values.json").write_text(
        json.dumps(rows, indent=2) + "\n", encoding="utf8"
    )


if __name__ == "__main__":
    main()
