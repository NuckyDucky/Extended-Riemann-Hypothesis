"""Reproduce the actual discriminant -23 sextic enclosure with python-flint 0.8.0.

Run python field_check_sextic_203.py [--height 203|204] [--check]. Values tagged scaled are for
G = 10**414 F, with F the native mixed-theta completion in
DedekindDiscriminant23DottieReading.discriminant23_completedReading_eq_classProduct.
The native weighted-certificate premises follow by P_F = 10**-414 P_G and
W_F = 10**414 W_G. B and E scale like F, C like W, and D is invariant.
"""
import argparse
import json
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path

from flint import acb, acb_poly, arb, ctx


HERE = Path(__file__).resolve().parent
PRECISION = 704
NORMALIZATION = 10**414
TERMS = 312
SAMPLES = 256
MAX_DFT_INDEX = 192
MODEL_DEGREE = 12
MODEL_DENOMINATOR = 2**192
WEIGHT_DENOMINATOR = 2**80
MESH_PER_QUARTER = 2048
QUADRATURE_END = 6
I = acb(0, 1)


def forms():
    # Both Q >= (x^2+y^2)/2, so the integer rectangle is exhaustive.
    extent = isqrt(2*TERMS)
    principal = [0]*(TERMS+1)
    other = [0]*(TERMS+1)
    for y in range(-extent, extent+1):
        for x in range(-extent, extent+1):
            a, b = x*x+x*y+6*y*y, 2*x*x+x*y+3*y*y
            if 0 < a <= TERMS:
                principal[a] += 1
            if 0 < b <= TERMS:
                other[b] += 1
    return ([a+2*b for a, b in zip(principal, other)],
            [a-b for a, b in zip(principal, other)])


def theta_tail(alpha):
    # Each norm n has at most 16n lattice points per form; coefficients <=48n.
    # For -2 <= Re(w) <= 3 the folded weight in dt is <= t^2 for t>=1.
    # Integrating t^2 exp(-alpha*n*t) on [1,infty) gives at most 5e^(-alpha*n)/n.
    q = (-alpha).exp()
    return (240*q**(TERMS+1)/(1-q)).upper()


def complex_error(allowance):
    return acb(arb(0, allowance), arb(0, allowance))


def corrected_factors(w, a, c, allowance):
    error = complex_error(allowance)
    return a+error-(arb(3)/2)/(w*(1-w)), c+error


class GammaSum:
    def __init__(self, alpha, coefficients, allowance):
        summed, differenced = coefficients
        self.rows = [(acb(alpha*n), acb(alpha*n).log(), a, b)
                     for n, (a, b) in enumerate(zip(summed, differenced)) if n and (a or b)]
        self.allowance = allowance

    def factors(self, w):
        a = c = acb(0)
        mirror = 1-w
        for x, log_x, summed, differenced in self.rows:
            fold = (x.gamma_upper(w)*(-w*log_x).exp() +
                    x.gamma_upper(mirror)*(-mirror*log_x).exp())/2
            a += summed*fold
            c += differenced*fold
        factors = corrected_factors(w, a, c, self.allowance)
        assert all(value.is_finite() for value in factors)
        return factors


def quadrature(w, alpha, coefficients, allowance):
    # Independent evaluation in u=log(t), using acb.integral instead of gamma.
    cutoff = arb(QUADRATURE_END).exp()
    q = (-alpha*cutoff).exp()
    beyond = 48*(cutoff**2+2*cutoff+2)*q/(1-q)
    values = []
    for entries in coefficients:
        poly = acb_poly(entries)

        def integrand(u, _analytic):
            q_u = (-alpha*u.exp()).exp()
            return poly(q_u)*((w*u).exp()+((1-w)*u).exp())/2

        result = acb.integral(integrand, 0, QUADRATURE_END, abs_tol=arb("1e-171"),
                              eval_limit=500000)
        assert result.is_finite()
        values.append(result)
    a, c = corrected_factors(w, *values, (allowance+beyond).upper())
    return 8*a*c*c


def rational_midpoint(z, denominator):
    def round_component(x):
        n = (x.mid()*denominator+arb(1)/2).floor().unique_fmpz()
        assert n is not None
        return arb(n)/denominator
    return acb(round_component(z.real), round_component(z.imag))


def polynomial_bound(coeffs, radius, l1=False):
    sizes = (abs(x.real)+abs(x.imag) if l1 else abs(x) for x in coeffs)
    return sum((size*radius**k for k, size in enumerate(sizes)), arb(0))


def upper(value, denominator=10**50):
    numerator = (value*denominator).upper().ceil().unique_fmpz()
    assert numerator is not None
    return [str(numerator), str(denominator)]


def lower(value, denominator=10**50):
    numerator = (value*denominator).lower().floor().unique_fmpz()
    assert numerator is not None
    return [str(numerator), str(denominator)]


def rectangle(z, denominator=10**38):
    return {part: [lower(value, denominator)[0], upper(value, denominator)[0]]
            for part, value in (("real", z.real), ("imag", z.imag))} | {"denominator": str(denominator)}


def rational_rectangle(z, denominator=10**33):
    return [["/".join(lower(value, denominator)), "/".join(upper(value, denominator))]
            for value in (z.real, z.imag)]


def encode_coeffs(coefficients, denominator):
    result = []
    for z in coefficients:
        ns = [(component*denominator).unique_fmpz() for component in (z.real, z.imag)]
        assert None not in ns
        result.append(list(map(str, ns)))
    return {"denominator": str(denominator), "numerators": result}


def model(evaluate_factors, center, at_center, rho, enclosing_radius):
    outer = arb(2)
    sample = arb(1)/32
    # On |w-center|<=2, Re(w) in [-2,3], Im(w)>=201, and both folds
    # are <=240 by the same t^2 estimate and sum(q^n)<1. The rational
    # pole term is <1, so |F|<8*241*240^2<2^30. This is for F, before scaling.
    outer_bound = arb(NORMALIZATION)*2**30
    roots = [(2*arb.pi()*I*j/SAMPLES).exp() for j in range(SAMPLES)]
    factor_data = [evaluate_factors(center+sample*v) for v in roots]
    data = [NORMALIZATION*8*a*c*c for a, c in factor_data]
    discrete = [sum((data[j]*roots[(-j*k)%SAMPLES] for j in range(SAMPLES)), acb(0))/SAMPLES
                for k in range(MAX_DFT_INDEX+1)]
    polynomial = [rational_midpoint(c, MODEL_DENOMINATOR) for c in discrete[:MODEL_DEGREE+1]]
    alias = (sample/outer)**SAMPLES

    def error(radius):
        ratio = radius/outer
        scaled_radius = radius/sample
        cauchy = outer_bound*(ratio**(MAX_DFT_INDEX+1)+alias/(1-alias))/(1-ratio)
        rounding = polynomial_bound([d-p for d, p in zip(discrete, polynomial)], scaled_radius)
        discarded = sum((abs(discrete[k])*scaled_radius**k
                         for k in range(MODEL_DEGREE+1, len(discrete))), arb(0))
        return (cauchy+rounding+discarded).upper()

    model_error = error(rho)
    derivative_model_error = (error(enclosing_radius)/(enclosing_radius-rho)).upper()
    # The first coefficient of each factored DFT gives the central derivative.
    # Its alias remainder after dividing by the sampling radius is
    # <= bound/outer * (sample/outer)^SAMPLES/(1-(sample/outer)^SAMPLES).
    factor_log_derivatives = []
    for j, bound in enumerate((241, 240)):
        central_derivative = sum((values[j]*roots[-k % SAMPLES]
                                  for k, values in enumerate(factor_data)), acb(0))/(SAMPLES*sample)
        alias_error = complex_error((bound/outer*alias/(1-alias)).upper())
        assert not at_center[j].contains(0)
        factor_log_derivatives.append((central_derivative+alias_error)/at_center[j])
    # Export coefficients of (w-center)^k, not of (w-center)/sample.
    polynomial = [a*32**k for k, a in enumerate(polynomial)]
    return polynomial, model_error, derivative_model_error, factor_log_derivatives


def run(height=203):
    ctx.prec = PRECISION
    center = acb(arb(129)/256, height)
    radius, rho = arb(31)/8192, arb(63)/16384
    enclosing_radius = 2*rho
    alpha = 2*arb.pi()/arb(23).sqrt()
    assert alpha > 1
    coefficients = forms()
    allowance = theta_tail(alpha)
    evaluate_factors = GammaSum(alpha, coefficients, allowance).factors

    def evaluate(w):
        a, c = evaluate_factors(w)
        return 8*a*c*c

    at_center = evaluate_factors(center)
    center_scaled = 8*NORMALIZATION*at_center[0]*at_center[1]**2
    assert not center_scaled.contains(0)
    polynomial, error, derivative_error, log_derivatives = model(evaluate_factors, center, at_center, rho, enclosing_radius)
    base_log_derivative, class_log_derivative = log_derivatives
    log_derivative = base_log_derivative+2*class_log_derivative
    model_log_derivative = (polynomial[1]+complex_error((error/rho).upper()))/center_scaled
    assert model_log_derivative.overlaps(log_derivative)
    poly = acb_poly(polynomial)
    w = rational_midpoint(-I/poly[0], WEIGHT_DENOMINATOR)
    B = (polynomial_bound(polynomial, rho)+error).upper()
    C = (abs(w.real)+abs(w.imag)).upper()
    E = error
    D = polynomial_bound((poly*w+I).coeffs(), radius).upper()
    budget = (D+124*C*B/MESH_PER_QUARTER+2*C*E).upper()
    derivative_upper = (polynomial_bound(poly.derivative().coeffs(), rho)+derivative_error).upper()
    modulus_lower = (abs(poly[0])-polynomial_bound([acb(0), *polynomial[1:]], rho)-error).lower()
    if height == 203:
        assert budget < arb(1)/4 and modulus_lower > 0

    for offset in (acb(0), radius*I, radius*(arb(3)+4*I)/5):
        w0 = center+offset
        from_quadrature = NORMALIZATION*quadrature(w0, alpha, coefficients, allowance)
        from_gamma = NORMALIZATION*evaluate(w0)
        assert from_gamma.overlaps(from_quadrature)
        assert abs(from_gamma-poly(offset)).upper() <= error

    return {
        "field": "splitting field of x^3-x-1, discriminant -23 class product",
        "center": ["129/256", str(height)], "radius": "31/8192", "outerWeightRadius": "63/16384",
        "completion": "F=8*(A-3/(2*w*(1-w)))*C^2", "scaledReading": "G=10^414*F",
        "nativeCompletion": "FieldTarget.discriminant23_completedReading_eq_classProduct",
        "precisionBits": PRECISION, "thetaTerms": TERMS, "dftSamples": SAMPLES,
        "maxDftIndex": MAX_DFT_INDEX, "cauchyRadius": "2", "dftRadius": "1/32",
        "foldTailUpper": upper(allowance, 10**185), "unscaledCauchyGlobalUpper": str(2**30),
        "centerScaled": rectangle(center_scaled),
        "modelScaled": encode_coeffs(polynomial, MODEL_DENOMINATOR),
        "constantWeightForScaledReading": encode_coeffs([w], WEIGHT_DENOMINATOR),
        "outerScaledModelErrorUpper": upper(E), "outerScaledFieldNormUpper": upper(B),
        "outerScaledFieldNormLower": lower(modulus_lower),
        "outerScaledDerivativeNormUpper": upper(derivative_upper),
        "outerScaledDerivativeModelErrorUpper": upper(derivative_error),
        "quadraticLogDerivativeAtCenter": rational_rectangle(base_log_derivative),
        "classLogDerivativeAtCenter": rational_rectangle(class_log_derivative),
        "fullLogDerivativeAtCenter": rational_rectangle(log_derivative),
        "weightL1Upper": upper(C), "weightedModelResidualUpper": upper(D),
        "meshPerQuarter": MESH_PER_QUARTER, "totalSignedBudgetUpper": upper(budget),
        "signedMarginLower": lower(1-budget),
        "independentQuadraturePoints": ["0", "i r", "(3+4i)r/5"],
        "independentQuadratureAgrees": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--height", type=int, choices=(203, 204), default=203)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = HERE / f"field_sextic_{args.height}.json"
    model_output = HERE / ("field_model.json" if args.height == 203 else "field_model_204.json")
    freeze = None
    if args.height == 204:
        freeze_bytes = (HERE / "field_freeze_204.json").read_bytes()
        freeze = json.loads(freeze_bytes)
        assert freeze["center"] == ["129/256", "204"]
        assert freeze["full_field_204_boundary_samples_inspected_before_freeze"] == 0
    result = run(args.height)
    if freeze:
        for original, repeated in zip(freeze["base_log_derivative"], result["quadraticLogDerivativeAtCenter"]):
            o_lo, o_hi = map(Fraction, original)
            r_lo, r_hi = map(Fraction, repeated)
            assert max(o_lo, r_lo) <= min(o_hi, r_hi)
        result["predictionFreezeSha256"] = sha256(freeze_bytes).hexdigest()
        result["independentQuadraticFreezeMatches"] = True
    scaled = result["modelScaled"]
    compact = {
        "scale": result["scaledReading"],
        "center": result["center"],
        "radius": result["outerWeightRadius"],
        "coefficients": [[f"{n}/{scaled['denominator']}" for n in pair]
                         for pair in scaled["numerators"]],
        "uniform_error": "/".join(result["outerScaledModelErrorUpper"]),
        "derivative_error": "/".join(result["outerScaledDerivativeModelErrorUpper"]),
        "quadratic_log_derivative": result["quadraticLogDerivativeAtCenter"],
        "class_log_derivative": result["classLogDerivativeAtCenter"],
        "full_log_derivative": result["fullLogDerivativeAtCenter"],
    }
    if args.check:
        assert result == json.loads(output.read_text(encoding="utf-8")), "Saved sextic enclosure differs"
        assert compact == json.loads(model_output.read_text(encoding="utf-8")), "Saved comparison model differs"
    else:
        output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
        model_output.write_text(json.dumps(compact, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"SEXTIC_{args.height}_PASS", json.dumps({key: result[key] for key in (
        "centerScaled", "outerScaledModelErrorUpper", "outerScaledFieldNormUpper",
        "outerScaledFieldNormLower", "outerScaledDerivativeNormUpper",
        "weightedModelResidualUpper", "signedMarginLower",
    )}))


if __name__ == "__main__":
    main()
