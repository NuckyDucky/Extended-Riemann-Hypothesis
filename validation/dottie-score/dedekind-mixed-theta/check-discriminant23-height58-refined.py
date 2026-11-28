"""Probe the refined quadrature polynomials on the height-58 measuring disk."""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
from hashlib import sha256
import json
from math import factorial
from pathlib import Path
import re

from flint import acb, acb_poly, arb, ctx

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--precision", type=int, default=432)
parser.add_argument("--witness", type=Path)
arguments = parser.parse_args()
ctx.prec = arguments.precision
directory = Path(__file__).resolve().parent
spec = spec_from_file_location("height29", directory / "check-discriminant23-height29-weighted.py")
archive = module_from_spec(spec)
spec.loader.exec_module(archive)

center = acb(arb(3) / 4, 58)
radius = arb(63) / 256
alpha = 2 * arb.pi() / arb(23).sqrt()
panels, terms, degree_count = 128, 128, 48
cutoff = arb(5)
panel_halfwidth = cutoff / (2 * panels)
denominator = 10**80
table_source = (directory / "Gauss24RefinedTable.lean").read_text(encoding="utf-8")
if "gauss24RefinedDenominator : ℤ := 10 ^ 80" not in table_source:
    raise ArithmeticError("The refined table denominator does not match the interval replay")
table = [(int(x), int(w)) for x, w in re.findall(r"^  \((-?\d+), (\d+)\),?$", table_source, re.M)]
if len(table) != 24:
    raise ArithmeticError("Expected exactly 24 quadrature nodes")
forms = archive.coeffs(terms)
coefficients = [[acb(0) for _ in range(degree_count)] for _ in forms]
for panel in range(panels):
    for node, weight in table:
        u = panel_halfwidth * (2*panel + 1 + arb(node)/denominator)
        exp_u = u.exp()
        q = (-alpha*exp_u).exp()
        plus = ((center-1)*u).exp()
        minus = (-center*u).exp()
        half_weight = panel_halfwidth * (arb(weight)/denominator) / 2
        amplitudes = [half_weight * exp_u * polynomial(q) for polynomial in forms]
        moment = arb(1)
        for k in range(degree_count):
            phase = plus + (-1)**k * minus
            for group, amplitude in zip(coefficients, amplitudes):
                group[k] += amplitude * moment * phase
            moment = moment * u / (k + 1)

coefficient_denominator = 2**320
saved_coefficients = [
    [archive.rational_midpoint(coefficient, coefficient_denominator) for coefficient in group]
    for group in coefficients
]
coefficient_error = max(abs(value - saved).upper()
                        for group, saved_group in zip(coefficients, saved_coefficients)
                        for value, saved in zip(group, saved_group))
if not coefficient_error < arb("1e-50"):
    raise ArithmeticError("A saved coefficient exceeds the Lean error target")

base, character = map(acb_poly, saved_coefficients)
pole = acb_poly([center*(1-center), 1-2*center, -1])
base = pole * base - arb(3)/2

# The refined quadrature theorem supplies the error of the full reading. The
# Taylor remainder uses the amplitude bound (3/2)*5*1587 on [0,5].
taylor = 2 * (arb(3)/2) * 5 * 1587 * (cutoff*radius)**degree_count / factorial(degree_count)
reading_error = arb("2e-48")
if not arb("1e-48") + taylor + 48*arb("1e-50") < reading_error:
    raise ArithmeticError("The analytic and saved-coefficient errors exceed the reading budget")
pole_norm = (abs(center) + radius) * (abs(1-center) + radius)
print("Taylor remainder bound", taylor.upper().str(12), flush=True)
print("96 coefficient enclosures, maximum error", coefficient_error.str(12), flush=True)


def bound(polynomial):
    return sum((abs(polynomial[k]) * radius**k for k in range(len(polynomial))), arb(0)).upper()


weights = []
for name, model, error in (("base with pole cleared", base, pole_norm*reading_error),
                           ("class character", character, reading_error)):
    first = model[0]
    if first.contains(0):
        raise ArithmeticError(f"{name} model constant contains zero")
    inverse = [-acb(0, 1) / first]
    for k in range(1, 49):
        total = sum((model[j]*inverse[k-j] for j in range(1, min(k+1, len(model)))), acb(0))
        inverse.append(-total/first)
    weight_coefficients = [archive.rational_midpoint(z, 1) for z in inverse]
    weights.append(weight_coefficients)
    weight = acb_poly(weight_coefficients)
    residual = bound(weight*model + acb(0, 1))
    error_charge = bound(weight)*error
    total = residual + error_charge
    print(name, "residual", residual.str(10), "error charge", error_charge.str(10),
          "total", total.upper().str(10), "passes", total < 1, flush=True)
    if not total < 1:
        raise ArithmeticError(f"Weighted error budget did not close for {name}")


def encode_pair(value, scale):
    terms = [(coordinate * scale).unique_fmpz() for coordinate in (value.real, value.imag)]
    if any(term is None for term in terms):
        raise ArithmeticError("Witness coefficient is not exact on its declared grid")
    return [str(term) for term in terms]


witness = {
    "denominator": str(coefficient_denominator),
    "coefficients": [[encode_pair(value, coefficient_denominator) for value in group]
                     for group in saved_coefficients],
    "weights": [[encode_pair(value, 1) for value in weight] for weight in weights],
}
lean_data = (directory / "Height58RefinedDiskData.lean").read_text(encoding="utf-8")
if "height58RefinedTaylorDenominator : ℕ := 2 ^ 320" not in lean_data:
    raise ArithmeticError("The Lean coefficient denominator does not match")
lean_coefficient_rows = re.findall(r"^  \(⟨(-?\d+), (-?\d+)⟩, ⟨(-?\d+), (-?\d+)⟩\),?$", lean_data, re.M)
expected_rows = [tuple(left + right) for left, right in zip(*witness["coefficients"])]
if lean_coefficient_rows != expected_rows:
    raise ArithmeticError("The Lean coefficient table differs from the interval replay")
for name, values in zip(("height58BaseWeight", "height58CharacterWeight"), witness["weights"]):
    block = re.search(rf"^def {name} : List GaussianInt := \[\n(.*?)^\]", lean_data, re.M | re.S)
    if block is None or re.findall(r"^  ⟨(-?\d+), (-?\d+)⟩,?$", block[1], re.M) != list(map(tuple, values)):
        raise ArithmeticError(f"The Lean weight table {name} differs from the interval replay")

encoded = json.dumps(witness, indent=2) + "\n"
print("Lean data matches. Witness SHA-256", sha256(encoded.encode("utf-8")).hexdigest())
if arguments.witness is not None:
    arguments.witness.write_text(encoded, encoding="utf-8")
