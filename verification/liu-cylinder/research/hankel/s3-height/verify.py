"""Reproduce the finite and dimension-free arithmetic bounds for the S3 field."""
from fractions import Fraction
from math import factorial
from flint import arb, arb_series, ctx
from finite_w import check as finite_check, pivots, stencil
from bounded_w import bound, evaluate
from residual_w import residual_bound


def verify_tail():
    # The scalar tail estimate in README.md. For n >= 10 the envelope decreases.
    if sum(Fraction(3**j, factorial(j)) for j in range(9)) <= 20:
        raise ArithmeticError("exponential estimate failed")
    if Fraction(11, 10)**4 >= 1+Fraction(6, 5):
        raise ArithmeticError("ratio estimate failed")
    first = (Fraction(18, 5)*Fraction(100, 99)*100*11
             * (Fraction(100, 3)+Fraction(25, 9))/20**4)
    if first != Fraction(65, 72):
        raise ArithmeticError("tail constant failed")
    # All later stages gain a factor smaller than 2/3 from the first step.
    if Fraction(11, 10)**4 >= Fraction(2, 3)*(1+Fraction(6, 5)):
        raise ArithmeticError('tail ratio refinement failed')
    return first


def verify_model(c, factors):
    d, K = 32, 70
    ctx.cap = K
    G, H, I = [arb_series(f, K) for f in factors]
    Y = -G.derivative()/G-H.derivative()/H-2*I.derivative()/I
    if Y.prec != K-1 or any(not Y[j].overlaps(c[j]+arb(1)/2**(j+1)) for j in range(K-1)):
        raise ArithmeticError("completed function comparison failed")
    # Compute the differences two ways. Use the regularized factors for
    # the model and also check the leading determinants from the full c.
    a, b = stencil(c, 66), stencil(Y, 66)
    if not all(x.overlaps(y) for x, y in zip(a, b)):
        raise ArithmeticError("pole cancellation comparison failed")
    z = [(arb(9)/4)**k*c[k] for k in range(68)]
    leading = pivots([z[j+2]-z[j+3] for j in range(65)], 33)
    print("leading determinants 1 through 33, last pivot", leading[-1].str(12))
    loss = bound(d, [Y[k] for k in range(K-1)], factors, 10)
    if not loss*10**64 < 4:
        raise ArithmeticError("insufficient accuracy for the height bound")
    residual_bound(Y, factors)
    return Fraction(2, 10**167)


def main():
    tail = verify_tail()
    finite_check(9, 192)
    print("Computing local coefficients with 128 nodes, 760 terms and 1200 bits", flush=True)
    model = verify_model(*evaluate(32, 128, 760, 1200))
    height = 10**83
    if tail+model*10**2 >= 1 or tail*Fraction(2, 3)+model*height**2 >= 1:
        raise ArithmeticError("combined budget exceeded")
    print("Finite stages 0 through 9 passed.")
    print(f"Stage 10 loses at most {tail} + 2/10^165 < 1.")
    print(f"Later stages lose at most {tail*Fraction(2,3)} + {model*height**2} < 1.")
    print("For all n and real rows with |p_i| <= min(n, 10^83), H_n(p) > -1.")


if __name__ == "__main__":
    main()
