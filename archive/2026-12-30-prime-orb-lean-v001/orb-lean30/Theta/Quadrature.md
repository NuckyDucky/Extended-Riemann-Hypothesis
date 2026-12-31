# Compact quadrature reduction for an independent proof

The Cauchy bound in Theta.lean admits a slightly weaker but simpler route to the same 10⁻¹² allowance. On each panel of width 1/64 use Taylor degree 15 at the left endpoint. For the real restriction of the truncated complex function, Taylor's theorem with the sixteenth derivative bound gives a pointwise error at most 5000/32¹⁶. The exact panel moments in OrbTheta30.moments cancel the Taylor polynomial. The signed numerical weights of one panel have total variation 86254433020/661263482880. Therefore an alternative bound on the total quadrature error is

    (4 + 256 × 86254433020 / 661263482880) × 5000 / 32¹⁶ < 1.55 × 10⁻¹⁹.

Together with 3 × 10⁻¹⁴ and 10⁻²⁹ for the two tails this is well within the allowed error. At the panel midpoint a Taylor expansion would improve this bound by another factor of 2¹⁶, but would need the moments after translation. This note is a written reduction only. It does not supply a Lean proof equating the real and complex derivatives, applying Taylor, or lifting the cleared monomial identities to the panel integrals.
