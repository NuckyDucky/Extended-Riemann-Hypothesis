# Rates and circle averages

## Section 45

Let Pᵢ(N) be a nonnegative energy **including its dyadic weight** and suppose the sum over i equals T(N). The sharp upper estimate used in the tower proof has to start at a common N. A summable nonnegative family Aᵢ suffices if

    Pᵢ(N) ≤ Aᵢ H(B)^(2N)

for all indices from that N onward. Summing gives the same bound for T with A = ∑Aᵢ. Since H(B) ≥ 1, the normalized log of 1+√T is then bounded by log H(B) + log(1+√A)/N. The common envelope in the manuscript is a constant times 2^(−j) (j+1)² log²(j+4). The shift of four permits comparison with the fourth moment of a geometric sequence.

For the other direction, take any number below log H(B). Since B is the least upper bound of the bᵢ, continuity at B supplies an i with log H(bᵢ) greater than this number. Even an unattained supremum works. If bᵢ = 0, H(0) = 1 and nonnegativity suffice. Otherwise the positive rate for that *one* fixed degree gives the desired eventual lower bound, since T ≥ Pᵢ. Its starting index may depend on that degree and on the selected threshold.

The analytic envelope and the fixed positive degree rates are inputs. The archived Cylinder.Estimates has a different exponential normalization and supplies the vanishing and late tests. Its upper estimate alone does not give this sharp limit.

## Equations 249 and 250

For the unit circle, conjugating a monomial converts it to an inverse power. The moment of z^i times the conjugate of z^j is thus obtained from the holomorphic Poisson formula when i ≥ j. For i < j take the conjugate of the opposite moment, which is already real. The point of evaluation is 1/2. This gives exactly (1/2)^|i−j|. The two denominators |z−1/2| and |1−z/2| agree because |z| = 1. Expanding a finite polynomial and its conjugate finishes (249), with complex coefficients and a real integrand embedded in ℂ.

At point zero the same proof gives Kronecker orthogonality, hence finite Parseval. On the circle the weight times |z−2|² is 3. Applying this to the integrand gives (250) for all finite complex polynomials, even without the normalization at 1. Also 1 ≤ |z−2| ≤ 3 implies the weight lies between 1/3 and 3.

Accepted checks are [Fourier-3.log](Fourier-3.log) for [equation 249](Fourier.lean#L66) and [Minority-3.log](Minority-3.log) for [equation 250](Minority.lean#L839), [weight bounds](Minority.lean#L857), [the conditional rate transfer](Minority.lean#L901) and [summability](Minority.lean#L972).
