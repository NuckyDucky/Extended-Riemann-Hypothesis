# Joint representation by the two discriminant −23 ellipses

Let T(n) be the sum of all valuations at nonprincipal split primes, including repeats. The coefficient criterion for these primes is a(p)=−1. Write A(n), B(n) for the full ordered signed representation counts, m=(A+2B)/2 and a=(A−B)/2. At every positive integer n the complete classification is

| Condition | A(n) | B(n) | Signed channel |
|---|---|---|---|
| m=0 | zero | zero | a=0 |
| m>0, T=0 | positive | zero | a=m |
| m>0, T=1 | zero | positive | 2a=−m |
| m>0, T≥2 | positive | positive | 4 abs(a) ≤ m |

[ID: 298]Use [Double31.lean](Double31.lean), namespace E31.Double, theorems classify, both_iff, only_A, only_B, quarter, two_turn_divisors, two_fixed and mersenne. The count identities and zero-mass branch come from E31.Pair.counts and mass_zero. The bound 4 is best possible, with equality at 8388607 by E31.Pair.at_23. The witness p*q may repeat a turn prime, in which case p² must divide the input. There is no squarefree requirement. In particular 23 dividing a positive exponent n ensures that 47·178481 divides 2^n−1, so both ellipses hit or neither does. This does not assert positive mass at every such exponent.

The proof uses Product.regular, first_regular, at_regular, at_ramified and multiplicative directly. Ellipse.joint_values, heightAt and traceAt give equality of the channels at every nonturn prime power. The mass at a turn power p^j equals j+1 and the signed value is wheel(j), cycling through 1,−1,0. At j=2 the signed value vanishes, while j≥3 gives the quarter bound immediately. A product of two single turns attains the quarter ratio. Multiplication by any further coprime part preserves this bound because abs(a)≤m follows directly from the two counts. The valuation statistic is additive even across noncoprime products by factorization_mul.

## Infinite families

[Families31.lean](Families31.lean) proves mass_square, which preserves positivity of m under multiplication by any nonzero square. This uses the two-step mass support at each prime, including 23 separately. square_family proves both ellipses hit n·t² iff m(n)>0 and either T(n)≥2 or T(t)≥1. Thus for every t>0 the number 8388607·t² hits both and 89·8388607·t² hits neither. At a perfect square t² both ellipses hit iff t has at least one turn prime divisor.

Theorem extra proves the same quarter bound and equivalence for each positive exponent divisible by any of

    6, 10, 14, 15, 16, 22, 25, 26, 35, 58, 63, 65, 74, 86, 91, 106, 117, 118, 119, 145, 146.

This is a sufficient list of seeds, without any exhaustiveness claim. Each seed uses a direct pair of turn factors (3 twice for exponent 6), followed by the power-minus-one divisibility law. The general theorem seed handles any other such pair. The numerical verifier records every pair.

## Checked evidence and matrix status

[Check2.log](Check2.log) and [Families2.log](Families2.log) contain 28 clean standard axiom reports in the shared Lean 4.37.0 environment. [Libs.json](Libs.json) is the import order for Double31. [ConsumerLibs.json](ConsumerLibs.json) adds its captured object for Families31. [Links.json](Links.json) records project double-e9fdc50ed0 and receipt 1bd231daab8992cc036a5b1dc1f52d581272e0c07ddd74b143f51336e09c89e8. The receipt does not certify the complete dependency graph. No matrix award has been made here.

[Verify.py](Verify.py) checks the source SHA, compiler reports, exact captures, import order, stored objects and hardlink identities. [Result.json](Result.json) has those hashes and names. Independent direct enumeration through 100000 gives 73584 neither, 2020 A only, 6497 B only, 17899 both, with 164038 square-multiplier pairs. A second method solving each quadratic in the first variable verifies the seed factors and ten larger square examples.

## Prior work and discovery

The prior scout identified the exact wheel and traceAt supplier in EllipseSign.lean. [Discovery.json](Discovery.json) starts at Product.recurrence. The first cross-project connection supplies E31.Mass.prime_value via from_inert and first_regular. In the branch where −23 is a nonsquare, from_inert gives the Rule whose parity sets m(p)=0; reciprocity and the character calculation are separate. [Bridge.json](Bridge.json) reaches 37401 declarations, zero missing, both paths found. [SquareDiscover.json](SquareDiscover.json) connects to HelixSign29.residue_iff_nonquiet. Its inert rule and mass_of_rule control whether a prime supports a nonempty norm fibre. They do not distinguish joint from exclusive representation at composites. [SquareBridge.json](SquareBridge.json) reaches 13321 declarations, zero missing, both paths found. The earlier Ellipse.Square.square_parity concerns a corrected prime-square count and does not directly state mass support invariance for arbitrary square multipliers. Historical checks, structural equivalents, and targeted prior searches are preserved locally. No novelty claim follows from these previews.
