# A positive correction and a half-height bound

31 December 2026. The first two sections are written and computationally tested. Section 3 gives the precise boundary of the separate Lean check. All arithmetic specializations below assume the local factors and multiplicativity from the discriminant −23 table, the relation m = 1 * ε, and the sharp unweighted prefix estimate. No prime equidistribution is needed.

## 1. Retain the excess in the convolution cube

Write H_f(Y) = ∑_{1≤n≤Y} f(n)/n, use * for Dirichlet convolution, and interpret powers of arithmetic functions as convolution powers. Define the nonnegative multiplicative R by local series

| class | R_p(t) |
|---|---|
| identity | (1−t²)⁻⁶ |
| turn | (1−t³)⁻⁴ |
| swap | (1−t⁴)⁻³ |
| 23 | (1−t²)⁻³ |

Then m²a = u³R exactly. At an identity prime divide (1−t)⁻⁶ by (1+t)⁶. At a turn divide (1−t)⁻³(1−t³)⁻¹ by ((1−t³)/(1−t))³. The swap and ramified ratios follow by the identity calculation with exponent 3 and parameter t² or t respectively. The binomial expansion has nonnegative coefficients. This also proves the review inequality by keeping only R(1).

For every positive integer T and D, positivity gives

    H_u(D)³ H_R(T) ≤ H_{m²a}(T D³).

Indeed the left side counts only tuples with the first three entries at most D and the last at most T. This is the same box inequality as E31.Box.box. The enlargement from D³ to TD³ buys a denominator. Both 2 and 3 are turns, seen by direct enumeration or the local table with a(2)=a(3)=−1. Hence

    H_R(T) ≥ ∑_{8^i 27^j≤T} binom(i+3,3) binom(j+3,3) / (8^i 27^j) =: R₀(T).

At T = 64 this gives 1+4/8+4/27+10/64 = 1559/864. One may also take T slowly tending to infinity with log T = o(log D). Then R₀ tends to ((8/7)(27/26))⁴, reducing the leading multiplier by (91/108)^(4/3) relative to the review. The argument uses only two fixed primes and a convergent geometric sum. See [Correction.py](Correction.py) and [output](Correction.json) for degree 0 through 90 exact checks at all four local types and floating-point comparisons.

## 2. Improve the signed harmonic input off the unit interval

In fact H_a(Y) ≤ 1/2 whenever Y ≥ 2. Equality occurs at 2. Direct enumeration checks 2 through 256 inclusive using Qᵢ(x,y) ≥ (x²+y²)/2. At N = 256 one gets S(N) = −1. Partial summation and |S(t)| ≤ √t give for Y ≥ N

    H_a(Y) ≤ H_a(N) − S(N)/N + 2/√N − 1/√Y < 0.494.

The rational arithmetic is in [Half.py](Half.py) and [Half.json](Half.json). Thus, for Y ≥ 1,

    H_{m²a}(Y) ≤ ½ H_{m²}(Y) + ½ ∑_{Y/2 < ij ≤ Y} m(i)m(j)/(ij).

Let B = 79/36. The ordinary character prefix through t is at most min(⌊t⌋,4) + 1_{t≥9}, by the zero-sum period of length 23 and the first 9 entries. Summing over the constant-one divisor gives

    ∑_{j≤t} m(j) ≤ ∑_{r=1}^4 ⌊t/r⌋ + ⌊t/9⌋ ≤ Bt.

Consequently the harmonic mass on (t/2,t] is at most 2B. At t=Y/i this bounds the last term by B H_m(Y), including its ½. This replacement halves the leading quadratic coefficient.

For a slightly smaller finite expression take weights

    w₁=1, w₂=1/2, w₃=1/3, w₄=1/4, w₉=5401/2520−25/12.

These weights are nonnegative. For all t the harmonic sum of ε through t is bounded by ∑_{r≤t} wᵣ. The first eight steps are checked directly and every ordinary sum beginning at 10 is nonpositive since the prefix through 9 is maximal. Partial summation with decreasing 1/n gives the bound thereafter. Define L(t) = 1+log t, P(t) = 1+2 log t+½log²t on t≥1, both set to zero below 1. Then

    H_m(Y) ≤ ∑_r wᵣ L(Y/r),
    H_{m²}(Y) ≤ ∑_{r,s} wᵣ wₛ P(Y/(rs)).

For the first line expand m = 1 * ε and use the character bound at Y/i, then exchange the finite sums. For the second first use the sharper form H_m(Y) ≤ ∑_r wᵣ H₁(Y/r). Apply this to the inner m, exchange the remaining m and constant-one sums and apply again. This leaves H_{1*1}(Y/(rs)) ≤ P(Y/(rs)), proved by the log telescope in E31.Box.H_ones_sq. The integer cutoff can be rounded down since L and P are increasing on [1,∞).

Combining with §1 gives for Y=TD³

    H_u(D)³ ≤ [½ ∑_{r,s} wᵣwₛ P(Y/(rs)) + B ∑_r wᵣ L(Y/r)] / R₀(T).

Take the minimum with the original bound. With D=1000 and T=64 this gives a multiplier of 7.87227 in place of 10.57121, rounded upwards. At slowly growing T, the leading multiplier is at most 2^(−1/3)(91/108)^(4/3) times the review one. The exponent 2/3 remains. By the periodic inner bound the same multipliers apply to the estimate for the square-divisor convolution divided by c√X. These estimates give no control of the surviving signed long population.

## 3. Lean evidence and input boundary

[Box31.lean](Box31.lean) was checked through the shared gate with Lean 4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d and the stable manifest, without additional project imports. [Check-3.log](Check-3.log) has ten standard axiom reports. [Workflow.json](Workflow.json) records the matched receipt and source hash with graph pending at capture time. No independence audit is claimed.

All names below are in E31.Box. H_mul proves exact Dirichlet hyperbola rearrangement. box embeds rectangular harmonic sums. sandwich applies a harmonic inequality in a positive convolution. cube_box combines the box, cube hypothesis and two mass estimates. log_triangle and H_ones_sq telescope the log differences directly via 1/n ≤ log n − log(n−1), avoiding an integral. explicit_cube gives the review polynomial. mass_eps supplies the mass estimate from a character bound. W_q identifies the exact square-divisor sum, W_q_reduced keeps the reduced period and W_q_cube is the final review inequality cubed, for integer cutoff Y and D² ≤ Y < (D+1)². It assumes the arithmetic table consequences, harmonic bounds and periodic estimate as explicit hypotheses. Sections 1 and 2 above strengthen this result in writing only.

Discovery of FieldTarget.CylinderThesis.Ellipse.Product.inverse on erh437 led to exists_rule. Its nonprincipal split branch uses other_balance at a positive prime not dividing 2 or 23 with a B representation, then from_other supplies the Rule witness. This classifies the local factor and leaves the harmonic analysis untouched. See discover.json, the caller source in EllipsePrimeLaw.lean lines 96 onward, history.json, equiv.json and search.json. Night prior for “harmonic convolution” principally returned analytic harmonic-function and unrelated convolution results, without certifying coverage.
