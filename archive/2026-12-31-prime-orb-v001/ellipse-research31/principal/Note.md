# A finite projection with an exact plateau

[Lean](Principal31.lean) · [Check2](Check2.log) · [Receipt](Receipt.json) · [Module](Stats.json) · [Full audit](Audit.json) · [Exact verification](Verify.py) · [Results](Result.json)

## Checked statement

For every positive natural R the real coefficients in E31.Principal.principal_sharp give

    w(k) = 1 + ∑_{0≤j<2R} aⱼ (−j/(16R))^k,
    w(k) = 0 for k<R,    w(k) = 1 for R≤k<2R,
    |w(k)−1| ≤ (32/49)^R/8 for all k≥R.

The zero node uses 0⁰=1. The theorem E31.Principal.principal supplies the requested 1/2 and 2 bounds with L=2R≤N=16R. Unused nodes may receive coefficient zero. This halves the error bound from [Identity](../gao/Identity.md) and adds an exact plateau. It does not supply the signed estimate for surviving norms.

The general interpolation lemma E31.Principal.interp applies to an injective real sequence x, with |xⱼ|≤1/8 on j<m. For |f(k)|8^k≤B it gives m modes matching the first m samples and uniform error B(2/7)^m. Inductively filter f by E−x, where E is the forward shift and x is the last node. The filtered weighted bound becomes B/4. Lift the interpolant by dividing its coefficients by the nonzero node differences, then choose the final coefficient to match f(0). The residual starts at zero and each step costs at most the previous error divided by eight plus the filtered error. Thus lifting costs at most 8/7. Apply to f=−1 below R and zero after, with B=8^(R−1). No partial fractions are needed.

## The shorter proposal fails exactly at 24

This section is written mathematics. Use only j<R, N=16R, and put xⱼ=j/N. The first R moment equations determine the coefficients uniquely by the Vandermonde determinant. With P(t)=∏(t+xⱼ), evaluation at 1 plus the weighted evaluations at −xⱼ annihilates every polynomial of degree below R. Applying it to P gives w(R)=P(1). The product P(1) increases strictly in R by writing its factors as 1+(1−i/R)/16 for i=1,…,R. Exact fractions in Result.json put it at 1.961876… for R=23 and 2.022876… for R=24. Decreasing N can only increase this obstruction.

For sufficiency through 23 the generating function is P(1)t^R/((1−t)∏(1+xⱼt)). Indeed its common numerator has degree at most R and the first R coefficients vanish. Write hₙ for the sum of all degree n monomials in the nonnegative xⱼ, with h₀=1. Then w(R+n)=P(1)∑_{j=0}^n(−1)^j hⱼ. Every monomial in hₙ₊₁ occurs in h₁hₙ. Since h₁=(R−1)/32≤11/16 the alternating sums lie in [1−h₁,1]. Consequently w lies between (1+h₁)(1−h₁)≥135/256 and P(1)<2.

## Coefficient cost for growing R

For the checked construction let m=2R and take xⱼ=j/(16R). Uniqueness identifies aⱼ as minus the sum of coefficients through degree R−1 of the Lagrange cardinal polynomial at −xⱼ. Its numerator ∏_{i≠j}(t+xᵢ) has nonnegative coefficients summing to at most (9/8)^(m−1). Its denominator has modulus j!(m−1−j)!/(16R)^(m−1). Hence ∑|aⱼ|≤(36R)^(m−1)/(m−1)! = exp(O(R)). This written estimate preserves the coefficient budget used in Identity. Verify.py constructs the coefficients independently by exact rational interpolation and checks 860 samples at R=1 through 20.

## Evidence

Lean 4.37.0 commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The successful shared check reported only propext, Classical.choice and Quot.sound on all four declarations. Project principal-e80f2b520f, module Principal31. Full direct audit of E31.Principal.principal reached 8369 declarations with no missing names, standard graph axioms, and all three required paths. Back edges were flagged. This is a loaded direct graph, without fresh transitive replay. Check1 is superseded.

Night and [engine discovery](Priorsearch.json) were checked for Lagrange interpolation. The first historical bridge used a numeral instance in FieldTarget.NewtonReview.SquareTest.interpolate_real. Complex interpolation subject to conjugation symmetry gives no uniform extrapolation bound. That historical [audit](Prioraudit.json) truncated. The present proof uses the recurrence instead.
