# A positive average below square-root scale on every power interval

**Written consequence of the Dottie strip.** Use [the two ellipse rows](Dottie.md) and the same fixed smooth W. For every sufficiently large X there are R and S in [X,X^(8/3)] for which

    T(R)/√R ≤ O_W(X^(−1/50)),     T(S)/√S ≥ −O_W(X^(−1/50)).

More precisely a single explicit positive probability measure on this interval gives a mean of T(Y)/√Y bounded in absolute value by O_W(X^(−1/50)). This bounds both one-sided extrema relative to zero on **every** such interval. It allows a fixed threshold test at some scale in each interval. It need not supply both strict signs there. It does not give the simultaneous control of many dilations or of an assigned regular scale.

## Positive compact measure

Set b=501/1000, τ=7/6, a=(5/6)log X, D=√(b²+τ²). Use the measure ν on [0,2a] specified by the transform

    H(z)=∫ exp(uz) dν(u)
        = exp(az) cosh(a√(τ²+(z−b)²)) / cosh(aD).

The expression is entire since the cosh expansion uses only even powers. For a proof of positivity let J=diag(1,−1), and K the symmetric matrix with zero diagonal and both off-diagonal entries τ. Half the trace of exp(a((z−b)J+K)) equals the stated numerator without exp(az), by squaring the matrix. Expand by iterating variation of constants, treating K as the perturbation. A trace term with j jumps integrates over 0<t₁<⋯<tⱼ<a. The sign of J alternates at each jump. Only even j return to the starting state. Each of the two starting signs contributes

    (τ^j/2) exp((z−b)v),    v=∫₀ᵃ sign(t)dt ∈ [−a,a].

The j=0 term uses v=±a. Absolute convergence on compact sets follows from simplex volume a^j/j!. Multiply by exp(az), absorb exp(−bv) into the positive weight and divide by cosh(aD). This gives a positive measure on u=a+v with total mass H(0)=1. Use Y=X exp(u), so X≤Y≤X^(8/3).

## Contour and constants

On Re s=1/2+b put z=s−1/2. Mellin inversion for the Λ₀−Λ₁ sum gives the average after multiplying the integrand by H(z). Shift just the central segment |Im s|≤τ to Re s=1/4 using horizontal joins. The [Dottie theorem](../../../work/grand-rh-publish/validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23DottieReading.lean#L200) and the Euler region permit this. The residue of the mass pole at 1 is X^(1/2)H(1/2), exactly the mean of √Y which is subtracted. On the remaining contour the integrand is

    Ŵ(s)(−F₀′/F₀+F₁′/F₁) X^z H(z).

The factors before X^z have bounded absolute integral independent of X, by compactness on the finite parts and absolute convergence with rapid Ŵ decay on the rays. For x=Re z write r=|Re √(τ²+(z−b)²)|. Since |cosh w|≤exp(|Re w|),

    |X^z H(z)| ≤ 2 exp(a[(11/5)x+r−D]).

On the vertical rays x=b and r=0. On the low vertical segment x=−1/4 one has r≤√(τ²+(b+1/4)²) by the triangle inequality applied to the square. On the joins write u=b−x≥0. Then

    r²=(u²+u√(u²+4τ²))/2 ≤ u²+τu.

For P=11/5, maximizing √(u²+τu)−Pu over u≥0 gives τ(P−√(P²−1))/2 by differentiation, or by completing the square. Thus everywhere

    Px+r ≤ max(Pb + τ(P−√(P²−1))/2, −P/4+√(τ²+(b+1/4)²))
         < 1.244,    D>1.269.

The two decimal comparisons follow by squaring rational inequalities. Hence the transform costs at most 2 exp(−0.025a) ≤ 2 X^(−1/50). Positivity of ν puts its mean between the extrema, proving the claim.

The result transfers to the cropped recurrences of [Stationary](../long/Stationary.md) and [Words](../long/Words.md) for each fixed eligible W assuming their written approximation, using the corresponding threshold at each Y. It concerns the mean before taking a positive part. An absolute value or a positive part inside the mean defeats this contour argument.
