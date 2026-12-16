# One determinant in each dimension

In Lean 4.37, [statement_iff_leading](SquareSingle.lean) identifies the repository's all-field ERH statement with a strict inequality for one explicit sequence of real determinants per number field. The remaining task is to prove this inequality independently for every field and every size.

## Arithmetic data

Fix a number field $K$. Write $a=9/4$, $s(x)=1/2+\sqrt{x}$ on the branch through $s(a)=2$, and
$$
L_K(x)=G_K(s(x))\,\zeta_K(s(x)).
$$
Here $G_K$ is the project's zeta gamma factor including the discriminant. The derivatives below are local to $x=a$. Their arguments stay in the half-plane of absolute convergence. Define
$$
c_k=\Re [z^k]\,\frac{L'_K}{L_K}(a-z),\qquad z_k=a^k c_k.
$$
The prime on $L_K$ differentiates in $x$ before substitution. The [arithmetic definition](SquarePole.lean) uses the actual gamma factor and Dedekind zeta. It does not use a list of zeros.

For $0\le i,j<n$, form the original [LiuMoments](../../LiuMoments.lean) matrix with the first difference of $z$. Its determinant is
$$
\Delta_n(K)=\det\!\left(z_{i+j+2}-z_{i+j+3}\right)_{0\le i,j<n}.
$$
The test is $\Delta_n(K)>0$ for every $n$. The empty determinant is $1$. In size one the entry is $z_2-z_3$. In size two the determinant is $(z_2-z_3)(z_4-z_5)-(z_3-z_4)^2$. Size $n\ge1$ uses only orders $2$ through $2n+1$.

## From the arithmetic matrices to the field statement

1. [H_positive](SquareLeading.lean) proves that strict positivity of these determinants in every size gives positive definiteness of all the nested matrices. The proof separates the last coordinate using one column of the adjugate.
2. [compress_minor](SquareCompression.lean) applies Cauchy–Schwarz to the coefficient vectors of $p$ and $Xp$, after rescaling. For every finite real polynomial $p$ this gives a nonnegative consecutive two-row minor at the fixed shift $2$.
3. Let $P_K(s)=D_K((s-1/2)^2)$ be the entire mixed-theta reading. Replacing $L_K$ by $D_K$ in the logarithmic derivative adds $2^{-(k+1)}$ to coefficient $k$ because $D_K(x)=(1/4-x)L_K(x)$ near $a$. In the filtered quadratic form the sign reverses. Writing $Q_t^L,Q_t^D$ for the two readings, [adjustment](SquarePole.lean) proves
   $$
   Q_t^L(p)=Q_t^D(p)+\frac{2^{-t}}{16}p(1/2)^2.
   $$
   The readings and their minors therefore agree on every $p$ that vanishes at $1/2$.
4. Every actual squared zero $x$ has $|(a-x)^{-1}|<1/2$. [Real interpolation](SquareInterpolation.lean) can prescribe the same polynomial values at the finitely many relevant nodes and impose $p(1/2)=0$. Multiplication by powers of $X$ preserves this last condition and moves successful tests arbitrarily late. [field_iff_pole](SquareArithmetic.lean) shows that even one successful shift per such polynomial suffices.
5. The [nonreal pair argument](SquareMinor.lean) rules out nonreal squared zeros. The [two-real-root argument](SquareAnchor.lean) then excludes a positive squared zero by pairing it with a negative one. [infinite_D](SquareInfinite.lean) and [far_zeros](SquareSector.lean) supply the requisite existence before imposing any signs. The remaining squared zeros are real and nonpositive, giving the critical line in the original coordinate.

## Why the reverse implication is strict

The [growth estimate](SquareDiskBound.lean) and [finite root removal](SquareRemoval.lean) give a small [logarithmic derivative remainder](SquareLogTail.lean). [Finite approximation](SquarePartial.lean) and the strip restriction $\|x\|+\Re x<1/2$ give the [unconditional, absolutely convergent power sums](SquareSpectrum.lean). With $q_x=(a-x)^{-1}$ and each zero repeated by its analytic order, they imply
$$
Q_t^D(p)=\sum_x \Re\left[(q_x-aq_x^2)q_x^t p(q_x)^2\right].
$$

Assuming the field statement in this direction, all nodes are real with $0<q_x\le 1/a$. Each summand is then nonnegative. A nonzero polynomial has finitely many zeros. [survives](SquareStrict.lean) finds a nonvanishing term beyond any prescribed left cutoff among the squared zeros. The pole contribution to $Q_t^L$ is also nonnegative. Consequently the quadratic form is strictly positive for every nonzero input, which gives the determinant signs.

## Connection to the prime cylinder

[leading_iff_gram](SquareSingle.lean) relates the determinant signs to the [finite-prime Gram inequalities](LiuNewtonGram.lean) for every prescribed prefix and each width gain $0<\delta<1/2$. In a Galois field with a generator of positive exponent, [leading_iff_polynomial](SquareSingle.lean) uses the earlier [polynomial selector](LiuNewtonCylinder.lean). These equivalences go through the field statement.

The cutoff in [survives](SquareStrict.lean) refers to squared zeros. The older [positive-area test](../../../../validation/prime-cylinder/AllFieldGreenRanks.lean) integrates the positive part of the centered splitting score on logarithmic prime windows. It needs an upper bound on arbitrarily late windows for a fixed relative width. The existence of a surviving spectral term alone gives no such estimate.
