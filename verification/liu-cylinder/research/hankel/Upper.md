# A finite upper bound on each normalized set

Fix a number field $K$. Use the arithmetic coefficients of [Leading](Leading.md), including the gamma factor. Set $a=9/4$ and let $c_j$ be the real part of coefficient $j$ of the arithmetic logarithmic derivative there. For a vector $p$ of length $N$ write $p(X)=\sum_{i<N}p_i X^i$ and
$$
Q_m(p)=\sum_{i,j<N}p_i p_j(c_{m+i+j}-a c_{m+i+j+1}).
$$
This page uses the arithmetic sequence throughout, except where the entire function $D_K$ is explicitly indicated.

[statement_iff_bounded](SquareUnitBound.lean) identifies the all-field statement with the following remaining question. For every field and every starting length $M$, can we find a length $N\ge M$ and a finite real number $C$ such that
$$
Q_0(p)=1\quad\Longrightarrow\quad Q_2(p)\le C
\qquad\text{for all }p\in\mathbb R^N?
$$
The constant may depend on the field and the chosen length. There is no bound on the Euclidean norm of $p$ in this test. Compactness of an ordinary unit sphere would require a separate comparison of the two normalizations.

## How the implication works

1. **Known limit.** [arithmetic_limit](SquarePoleLimit.lean) proves unconditionally that
   $2^m Q_m(p)\to p(1/2)^2/16$. Every squared-zero node satisfies $|2q|<1$ and the filtered series has a summable majorant. Thus the entire-function contribution vanishes after rescaling. The remaining quantity is the known pole term. The constant polynomial gives a strictly positive comparison direction $X^n$ for sufficiently large $n$.
2. **At zero.** [null_at_length and null_of_bounded](SquareUnitBound.lean) rescale all positive readings to one. To reach a vector with $Q_0(p)=0$, add a small signed multiple of a positive direction. Choose the sign so that the mixed term is nonnegative. Taking a limit in this fixed dimension gives $Q_2(p)\le0$. Extending by zero coefficients accommodates any requested vector length.
3. **Two crossings.** For $Q_0(p)<0<Q_0(r)$, the quadratic $Q_0(p+xr)$ has a positive and a negative root. At those roots the zero test gives $Q_2(p+xr)\le0$. In the combination $Q_0(r)Q_2(p+xr)-Q_2(r)Q_0(p+xr)$ the quadratic term cancels. Since zero lies between the two roots, [compare_signs](SquareNull.lean) gives
   $Q_0(r)Q_2(p)\le Q_0(p)Q_2(r)$.
4. **Negative readings.** Take $r=X^n$ and use the known limit. [negative_step](SquareNullLimit.lean) gives $4Q_2(p)\le Q_0(p)$ for any negative input. Iterating on $X^n p$ would keep $4^n Q_{2n}(p)$ below the same negative level. Its limit is nonnegative. This proves $Q_0\ge0$ under the zero test.
5. **Adjacent determinant.** For $p(1/2)=0$, the same vanishing holds for $(x+X)p$. Testing the latter gives $Q_0(p)x^2+2Q_1(p)x+Q_2(p)\ge0$ for all real $x$. Its discriminant yields $Q_1(p)^2\le Q_0(p)Q_2(p)$. [field_of_nonnegative](SquareNullLimit.lean) applies the earlier [pole-removing interpolation](SquareArithmetic.lean). Thus the zero test is itself equivalent to the field statement.

Conversely, [cap_of_field](SquareDiagonal.lean) proves that the field statement gives $4Q_2(p)\le Q_0(p)$ for **every** vector. The pole cancels from this difference, and the squared-zero nodes then carry nonnegative weights with $|q|<1/2$. The same $C=1/4$ therefore works at every length. [field_iff_diagonal](SquareDiagonalMinor.lean) also proves the implication directly from this two-entry comparison to the adjacent minor for the entire function.

## The carry calculation

Use the [original form on the individual coefficients](SquareCarryRaw.lean). In [SquareDiagonalCarry](SquareDiagonalCarry.lean) the ordinary vector represents $2Xp$, and the fresh vector represents $(1-2X)p$. Their sum represents $p$. With cap $Q_0(p)$ the two hypotheses of [two_caps](../../early/LiuOpeningCarry.lean) are
$$
4Q_2(p)\le Q_0(p),\qquad 4Q_1(p)-4Q_2(p)\le Q_0(p).
$$
The first comparison across all polynomials implies the second by applying the resulting positivity to $(X-1/2)p$. The full carry inequality recovers the first comparison at $a=Z=1,b=0$ in the carry parameters. A proof of the upper bound on the normalized set, or of the zero test, would supply both caps. Neither is assumed to follow from the Gaussian total-mass bound.
