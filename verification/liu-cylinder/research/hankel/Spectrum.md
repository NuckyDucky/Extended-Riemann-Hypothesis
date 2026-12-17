# The pole, the zeros and a local determinant inequality

Fix a number field $K$. Use the [arithmetic coefficients](Leading.md) at $s=2$ and the [quadratic forms](Upper.md) $A=Q_0(p)$, $B=Q_1(p)$, $C=Q_2(p)$ of a finite real polynomial $p$.

**Remaining input.** Find constants $M\in\mathbb R$ and $\varepsilon>0$ for this field such that every real polynomial satisfying
$$
A=1,\qquad |1-2B|<\varepsilon,\qquad |1-4C|<\varepsilon
$$
obeys
$$
B^2-C\le M(1-2B)^2.
$$
The same constants must work in every dimension. [statement_iff_normalized](SquareLocalMargin.lean) proves that this assertion for every number field is equivalent to the repository's ERH statement. The estimate itself is open in this development.

## Why a local comparison suffices

Write $F=A-4B+4C$. The ordinary and fresh polynomials of the [carry calculation](SquareDiagonalCarry.lean) are $2Xp$ and $(1-2X)p$. The fresh reading alone equals $F$. [SquareSecondEndpoint](SquareSecondEndpoint.lean) proves that its nonnegativity for every $p$ suffices. Every polynomial $r$ vanishing at $1/2$ is a multiple of $1-2X$. Applying positivity also to $(x+X)r$ for all real $x$ and taking the discriminant gives the [pole-removing minor](SquareArithmetic.lean) at shift zero.

For a single polynomial with $A>0$ the identity
$$
AF=(A-2B)^2+4(AC-B^2)
$$
allows a negative determinant of magnitude at most $(A-2B)^2/4$. Why can the local test use an arbitrary finite $M$?

For any prescribed $u\ge 0$, put $t=\sqrt{p(1/2)^2+16u}-p(1/2)$. [shifted_limit](SquarePoleShift.lean) uses the existing [pole limit](SquarePoleLimit.lean) to show that the readings of $p+t(2X)^n$ converge as $n$ grows to
$$
(A+u,\ B+u/2,\ C+u/4).
$$
The limit preserves $A-2B$, $A-4C$ and $F$. It changes the determinant by exactly $uF/4$. If $F<0$, a sufficiently large **fixed** $u$ puts the normalized readings strictly inside the requested neighborhood while the determinant drops below the allowed bound. Taking $n$ sufficiently large transfers the violation to a finite polynomial. Conversely $F\ge0$ for all $p$ gives $M=1/4$ on the normalized surface.

[SquareLocalMargin](SquareLocalMargin.lean) also checks the mixed alternative separately. At each polynomial either $A>0$ and $B^2\le AC$, or $B\le0$ and $A+4C\ge0$. This alternative for every polynomial is equivalent to the field statement. The choice is allowed to vary with $p$.

## Exact spectral formulas

Set $a=9/4$, $x=(s-1/2)^2$ and $q=(a-x)^{-1}$. The zeros below are those of the entire mixed-theta reading in the project. Its clearing factor is $s(1-s)$. Changing this global sign does not change any zero or logarithmic derivative. [SquareOriginalZeros](SquareOriginalZeros.lean) uses the earlier [multiplicity formulas](SquareDeterminant.lean) to prove the reindexing of absolutely summable real readings, including the doubled order at $s=1/2$.

With $x_\rho=(\rho-1/2)^2$, the sum over **all** original zeros with multiplicity gives
$$
c_j=-2^{-j-1}+\frac12\sum_\rho\Re\frac{1}{(a-x_\rho)^{j+1}}.
$$
Equivalently one can sum once over the squared-coordinate zeros with their own orders and omit the factor $1/2$.

[SquareSpectralEntries](SquareSpectralEntries.lean) splits the leading matrix of $z_j=a^j c_j$ at indices $i+j+2$ into its entire-function matrix plus $vv^\mathsf{T}$, where $v_i=(9/8)^{i+1}/4$. Removing the latter preserves the criterion of strict determinant positivity **across all sizes**. Individual determinants need not be equal.

The four coefficients of $(1-9X/4)(1-2X)^2$ instead give
$$
d_j=c_j-\frac{25}{4}c_{j+1}+13c_{j+2}-9c_{j+3}
=\frac12\sum_\rho \Re\frac{-x_\rho(1/4-x_\rho)^2}{(9/4-x_\rho)^{j+4}}.
$$
The pole and any central zero disappear. [SquareFreshSeries](SquareFreshSeries.lean) proves $p^\mathsf{T}[d_{i+j}]p=F$ and the equivalence with positive semidefiniteness at all sizes. Its model check differentiates $(x+1)/(x-1/4)$ using the same coefficient definition and gets $c_0-ac_1=1/16+16/169$ and $d_0=400/28561$.

Conjugation alone does not imply positivity. For a nonreal node $z$ and nonzero complex weight $w$, [pair_negative](SquareLocalMargin.lean) constructs a real linear polynomial whose two conjugate contributions sum to $-2$. This is a calculation on an isolated pair. It makes no assertion that a field has such a zero or that the full sum is negative.

## What accuracy is needed

In [SquareVanishing](SquareVanishing.lean) put $U=A-2B$, $V=A-4C$. Both remove the pole, and $F=2U-V$. When $A>0$ the loss allowed by the local determinant comparison is exactly

$$
B^2-AC\le M U^2 \quad\Longleftrightarrow\quad F\ge -(4M-1)U^2/A.
$$

Its tolerance decays quadratically in the added amplitude when $p$ is fixed and the high-degree limit is taken first. A direct estimate for $F$ has other options. For each fixed $p$ it is enough to find $E_p(s)\to0$ and arbitrarily large $s$, each with arbitrarily large $n$, such that $F(p+s(2X)^n)\ge -E_p(s)$. Taking the limit in $n$ gives $F(p)\ge -E_p(s)$ on the successful amplitudes, then $F(p)\ge0$. Even $E_p(s)=1/s$ suffices. The [finite prime comparison](PrimeComparison.md) gives a different option using a common additive constant, a fixed amplitude and rescaling of the lower polynomial.

[SquarePoleExample](SquarePoleExample.lean) checks the multiplier $2/(9/4+z^2)$ at $z=\pm i/2$, its upper bound $8/9$ for real frequencies, and the product of the two odd frequency factors. These are identities of functions of frequency. They do not assume positivity of the signed quadratic form.

For a model comprising the pole and one squared atom from $\beta=3/4$, the node is $16/35$ and its weight is $-16/1225$. On $p=(2X)^k$ the three readings approach $1/16,1/32,1/64$, yet

$$
\frac{B^2-AC}{(A-2B)^2}=\frac{1225}{1024}\left(\frac{35}{32}\right)^{2k}\to+\infty.
$$

For every finite $M$ and every positive neighborhood width the model eventually violates the local test. It gives no counterexample for a number field.
