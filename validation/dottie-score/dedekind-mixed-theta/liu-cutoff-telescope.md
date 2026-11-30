# Telescoping the Stirling and prime-window remainders

For the Stirling remainder $r(n)$, the archived identity is

$$
r(n)-\tfrac12 r(2n)=\tfrac14\mathcal L(n).
$$

The factor of one half belongs to the remainder at the next scale. If $R_j$ is a sequence of readings and $a_j$ is the scale from $j+1$ back to $j$, set $B_0=1$ and $B_j=\prod_{i<j}a_i$. Then

$$
\sum_{j<N} B_j(R_j-a_jR_{j+1})=R_0-B_NR_N.
$$

The Stirling series uses $R_j=r(2^j n)$ and $a_j=1/2$. Liu's cutoff comparison uses $a_j=1$ with one fixed coefficient sequence and one centering constant. Intermediate cutoffs can be inserted into the difference $R_K^\chi(x)-R_K^\chi(x_1)$ in (30). [Stirling identity](../../../lean/SuperZeta/StirlingCorrection.lean#L310) · [Liu, §8.7, equation (30)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=38) · [Lean telescoping theorem](LiuCutoffTelescope.lean)

## The discriminant −23 calculation

Write $c_n$ for the existing signed prime-only coefficients, including the factor of two. The sign here is that of the logarithmic derivative with a minus sign. The higher prime powers and the prime at $23$ are removed by the existing contour coefficient identity. The corresponding cutoff potential is

$$
P(x)=\sum_{n\ge1} c_n\max(1/n-1/x,0).
$$

Lean identifies the signed contour score at $x$ divided by $x$ with $P(x)-P(2x)$. Thus for $x_j=2^j x$, the sum of the normalized scores through $j=N-1$ is exactly $P(x)-P(x_N)$. A common additive centering constant cancels. [Contour coefficients](Discriminant23ContourWindow.lean) · [Lean endpoint formula](Discriminant23CutoffTelescope.lean)

Let $G(x)$ be the logarithm of the cubic gcd ratio divided by $\lfloor x/2\rfloor$. The archived comparison puts $G(x)$ minus the signed contour score between $-30\log(2x)$ and $20\log(2x)$. After the additional division by $x$, the entire allowance has a closed form

$$
E(x,N)=\sum_{j<N}\frac{\log(2x_j)}{x_j}
      =\frac{2\log(4x)}{x}-\frac{2\log(4x_N)}{x_N}.
$$

For every $x\ge2$ and $N\in\mathbb N$ the resulting enclosure is

$$
-30E(x,N)
\le \sum_{j<N}\frac{G(x_j)}{x_j}-\bigl(P(x)-P(x_N)\bigr)
\le 20E(x,N).
$$

The total absolute allowance is at most $60\log(4x)/x$, regardless of $N$. This uses telescoping on the exact upper envelope of the local errors. [Lean enclosure and replay](Discriminant23CutoffTelescope.lean) · [Axioms](liu-cutoff-telescope-replay.txt)

## The signed estimate that implies the sextic result

With the modulus-$23$ Dirichlet critical-line input, Lean reduces the sextic to a one-sided bound on the endpoints. For every $\varepsilon>0$, there must be $C,\delta>0$ such that on arbitrarily late whole windows $[Y,Y^{1+\delta}]$,

$$
P(x)-P(2x)\le Cx^{-1/2+\varepsilon}.
$$

Liu's comparison separates two estimates. The prime ideal theorem controls the far endpoint $x_1$, while the same-family comparison in Theorem 22.1 controls the contribution of the short endpoint. In the discriminant $-23$ application the short-endpoint term must see the cubic class character on the actual prime coefficients. The known logarithmic rounding allowance fits inside the required power bound. [Liu, Theorem 22.1 and §25](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=176) · [Fixed cubic twist](liu-v3-fixed-class-twist.md) · [Lean criterion](Discriminant23CutoffTelescope.lean)

## Cross-check against the existing methods

The modulus-$23$ proof supplies the quadratic comparison. The cubic $X^3-X-1$ has three roots modulo $101$ and none modulo $193$. Both primes are $9$ modulo $23$. Lean confirms these two root counts by kernel reduction. They give the two different prime coefficients on one rational residue. [Quadratic input](Discriminant23ContourWindow.lean#L202) · [Cubic root counts and obstruction](Discriminant23CutoffAudit.lean)

For a prefix through $n$, let $C_F(n)$ be the log mass of the primes that split in the quadratic base, omitting ramified primes. Let $S_n$ be the primes in that set that fail to split completely in the sextic. Suppose a word supplies a positive integer norm $N$ divisible by $(\prod_{p\in S_n} p)^r$, with $r>0$. Lean checks the exact condition on its size,

$$
\frac{\log N}{r}\le \frac23 C_F(n)+\frac{B}{6}.
$$

When this holds at each integer prefix from $\lfloor x\rfloor$ through $\lfloor 2x\rfloor$, the endpoint drop is at most $B/(2x)$. For an unrestricted integer $N$, the size and divisibility conditions are equivalent to a signed prefix bound of $B$. The reverse implication chooses the product of the selected primes as $N$ and takes $r=1$. Repetition raises the norm to the corresponding power and leaves the log norm per layer unchanged. This applies to the two-turn construction at $73$ and $89$, whose squared norm is $(73\cdot89)^r$. [Prime-prefix divisibility theorem](DedekindRelativePrimePrefix.lean#L252) · [Two-turn norm](../../quaternion-place-paths/QuaternionTurnProduct.lean) · [Lean equivalence and endpoint transfer](Discriminant23CutoffAudit.lean)

The analytic Dottie route checks the same class factor. The existing finite certificate counts $42$ zeros through absolute height $31$, all on the line. Above this range a signed disk can exclude zeros wherever its boundary samples give the required margin. The all-height weighted cover is equivalent to the zero assertion for the corresponding field. The two-sided prime-area proof also takes a cofinal area estimate as a premise. [Contiguous count](DedekindDiscriminant23ThirtyOneCount.lean#L101) · [Weighted cover theorem](DedekindWeightedDottieCompleteness.lean#L147) · [Prime-area theorem](Discriminant23PrimeAreaClosure.lean#L13)

## Jaswal's ordered Frobenius partners

Manvir Jaswal's discriminant-$148$ proof uses a central element $(1,-1)$ in the group of pairs whose two entries agree on the quadratic subfield. In the discriminant-$-23$ field the cyclotomic action of $-1$ is odd, so the first component must be odd as well. Lean checks that $-1$ is nonsquare modulo $23$. The analogous conjugation label is a transposition $c$. [Jaswal, §9 and Lemma 9.6](https://hexagonmath.org/pdf/2611.01307v1#page=37) · [Lean parity check](Discriminant23CutoffAudit.lean)

The elementary membership test still works in a coset with first coordinate $c$. Use the ordered partner with first coordinate $cg^j$ and the original congruence on the second coordinate. Translating a top whose first coordinate is $1$ then reaches the chosen coset precisely when $g^j=1$ and the second coordinate has the required residue. Lean checks this test and the exact difference between $cg^3$ and $(cg)^3$ for a transposition and a three-cycle. The two ordered quaternion readings recover that difference. The remaining theta estimate would need to produce the valuation bound with the ordered partners in the actual field. [Jaswal, local marking and jet estimates](https://hexagonmath.org/pdf/2611.01307v1#page=37) · [Lean partner test](Discriminant23CutoffAudit.lean)
