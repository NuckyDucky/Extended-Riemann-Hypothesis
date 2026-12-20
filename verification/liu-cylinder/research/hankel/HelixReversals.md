# When do the two signs disagree?

At height 108, read the same grid twice. At the start take the difference of the two representation counts. For the second reading remove the contributions of the chosen prime axes and keep the sign of the [residual](HelixSign.md). Compare only grids where both readings have a sign. Each distinct infinite grid counts once.

| Axes | Agreements | Reversals | More frequent |
| ---: | ---: | ---: | --- |
| 1 | 2 | 1 | Agreement |
| 2 | 2 | 2 | Tie |
| 3 | 2 | 3 | Reversal |

On the [three-axis ring](../../../../site/widgets/helix-census/index.html) the first two rows of the [initial table](HelixOrigin.md) give the last line above. The other 135 grids start at zero.

## The rule at any positive height

Write the height as $2N$. Remove the factors of three from $N$, so $N=3^k m$ with $3\nmid m$. Choose $d$ distinct balanced prime axes as in the [census](HelixCensus.md). The [agreement margin](HelixSwitch.lean) $F_d(N)$ counts agreements minus reversals.

* With one axis, agreements always win.
* With two axes, [there is a tie](HelixSwitchTie.lean) exactly when some prime congruent to 2 modulo 3 occurs to an odd power in $m$. Otherwise agreements win.
* From three axes on, [the majority](HelixSwitchLaw.lean) is agreement for $m\equiv1\pmod3$ and reversal for $m\equiv2\pmod3$.

For instance $N=10$ has two such odd powers, 2 and 5. Their product is 1 modulo 3. Two axes give an 8 to 8 tie, then three give 13 agreements and 12 reversals. This explains why checking just the residue of $m$ would miss some two-axis ties.

## Why the third axis matters

Let $\chi$ be the nonprincipal character modulo three. [Prepending an axis](HelixSwitchStep.lean) with entry $t$ multiplies the product of the two readings by $\chi(t)$. Consequently

$$
F_{d+1}(N)=\sum_{t\mid N}\chi(t)F_d(N/t),\qquad
F_d(3^km)=F_d(m).
$$

For the [second identity](HelixSwitchReduce.lean), each factor of three must land in the single factor that enters neither sign. Let $G_d$ be the positive residual count minus the negative one. Then $G_0(t)=\sum_{a\mid t}\chi(a)$. At an eligible $m$ the [first two steps](HelixSwitchSquare.lean) are

$$
F_1(m)=G_1(m),\qquad
F_2(m)=\sum_{t\mid m} G_0(t)G_0(m/t).
$$

Every summand is nonnegative. An odd exponent of a prime congruent to 2 modulo 3 must remain odd on one side of every factorization. All products then vanish. Otherwise the term at $t=1$ is positive.

Now use $\chi(m)\chi(t)=\chi(m/t)$. After pairing complementary divisors, the signed margin at the next stage is the sum of the signed margins over the divisors. The two-axis case satisfies $\chi(m)F_2(m)=F_2(m)\ge G_0(m)$. Iterating gives

$$
\chi(m)F_{d+2}(m)\ \ge\ G_d(m).
$$

The [positive lower bound](HelixSign.md) for $G_d(m)$ is strict for $d\ge1$. That is the step that rules out every tie from the third axis on.

The [Lean scope](../../../lean437/scopes/helix-reversals.json) checks the general statements. The [finite test](../prime-lists/helix_census.py) compares 1,296 pairs of dimension and half-height, including 147 two-axis ties and 324 reversal majorities.

[How close can a reversal be?](HelixMargin.md) gives the sharp margin and characterizes every result decided by one grid.
