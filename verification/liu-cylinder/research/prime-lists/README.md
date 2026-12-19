# A prime-cylinder test for the splitting field of $X^3-X-1$

I start from the interval problem in [Baiying Liu's Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42). For this cubic a prime has one of three unramified splitting types. My first question was how much of a list of intervals I could recover by sliding a window along the primes.

## Recovering the list

At each separation I use the same prime window over the rational field, the quadratic field of discriminant $-23$ and the splitting field. Once I restore the prime squares, those three readings give an estimate for the optimal list constant $C(T)$ with a bounded additive error. If I restrict the normalized heights to the dyadic list of [Direct](Direct.md), the resulting supremum $D_2(T)$ satisfies

$$
D_2(T)-O(1)\le C(T)\le\frac{11}{8}D_2(T)+O(1).
$$

The [prime-square calculation](PrimeLists.md) explains why omitting the square term can cost a quantity of order $T$. [Prime contacts](PrimeContacts.md) reduce the choice of starts to finitely many trees at each fixed horizon, with the explicit change of horizon and comparison factor given there.

For $K=23$ and width $1/10$, [the first positive lists](FirstContact.md) already distinguish the full problem from two intervals. The limiting ratio at onset is $4/3$. Only the prime 29 contributes there.

## Where the signed color returns

On the [height-108 cube](../hankel/HelixReadings.md), I can recover the height profile from the signed area at multipliers 1, 24 and 58. No two later height visits below 58 can guarantee this, even with an adaptive second choice. The [interactive triangle](../../../../site/widgets/helix-triangle/index.html) shows why the two original starts still need a signed reading at 174. The [integer checks](helix_readings.py) cover all 80 profiles.

Restoring the signed differences gives [140 grids](../hankel/HelixColors.md). The [counting series](../hankel/HelixCensus.md) separates permanent agreement from a difference that appears later. [One color remembers π](../hankel/HelixColorPi.md) shows how the 20 negative patterns reproduce the central binomial coefficient. [Explore the ring](../../../../site/widgets/helix-census/index.html) or run [the counting tests](helix_census.py). [Reading the three-step turn](../hankel/HelixSign.md) gives the minimum margin between circles and diamonds at every height and recovers the turn from two counts at a prime half-height.

## Measuring the signed area over a full turn

For each pair of intervals I take the prime-power reading at three levels, $X/8$, $X$ and $8X$. The [signed triangle](../hankel/TurnStack.md) removes both exponential background terms. A stack of translated lists recovers the original upper bound from the triangle bound and a density limit. The proof keeps each label and allows every nonnegative height. I still need the uniform sublinear estimate on the signed lists. The [dependency review](../../independence/README.md) includes the transfer theorem and its assumptions.

## A single sequence of prime sums

Let $\mathcal P$ consist of primes at which the cubic has three distinct roots. Define

$$
d_n=\frac1{n^6}\sum_{\substack{p<n^4\\p\in\mathcal P}}(n^4-p)\log p-\frac{n^2}{12}.
$$

The [triangle argument](Triangle.md) gives the equivalence between $C(T)=o(T)$ and $d_n<-1/6$ for every sufficiently large integer $n$. It uses the analytic implications of Theorem 12.2 and the known factorization for this field. The finite certificate covers all integers $2\le n\le50$ and the intervening real cutoffs.

The [positive average](PositiveAverage.md) bounds all three smoothed channels and gives equality on the all-prime three-cycle channel. It also gives [placements of the sharp intervals](Placement.md) with small excess. The [half-step paint](Paint.md) preserves the growing modes lost by that average. On the [fourth-power samples](FourthSamples.md) the first average has signed limit $-4/9$. Averages below the threshold still allow exceptional large samples.

## How often would an obstruction have to appear?

The [short-window argument](ShortWindows.md) recovers the growth exponent from both signs on the same windows. A failure of the critical line for this field would force a long consecutive run above the threshold in **every** sufficiently late block from $M$ to $\lfloor M\log M\rfloor$. For the old cofinal test the [join of the two areas](RelativeJoins.md) suffices on this centered cylinder. The restricted degree-24 join sees four twists of the standard factor. The quadratic base still has to be accounted for separately.

**Open estimate.** Can one find arbitrarily late blocks with longest run of failures at most $M^{1-\varepsilon}$ for one fixed $\varepsilon>0$? The [integer comparison and long-run theorem](IntegerRuns.md) prove the sufficiency of this weaker bound. They also give a run of $M^{1-o(1)}$ passing samples in each sufficiently late block, unconditionally. The updated finite checks cover every real $4<X\le1\,024\,000\,000$ by two independent computations. The separate [bounded-height argument](../hankel/s3-height/README.md) proves a uniform result on an expanding family of polynomial tests for this same field. Its coefficient restriction still matters.

See [the checks](Checks.md) for the exact scope of the Lean proofs, rational certificates and numerical comparisons.
