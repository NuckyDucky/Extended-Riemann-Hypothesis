# When the first count tells you where to look

At height $660$ there are $964$ different functions a single ellipse can draw on the three axes $2,3,29$. To tell them apart, you need **four** readings if you must choose the locations in advance. Let the first answer guide the next visit and you need **two**.

The same ellipse supplies both numbers. Its name stays hidden. The goal is to recover the entire function on the chosen axes. Two starts or two labels that agree forever count as one function.

## The two visits

Pick a positive height $A+2B=2N$ and any list of [independent axes](HelixMarks.lean). A location $j$ tells us to multiply the original integer by $\prod_i p_i^{j_i}$. We always measure offsets from the original start. A second visit can return to an earlier exponent.

1. Choose the first location on whole turns, $j=3z$. The [selection theorem](HelixSelectPhase.lean) chooses one such location for the whole population at this height. Its one integer identifies all the axis factors $x_i=1+v_{p_i}(n)$.
2. Go back to the start. Multiply once by each axis prime for which $3\mid x_i$. Leave the other axes alone. That one reading gives the remaining signed coefficient.

We can start in any prescribed phase $e$ by using $j=e+3z$. If the number of distinct functions on that phase is $s$, the first location can be chosen with every $z_i\le\binom{s}{2}$. The proof is an existence result. The small locations below were found separately by calculation.

| Height | Distinct functions | First location | Different first readings | Fixed minimum | Adaptive minimum |
| ---: | ---: | :---: | ---: | ---: | ---: |
| 220 | 225 | (3,12,21) | 225 | 1 | 1 |
| 660 | 964 | (12,27,42) | 481 | 4 | 2 |
| 1,980 | 2,506 | (42,51,57) | 865 | 5 | 2 |

The [integer check](../prime-lists/helix_census.py) enumerates the functions, tests the displayed first locations and the binary return, and checks complete fixed schedules. The minimum visit counts follow from the Lean theorems below. Height $220$ also has the [earlier exact count](HelixTracePopulation.lean). At the two higher heights the population and first-reading totals in the table come from enumeration.

## A return to 29

Let $t=2^{10}3^4 29^2$. Take $13t=906{,}826{,}752$ and $59t=4{,}115{,}598{,}336$. Both start at $(220,220)$. The single first reading $44{,}160$ at $(12,27,42)$ identifies $x=(11,5,3)$. Only the last entry is divisible by three. The second visit therefore uses $(0,0,1)$.

| Original start | Opening pair | At the first location | After multiplying the original by 29 |
| ---: | :---: | :---: | :---: |
| $13t$ | (220,220) | $(44{,}160,44{,}160)$ | (**292**,294) |
| $59t$ | (220,220) | $(44{,}160,44{,}160)$ | (296,**292**) |

The two bold readings belong to the same function. They agree at **every** offset on these axes. This is the [13 and 59 identity](HelixUnlabelled.md) with the same multiplier applied to both starts. The opening and return pairs were also checked by directly counting all integer points on both ellipses.

## What the first reading determines

Write $w(x)=\prod_i x_i$ and let $\chi$ take values $0,1,-1$ on residues $0,1,2$ modulo three. The [arithmetic formula](HelixAllTraces.lean) for either scalar function $f$ is

$$
3f(j)=a\,w(x+j)+u\,\chi(w(x+j)), \qquad a\,w(x)=2N.
$$

On a fixed phase the second term is constant. Each axis enters the first term linearly when all other axes are held fixed. For any finite population we can select one location separating every pair of different phase functions. The argument picks coordinate values successively, avoiding at most one bad value per pair at each step.

Suppose the two functions agree throughout a phase. Extend each of the two mass polynomials with its color held constant. Their equality [extends to every offset](HelixExtrapolate.lean) by interpolation, two points on one line at a time. At zero their masses are both $2N$, so the constants agree. The mass profile $M$ is now known. For the unit vector $e_i$,

$$
x_i\big(M(3e_i)-M(0)\big)=6N.
$$

This recovers $x_i$ even when the color vanishes everywhere on the first phase. The second visit forces every factor off zero modulo three. Its color is then $\pm1$, so its scalar reading determines $u$. This proves [adaptive recovery](HelixAdaptive.lean) for any number of axes, including starts whose two ellipse counts always agree.

## Why fixed visits cost more

Each phase $e$ misses one possible residue on each axis. It detects $x$ exactly when **every** $x_i+e_i$ is nonzero modulo three. Fixed visits work precisely when their phases can cover every possible $x$ with $w(x)\mid N$. For necessity, if some $x$ escapes, the [hidden labels construction](HelixCover.lean) produces two genuinely different functions that agree at every selected location. For sufficiency, select one separating location in each covering phase.

With at least one axis, [one visit works](HelixSingleCriterion.lean) exactly when the divisors of $N$ omit a residue modulo three. This explains the jump from $220$ to $660$.

On three axes, consider the three slices obtained by fixing the first digit. Each phase reaches two slices. Two visits always miss a common point of a $3\times3$ slice, even with its all-zero corner removed. The [digit witnesses](HelixDigitWitness.lean) use $2,5,11$ to supply the three independent choices of residue two.

- At $N=330$ the two nonzero slices each need at least three contributions. The remaining slice needs at least one. Seven contributions require four visits. The phases $000,100,010,001$ suffice.
- At every positive multiple of $990$ each slice needs at least three contributions. Nine require five visits. The phases $000,011,101,110,222$ cover the entire cube, so five visits suffice at **every** three-axis height.

Here a phase specifies the remainders of the exponents. The actual locations must also separate the corresponding phase functions. For $660$ use the first location in the table and the three cyclic rotations of $(9,42,19)$. For $1{,}980$ use its first location, the three cyclic rotations of $(21,16,58)$ and $(8,23,68)$.

[Slice lower bounds](HelixSliceCount.lean) · [Sharp schedules](HelixAdaptiveGap.lean) · [Lean scope](../../../lean437/scopes/helix-adaptive.json)

[The least forward step](HelixForward.md) proves that you can also continue directly from the first visit. [Try it on the three axes](../../../../site/widgets/helix-two-visits/index.html).
