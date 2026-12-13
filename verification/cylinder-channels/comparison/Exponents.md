# Which exponents can we use?

Fix an integer $q\ge2$ and put $m=b^J$, $X=m^2b^{100}$. There are three distinct questions. How much of a smooth prime reading survives rounding? When does a proposed pole force that reading? How can the field comparison rule it out?

## Every natural exponent in the rounding implication

[OrbitAny.rounded](source/OrbitAny.lean) checks the implication of OpenAI math's `Primes.Round.Statement` with its lower bound on $J$ removed. For each fixed $q$, [simultaneous](source/OrbitAny.lean) even admits every $J$ with $(2000J)^2\le b$ once $b$ is sufficiently large. This last threshold depends only on $q$.

For $J\ge1$ the construction uses $N=m^2 b^{60}$ cells, trims $1/(m^{32}b^{66})$ at each end in log coordinates, and loses at most $2/(mb^{25})$ throughout the dilation window. At $J=1$ this costs at most $2/b^{26}$ against an allowance of one. The [finite estimate](source/OrbitDenseRates.lean) assumes $b>1$, $4\log q\le\log b$, $10\le\log b$ and $(2000J)^2\le b$. [OrbitDenseRound.uniform](source/OrbitDenseRound.lean) specifies the smooth reading and prime weights.

The earlier sparse grid put at most one sample in a cell. [OrbitDenseEnergy](source/OrbitDenseEnergy.lean) pays a factor $2(\log q/N)U+1$ in the sum of squares when primes share cells, with $U=Xb^2$. At a boundary we first try the global integer gap between square cuts. If it is too small to isolate one prime, the same failed gap test implies $m\le b^7$ in the parameter range above. [OrbitCrowd](source/OrbitCrowd.lean) then counts all contacts in the boundary strips. The product argument still chooses a single painting valid for all real translations.

## The endpoint

For $J=0$, $m=1$. The [zero-exponent proof](source/OrbitZero.lean) bounds the smoothed prime sum by $\log U(1+\log U)$, eventually less than $2b$. Thus the smoothed premise forces the dilation band to be empty. Independently, [OrbitZeroField](source/OrbitZeroField.lean) proves that the upper interval count of any regular dilation band at $m=1$ is zero. The universal excess condition on this band holds for every weight. A useful no-excess assertion must exclude that case.

[OrbitRegular](source/OrbitRegular.lean) proves the complementary facts for $J\ge1$. Every regular dilation band is inhabited for $b\ge2$, and some fixed $c>0$ works for genuine regular triples at every sufficiently large $b$, including powers of $q$.

## From a pole to the prescribed center

The first version takes the Gaussian formula as an input. [OrbitLeader](source/OrbitLeader.lean) resolves a tied maximum by choosing the smallest real part. [OrbitPhase](source/OrbitPhase.lean), [OrbitSignal](source/OrbitSignal.lean) and [OrbitPacking](source/OrbitPacking.lean) give positive intervals and control their count. [OrbitSpread.geometric](source/OrbitSpread.lean) needs only

$$
  0<J,\qquad \frac12+\frac{51}{2J+100}<\Re\rho<1
$$

in addition to the analytic hypotheses. The number 51 follows exactly from $\log(b/m)=(-1/2+51/(2J+100))\log X$. For example, $\Re\rho=3/4$ passes this strict test starting at $J=53$.

To prescribe any physical $J$, choose an integer $A\ge2$, set $b=t^A$ and $J'=A(J+50)-50$. [OrbitRescale](source/OrbitRescale.lean) gives

$$
  X(t,t^{J'})=X(b,b^J), \qquad
  \frac{t}{t^{J'}}=\frac{b/b^J}{t^{51(A-1)}}.
$$

For any proposed pole with real part above $1/2$, a single $A$ suffices for every $J\ge0$. [OrbitCenters.all](source/OrbitCenters.lean) produces a nonempty band and a reading at that exact center with the refined threshold. [OrbitCenters.no_pole](source/OrbitCenters.lean) shows it suffices to obstruct one choice of $J$ and $q$ per $A$. Both regularity conditions here are at $(t,t^{J'})$. Both bands lie in $[1/b,b]$, and for $J>0$ the dilation band also has physical regularity with constant $c/J'$. The threshold changes with resolution. The formula does not give the unmodified $b/m$ excess for every pole at every fixed $J$.

## When the base is between powers

[OrbitRecenter](source/OrbitRecenter.lean) takes $t=q^n$ with $t^A\le b<(qt)^A$. Write $\lambda=X(b,b^J)/X(t,t^{J'})$. The image of the dilation band under $s\mapsto\lambda s$ lies inside $[1/b,b]$ for every sufficiently large $b$. Each normalized argument satisfies

$$
 \frac{\lambda s}{X(b,b^J)}=\frac{s}{X(t,t^{J'})}.
$$

The positive reading and the upper bound can choose the digit interval separately. [OrbitRecenterUnique](source/OrbitRecenterUnique.lean) forces the two choices of $n$ to agree. [OrbitObstruction](source/OrbitObstruction.lean) then needs an upper obstruction at only an unbounded set of physical centers.

The stronger regularity results below concern the exact powers $b=t^A$, with $A\ge12$ chosen to meet the pole condition. Each uses the transported threshold $t/t^{J'}$.

| Prescribed exponent | What agrees at both resolutions |
| --- | --- |
| $J\ge3$ | [OrbitThird](source/OrbitThird.lean) uses one $H$, one fundamental band $L$, and the same trimmed core. |
| $J=2$ | [OrbitTwo](source/OrbitTwo.lean) keeps $H$ and $L$. Both nested cores give the full threshold. The inner core is shorter and has the physical buffer. |
| $J=1$ | The physical dilation condition still transfers. The general reading theorem only requires auxiliary regularity for $L$ and its core. |
| $J=0$ | The auxiliary band is inhabited. The unrecentered physical dilation band is necessarily empty. |

[OrbitTrim](source/OrbitTrim.lean) identifies a constraint on using one trim when the cell count is at least the square of the auxiliary mass. This concerns that choice of mesh and trim.

## Choosing the direction before the digit base

The direct [Gaussian argument](source/OrbitGaussUniform.lean) fixes a pole and its direction before choosing $q$. It uses OpenAI's lower contour estimate for the selected direction, and [OrbitGaussRead](source/OrbitGaussRead.lean) retains the explicit error factor $(\log q)K\exp((-1/2+3\delta)T)$. [OrbitGaussCenters.all](source/OrbitGaussCenters.lean) chooses one $A$ for all $J$. For each $J$, one direction and one positive regularity constant then work for every $q>1$. The bands and late-base threshold can depend on $q$.

[OrbitGather](source/OrbitGather.lean) allows the obstruction to choose a member of a fixed finite family of digit bases at each tested physical center. It also gives a single recurring direction on an unbounded subset of any prescribed unbounded set of exponents.

## A smaller gain suffices

Given the excess assumption, [OrbitCeiling.prices](source/OrbitCeiling.lean) bounds the gain by any fixed $\varepsilon>0$ at every sufficiently late scale. The earlier bound was $4+\varepsilon$. [OrbitLow](source/OrbitLow.lean) separates the number of signals from the resolution charged for each one. [OrbitHigh](source/OrbitHigh.lean) extends the sensor family with arbitrarily small extra cost per lane. Both steps use upstream arithmetic and tensor results. [OrbitSurplus](source/OrbitSurplus.lean) gives explicit sufficient thresholds for paying the carry from the extra digits.

## Dependencies and checks

These results use the regular bands, Gaussian interface, and mesh definitions of [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The direct [Frobenius density](source/OrbitFrobDensity.lean) uses its Tauberian theorem. [OrbitCap](source/OrbitCap.lean) supplies the comparison with this density proof. In the original upstream environment the type `ScaleParams` still encodes $100000\le J$. The rounding, center and endpoint theorems above use the numerical variables directly.

The [module inventory](evidence/modules.json) and [Lean output](evidence/lean-reports.txt) bind these sources to their local Lean 4.35 builds, axiom audits and module replays. Hosted checks validate that record and separately recompile a subset. A module replay uses its imports. Replay from an empty kernel is reported separately for each final theorem.
