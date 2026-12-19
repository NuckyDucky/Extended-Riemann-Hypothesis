# Two samples at the same height

*Research note · 19 December 2026 · Nick Scott*

I can test for zeros in the right half-strip using only pairs of values. Let $K$ be a number field, $F$ its entire mixed-theta reading and $P_m$ its centered even Taylor truncation of degree at most $2m-2$. I compare each sample with the point halfway back to the critical line at the same height,

$$
 \tau(\tfrac12+x+it)=\tfrac12+\tfrac{x}{2}+it.
$$

The [Lean proof](HalfStep.lean) uses the original $F$ and $P_m$. It needs neither a zero table nor an assumed positivity formula for a logarithmic derivative.

## A criterion with a free factor

Fix **any** sequence $m(j)\to\infty$ of truncation indices. It can grow much more slowly than the denominator $j$ of the grid. Use the [boxes](MovingBoxes.md) $B_b$. The following statement is equivalent to $\mathrm{RH}(\zeta_K)$.

> For every requested size $R$ there is a finite $A\ge0$ such that at arbitrarily large positive integers $j$ one can find a $b\ge R$ with
>
> $$
> \left|P_{m(j)}(\tau z)\right|\le A\left|P_{m(j)}(z)\right|
> \quad\text{at every } z\in B_b\cap j^{-1}(\mathbb Z+i\mathbb Z).
> $$

The grid of outer samples is finite. The inner samples have denominator dividing $4j$ and can lie outside $B_b$. An integer factor is enough by rounding $A$ up. For real rational coefficients, one can square and clear denominators. The exact mixed-theta coefficients are analytic quantities. Passing to approximations requires error control.

The factor may depend on the requested size. It must work along all the selected visits for that request. A factor chosen after each finite grid could conceal arbitrarily large ratios.

## What forces failure

If the field condition fails, there is a right-half-strip zero $s$ with $F(\tau s)\ne0$. Otherwise, starting with any such zero, the points $\tau^n s$ would be distinct zeros tending to $1/2+i\Im s$. Analyticity would force $F$ to vanish identically. This contradicts the finite order of vanishing at the starting zero.

Put $v=|F(\tau s)|>0$. Round both coordinates of $s$ to get a point $w_j$ of the $1/j$ grid tending to $s$. All sufficiently late $w_j$ belong to one fixed box and every larger box. Local uniform convergence gives

$$
 |P_{m(j)}(w_j)|\longrightarrow0,\qquad
 |P_{m(j)}(\tau w_j)|\longrightarrow v .
$$

Thus a single positive additive tolerance $\eta=v/2$ defeats **every** proposed finite factor. For each such factor and all sufficiently large $j$,

$$
 |P_{m(j)}(\tau w_j)|>A|P_{m(j)}(w_j)|+\eta .
$$

Only the starting index may depend on $A$. The tolerance, the witness and the minimum box do not. The proof works verbatim with any locally uniformly converging approximations in the open right half-strip.

Conversely, in the zero-free case take $b=R$. The minimum of $|F|$ on $B_R$ is positive and the maximum on $\tau B_R$ is finite. Uniform approximation on these two compact sets gives one factor for **every** sufficiently late grid. This direction uses compactness.

## A fixed factor in a growing box

For the particular schedule $m(j)=j,\ b_j=\lfloor\sqrt j\rfloor$ the [written derivative estimate](MovingBoxes.md) gives an additional fact. The preceding criterion holds with $A=1$ and **strict** comparison at every point of the box for all sufficiently large $j$ if the field condition holds. Apply that estimate along the horizontal segment from $\tau z$ to $z$. Its distance from the critical line is at least $1/[2(b_j+5)]$. In the proof there, replacing $b_j+5$ by $2(b_j+5)$ in the lower bounds changes only the constants. The same holds with the stated dyadic errors.

Failure still gives a fixed open patch of reversed comparison. This supplies a finite sign criterion using $|P_j(z)|^2-|P_j(\tau z)|^2$ without a derivative. The fixed schedule and its approximation bounds are written analysis. The free-factor theorem and the simultaneous obstruction are formalized.

## Switching measurements

[MovingChoice](MovingChoice.lean) lets the requested size $R$ grow. For each $R$ one can choose a finite factor $A$ and a finite list $V$ of strengths, then ask for arbitrarily late indices $j$ at which any one of four tests passes.

- Test every integer coefficient row of length $j+1$ in one box of height $R\le H\le j$ against the [finite prime inequality](AdaptiveHeight.md). The paint can depend on the row.
- Pass the original simultaneous Newton Gram test at $j$ with its prescribed budget.
- Pick any $b\ge R$ and $C\in V$ with $C\ge R+1$. The [recovery area](MotionArea.md) in $B_b$ must be at most $\pi/(16C^2)$.
- Pick any $b\ge R$. Pass the pair comparison above with $m(j)=j$ and additive tolerance $1/(R+1)$.

The box, the strength within the list, and the choice of test may all change from one visit to the next. Monotonicity of the recovery set in the box and a finite intersection of eventual bounds handle the area test in Lean. The [separate analytic proof](MotionArea.md#4-a-moving-dottie-test-for-a-number-field) removes the need for a finite list by giving simultaneous failure for all large strengths. The exact four-test equivalence uses the field-to-Newton direction for necessity.

The independent arithmetic problem is to supply enough successes for unbounded requirements. Neither selecting a favorable paint on one row nor checking a finite collection of boxes settles that question.
