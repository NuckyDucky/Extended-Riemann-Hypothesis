# One integer polynomial at every late cutoff

I wanted to know whether the Hankel sign, the list of Newton moments and the area of the recovering part of the cylinder could fail for different fields. For a **fixed** number field $K$, the three tests are equivalent. I also obtain a finite test using integer coefficients. If the field fails, one fixed polynomial witnesses failure at every sufficiently large stage.

## The finite test

Use $G_K$ and $S_{K,T}$ from [the prime comparison](PrimeComparison.md). At stage $n$ put

$$
\mathcal B_n=\left\{\sum_{i=0}^n z_i X^i : z_i\in\mathbb Z,\ |z_i|\le n\right\},
\qquad H_{K,n}(p)=G_K(p)-S_{K,2n}(p).
$$

The sum runs over prime ideal powers with $k\log N\mathfrak q\le 2n$. A stage passes if $H_{K,n}(p)\ge-1$ for every $p\in\mathcal B_n$. The box contains $(2n+1)^{n+1}$ vectors, including leading zeros. Each comparison is between real numbers. Finiteness alone gives no bound on the precision needed to decide a sign.

[CommonCutoff.lean](CommonCutoff.lean) proves these statements in the namespace `FieldTarget.CylinderThesis`.

* **field_iff_pass** gives $\mathrm{RH}(\zeta_K)$ if and only if arbitrarily late stages pass. Under the field condition every sufficiently late stage passes.
* **pass_iff_leading**, **pass_iff_gram** and **pass_iff_region** replace the field condition with the [leading determinants](Leading.md), the [Newton lists](LiuNewtonGram.lean) or the [area bound](LiuTurnCrescent.lean).
* **statement_iff_pass** quantifies the equivalence over every number field. This is where the all-field quantifier enters.

## Why fixed coefficients detect a failure

[IntegerCylinder.lean](IntegerCylinder.lean) uses zero amplitude in [finite_limit](SquarePrimeBump.lean). For a fixed polynomial $p$ padded with zeros,

$$
H_{K,n}(p)\longrightarrow F_K(p)=Q_0((1-2X)p).
$$

If the field condition fails, $F_K$ is negative somewhere. Given $M\ge1$, rescale the polynomial to make the value strictly less than $-M$. At a fixed degree this is a strict inequality for a continuous quadratic form. I can approximate the coefficients by rationals while retaining the inequality. Clearing the finitely many denominators multiplies the negative value by the square of a positive integer. It can only become more negative. The resulting integer polynomial depends on $K$ and $M$ and works for all sufficiently late $n$ by convergence. Eventually the same vector, padded with zeros, belongs to every $\mathcal B_n$.

For the other direction, under the field condition [eventual_test](SquarePrimeMatrix.lean) gives the uniform estimate

$$
H_{K,n}(p)\ge -(99/100)^n \sum_{i=0}^n (z_i/2^i)^2
\ge -(99/100)^n(n+1)n^2
$$

for every vector in the box and all sufficiently large $n$. The final error tends to zero. I have no independent proof that the boxes pass arbitrarily late.

## What the same index means

[CylinderThesis.lean](CylinderThesis.lean) proves the area comparison for one field. If its field condition holds, then on every fixed box there is a strength threshold above which the recovering set is empty for all sufficiently late truncations. If the field condition fails, the [forced crescent](LiuTurnCrescent.lean) exceeds the budget $\pi/(16C^2)$ on every sufficiently large box and at every sufficiently large fixed strength $C$, once the truncation is sufficiently late.

Fix any prefix rule $B$. In **common_failure**, after choosing the polynomial, box and strength, the same late integer $j$ witnesses all three failures. It sets the prime log-norm cutoff $2j$, selects the Newton centre $j+2$ with radius $j+2-1/2-1/(j+3)$, and indexes the geometric truncation. Each Newton list retains its own stride and prime cutoff. In **common_success** the geometric strength may vary above the threshold for the fixed box.

These implications pass through the field criterion. They supply no numerical conversion of a prime deficit into a geometric area or of one test's first failing index into another's. A direct quantitative comparison is a separate question.

## The cubic splitting field

For the splitting field of $X^3-X-1$, the [interval calculation](s3-height/README.md) covers every stage when $|z_i|\le\min(n,10^{83})$. Thus the fixed witness with margin one, if it exists, must have some coefficient of absolute value greater than $10^{83}$. The calculation leaves open the case of unbounded coefficient height.

## Reflection

[NilpotentCutoff](NilpotentCutoff.md) splits each row into $u+v$ on disjoint sets of coefficient positions. The nilpotent coefficient of $H_{K,n}(u+\varepsilon v)$ records the difference between $H_{K,n}(u+v)$ and the mean of the two reflected readings. A fixed failure of the prime comparison defeats every such split, even if the split changes at each cutoff.

## Verification

Run the [Lean 4.37 checker](../../../lean437/README.md) with the [hankel scope](../../../lean437/scopes/hankel.json). Its root `NilpotentCutoff` imports `CommonCutoff` and both prerequisites. This group excludes the historical OpenAI namespace. It does not invoke the archived finite-grid conclusion.
