# Persistent deficits on the Green progression

**Result.** For a Galois number field, a signed average of the existing Green scores on the same progression reconstructs the normalized tent deficit up to a logarithmic error. This gives an equivalent version of the [one-sided grid condition](XiWindow.md) that counts only centers of persistent blocks above an explicit threshold. A cofinal upper bound for those centers remains to be proved.

## A finite comparison on the same grid

Write $d=[K:\mathbb Q]$, $c=(\log 2)/2$ and $J_n=\{n,\ldots,n^2-1\}$ for $n\ge2$. Let $S_K(x)$ sum $d_K(p)\log p$ up to $x$, with $d_K(p)$ the number of degree-one primes over $p$. Write

$$
\Delta_K(y)=y/2-S_K(y)+S_K(y/2),\qquad
P_K(X)=X\int_X^{2X}\Delta_K(y)\frac{dy}{y^2}.
$$

For any number field, take the step-$n$ samples $\Delta_K(nj)$. For Galois $K$, the existing [Green cell score](CylinderRankData.lean) is

$$
f_K(i)=i-\lfloor i/2\rfloor-d\sum_{i/2<p\le i,\ p\text{ splits completely}}\log p.
$$

[XiCell](XiCell.lean) uses [the prime-fiber identity](CylinderRankPrime.lean) to show $\Delta_K(i)=f_K(i)-(i\bmod 2)/2$ once $i\ge2|\mathop{\mathrm{disc}}\nolimits K|$. The correction is exactly half a unit at odd sites. Below that cutoff ramification can affect the equality. For a general field we retain the degree-one samples.

Integrating each constant sample on its own interval gives the signed sum

$$
R_n(k)=k\sum_{j=k}^{2k-1}\frac{\Delta_K(nj)}{j(j+1)}.
$$

The sum retains the original integer stride $n$. Its upper range extends beyond the cube for the largest tents. Put $D_n(k)=[P_K(nk)]_+/\sqrt{nk}$, $H_n(k)=[R_n(k)]_+/\sqrt{nk}$ and $E_n=1+16d\log n$. The [oscillation estimate](XiOscillation.lean) and [quadrature](XiQuadrature.lean) give

$$
|P_K(nk)-R_n(k)|\le nE_n/2,\qquad |D_n(k)-H_n(k)|\le E_n/2.
$$

[XiRows](XiRows.lean) checks the degree-one version for every field and identifies the two sums beyond the discriminant cutoff. [XiGreen](XiGreen.lean) handles the completely split scores directly. Both combine signs before taking the positive part. [XiTransfer](XiTransfer.lean) controls the loss at every threshold on one common grid.

## What must persist

[XiLarge](XiLarge.lean) proves that a cofinal subpower bound for $G_n=\sum_{k\in J_n}D_n(k)/k$ is equivalent to that for $M_n=\sup_{t>0}t\sum_{D_n(k)\ge t}1/k$. The finite loss is $M_n\le G_n\le(1+3\log n)M_n$. A positive second-moment bound is sufficient.

[XiSlope](XiSlope.lean) uses the Chebyshev bound in Mathlib. [XiNeighbours](XiNeighbours.lean) supplies a fixed $C_K>0$ such that $D_n(k)\ge t>0$ implies $D_n(j)\ge t/2$ for every $j\in J_n$ satisfying

$$
|j-k|\le t\sqrt{nk}/(C_K n).
$$

A small radius may include only the center. At the endpoints the interval is clipped to the grid. Fix the constant furnished by this lemma once per field.

For $s>0$, let $B_n(s)$ consist of centers $k\in J_n$ where $H_n(j)\ge s$ for **every** grid index $j$ within radius $4s\sqrt{nk}/(C_K n)$. Then for $s\ge E_n/2$,

$$
\{k:D_n(k)\ge4s\}\subseteq B_n(s)\subseteq\{k:H_n(k)\ge s\}.
$$

[XiBlocks](XiBlocks.lean) proves the following condition equivalent to the original large-value bound. For every $\varepsilon>0$ and every $N$, there is an $n\ge\max(N,2)$ for which

$$
s\sum_{k\in B_n(s)}\frac1k\le n^\varepsilon
\quad\text{for every }s>0\text{ with }s\ge E_n/2.
$$

The same $n$ serves every threshold. Low thresholds are absorbed using the harmonic sum. The test counts centers with their harmonic weights, so overlapping neighborhoods need no disjointness hypothesis.

## Combining cylinder persistence and the Green price

[XiPressure](XiPressure.lean) uses the [cylinder region and forced volume theorems](CylinderThesis.lean). A forced volume obstruction is equivalent to failure of the field RH. It forces one $\varepsilon>0$ and, on every sufficiently late grid, a $t>2E_n$ such that the **same** set $A=\{k:D_n(k)\ge t\}$ satisfies

$$
n^\varepsilon<t\sum_{k\in A}1/k,\qquad
n^\varepsilon<2t\log n,\qquad n^\varepsilon<c|A|,
\qquad A\subseteq B_n(t/4).
$$

The [prime overlap identity](XiOverlap.lean) then gives

$$
\sum_p d_K(p)\log p\sum_{k\in A}\frac{T(nk/p)}{k\sqrt{nk}}
< c\sum_{k\in A}\frac{\sqrt{nk}}{k}-n^\varepsilon.
$$

The main term uses $\sqrt{nk}/k=n/\sqrt{nk}$. A Gemini review suggested the neighboring-site comparison and the prime overlap sum. Its proposed main term omitted the factor $n$. The verified result uses the corrected coefficient and requires no prime ideal theorem.

For the older [positive Green progression](../green-grid/GreenGridPowers.md), put $h_i=2/\sqrt i-2/\sqrt{i+1}$ and $Q_K(n,b)=\sum_{j=n}^{b-1} h_{nj}[f_K(nj)]_+$. Here $H_n$ uses the corrected split score. The finite comparison in [XiPrice](XiPrice.lean) and [XiBridge](XiBridge.lean) gives, for $b\ge2n^2$,

$$
s\sum_{k\in B_n(s)}1/k
\le\sum_{k\in J_n}\frac{H_n(k)}k
\le8nQ_K(n,b).
$$

The upper estimate counts the possible centers $k$ for one cell $j$ before summing over cells. It applies to the split-score formula over any number field. The comparison to the degree-one tent uses the Galois assumption.

The [filtered tail](../green-grid/GreenGridTail.lean) $T_K(n,r)$ equals $Q_K(n,n^{r-1})$. The new code rechecks this reindexing from [GreenGridPowers](../green-grid/GreenGridPowers.lean) and the width calculation from [GreenWordWeight](../green-grid/GreenWordWeight.lean) using the independent cylinder definitions. The historical arithmetic proof is outside the import closure.

For a Galois field, forced cylinder volume implies that some fixed $\varepsilon>0$ satisfies

$$
32nT_K(n,r)>n^\varepsilon
$$

for all sufficiently large $n$ and **all** integer $r\ge4$ simultaneously. Conversely, a cofinal estimate $8nT_K(n,r)\le n^\varepsilon$ for every $\varepsilon>0$ at one fixed $r\ge4$ supplies the block condition. The comparison costs a factor of $n$. The cubic cutoff alone misses samples at the upper end of the last tents. This estimate gives a sufficient route through the positive sum. The signed block criterion retains cancellations that this upper estimate discards.

## Lean entry points

| Declaration in the XiTent namespace | Conclusion |
|---|---|
| [large_iff](XiLarge.lean) | Weighted large values and the original grid bound are equivalent. |
| [persistent](XiPersistent.lean) | Failure forces a high threshold with many exceptional sites. |
| [green_iff](XiGreen.lean) | The signed split-score test and the degree-one large-value test agree for Galois fields. |
| [blocks_iff](XiBlocks.lean) | It suffices to count centers of persistent neighborhoods above the error threshold. |
| [green_pressure and row_pressure](XiPressure.lean) | The cylinder obstruction forces simultaneous neighborhood and prime overlap inequalities. |
| [green_blocks](XiPressure.lean) | The Galois block bound implies the field theorem, cylinder region, absence of forced volume, all fresh matrices and the finite-prime floor. |
| [block_ERH](XiBlocks.lean) | The degree-one block bound for every number field suffices for ERH. |
| [progression_pressure and progression_conclusion](XiBridge.lean) | The earlier Green price has explicit lower and sufficient upper tests. |

The [Lean 4.37 scope](../../../lean437/scopes/xi-window.json) has root `XiBridge`. The [source note on the one-sided argument](XiWindow.md) identifies Lin Xi's contribution. None of these results establishes the outstanding cofinal prime estimate.
