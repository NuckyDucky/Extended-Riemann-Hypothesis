# Ordered prime groups in the discriminant −23 cylinder

The splitting field of $x^3-x-1$ has three root labels. At each unramified rational prime $p$, the permutation of those labels gives a coefficient $c_p$. A three-cycle has $c_p=1$, a transposition has $c_p=0$, and a completely split prime, marked green in the cylinder, has $c_p=-2$. The prime 23 is omitted. At cutoff $x$ the box contains $x/2\le p<x$. Its raw score is the sum of $c_p\log p$ over those primes. The cylinder divides that score by $\sqrt{x}$. Its smaller volume $M(X,Y)$ is the smaller of the positive and negative integrals, each taken with respect to $d\log x$ from $X$ to $Y$. [Prime weights from the ordered quaternion path](../../validation/dottie-score/dedekind-mixed-theta/PrimeHornOrderedPath.lean) · [Area and volume](../../validation/dottie-score/dedekind-mixed-theta/PrimeHornSexticVolume.lean)

## What four primes and five primes do at 180

The box at $x=180$ contains the primes from 90 through 179. Nine of them have nonzero weight. Read the count from left to right.

| Prime | 101 | 127 | 131 | 139 | 151 | 163 | 167 | 173 | 179 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Coefficient | −2 | +1 | +1 | +1 | +1 | +1 | −2 | −2 | +1 |
| Running count | −2 | −1 | 0 | +1 | +2 | +3 | +1 | −1 | 0 |

The first four contribute $+1$ in count and the next five contribute $-1$. The log weights tell us which side is larger. The six cycle primes have a larger product than the squared product of the three greens. Lean gives the exact raw score

$$
\log\frac{127\cdot131\cdot139\cdot151\cdot163\cdot179}
               {(101\cdot167\cdot173)^2}
=\log\frac{10188433133761}{8514671476081}
\simeq +0.17946234.
$$

Three primes already exhibit the other sign. When 47, 59 and 71 are all present, their contribution is $\log(47\cdot71/59^2)=\log(3337/3481)<0$. In this example the green lies exactly halfway between the two cycles. Both examples use the actual coefficients obtained by counting roots of the cubic modulo each prime. [Whole box at 180 and exact counts](../../validation/prime-cylinder/SexticFourFive.lean) · [Symmetric triple and the green primes 59, 101, 167 and 173](../../validation/prime-cylinder/SexticTrioExamples.lean)

## What the order measures

Take any finite ordered set $p_1<\cdots<p_n$ of unramified primes. Put $H_j=c_{p_1}+\cdots+c_{p_j}$. When $H_n=0$, summation by parts gives

$$
\sum_{j=1}^{n}c_{p_j}\log p_j
  =-\sum_{j=1}^{n-1} H_j\log(p_{j+1}/p_j).
$$

At 180 the gap from 101 to 127 carries $H_1=-2$ and contributes $+2\log(127/101)\simeq+0.45813$. The gap from 131 to 139 carries zero. The eight gap contributions, with their signs, give the value above. If $|H_j|\le B$ throughout the group, its total log weight has magnitude at most $B\log(p_n/p_1)$. Neutral primes can split a gap without changing its contribution. For $n$ active primes with $g$ greens the final count is $n-3g$. [Sextic gap identity, finite bound and count](../../validation/prime-cylinder/SexticPrimeNTuples.lean) · [Summation by parts in the pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0493595ecd5da8ef14742febab99728f98e948e8/Mathlib/Algebra/BigOperators/Module.lean#L57)

The quaternion readings record which action occurred at each prime, including the sense of a three-cycle once the root labels have been chosen. For three actions with paints $Q_1,Q_2,Q_3$, set $a=Q_1i$, $b=Q_2j$, $c=Q_3k$. Keep $S=a+b+c$, $T=a+b$, and $R=a+c$. Then $a=T+R-S$, $b=S-R$ and $c=S-T$. Multiplying on the right by $-i,-j,-k$ respectively returns the three paints. This inverse uses no division and works over any commutative coefficient ring. For any number of paints, successive marked sums recover every input once its right unit and inverse are recorded. [Quaternion encoding and inverse](../../validation/prime-cylinder/SexticTriplePaint.lean)

When the unweighted count returns to zero, the raw log score can have either sign. In fact the raw log score of a finite set vanishes exactly when every prime in the set has coefficient zero. Equality would make the product of the three-cycle primes equal to the square of the product of the green primes. These products have disjoint prime factors, so both must equal one. This explains why the sign at 180 survives the return of the count to zero. [Prime products and the exact zero criterion](../../validation/prime-cylinder/SexticLogCancellation.lean)

## A closed-form bound from the largest rise and fall

Fix a lower cutoff $X>1$ and an upper cutoff $Y\ge X$. Read the primes in $[X/2,Y)$ in increasing order. These are all the primes that can enter a box as its cutoff travels from $X$ to $Y$. Start with $F_0=0$. Add $1$ at each three-cycle, subtract $2$ at each green, and carry the current value through a swap. Include the initial and final counts. Define

$$
D_{\rm rise}=\max_{i\le j}(F_j-F_i),\qquad D_{\rm fall}=\max_{i\le j}(F_i-F_j).
$$

Lean proves the following unconditional inequality for the actual sextic weights. Both maxima are attained. The same formula applies however many green blocks the window crosses.

$$
M(X,Y)\ \le\ \frac{4(\log X+2)}{\sqrt X}\min\{D_{\rm rise},D_{\rm fall}\}.
$$

For example, to use the fall, keep the highest count seen so far. That running high only increases, so its increments put weight on one side of every box. The distance from the running high to the current count stays between zero and $D_{\rm fall}$. Centering that interval leaves a sequence of magnitude at most $D_{\rm fall}/2$. The existing log-weight integral estimate applies to this sequence across both moving edges of the box. Reversing all signs gives the rise bound. [Finite extrema and unconditional cylinder bound](../../validation/prime-cylinder/SexticCountExcursions.lean#L120) · [Whole-window integral estimate](../../validation/prime-cylinder/SexticPrefixVolume.lean)

Here $K$ is the degree-six field obtained by adjoining all three roots of $x^3-x-1$ to $\mathbb Q$. Dedekind RH for $K$ says that each zero of $\zeta_K(w)$ with $0<\Re w<1$ satisfies $\Re w=1/2$. [Field definition](../../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Field.lean#L91) · [Degree six](../../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Quadratic.lean#L91) · [Critical-line statement in Lean](../../lean-ideal73/FieldTarget.lean#L22)

To deduce this statement, it suffices that for every $0<\varepsilon<1/2$ there is a fixed $\delta>0$ and arbitrarily large $X$ for which, on $[X,X^{1+\delta}]$,

$$
\min\{D_{\rm rise},D_{\rm fall}\}\le X^{1/2+\varepsilon}.
$$

The direction may change from window to window. Taking $\varepsilon=\kappa/2$ in this hypothesis absorbs the logarithmic factor and gives the cylinder budget $X^\kappa$. Lean also proves the contrapositive directly. A nontrivial zero of $\zeta_K$ off the critical line would give one $0<\varepsilon<1/2$ such that, for **each** fixed $\delta>0$, **every** sufficiently late window has a rise and a fall both larger than $X^{1/2+\varepsilon}$. The threshold for how late the window begins can depend on $\delta$. The frequency of windows meeting the displayed upper bound is the arithmetic hypothesis of this implication. The linked Dirichlet proof supplies the rational input. [Sextic implication](../../validation/prime-cylinder/SexticCountExcursions.lean#L148) · [Forced rises and falls](../../validation/prime-cylinder/SexticCountExcursions.lean#L169) · [Dedekind volume criterion](../../validation/prime-cylinder/DirichletFieldApplications.lean)

## Which zeros could contribute to the two swings?

Write $w=\beta+i\gamma$. The earlier height count already puts every zero of the class factor through $|\gamma|\le31$ on the critical line. The earlier zero-free strip excludes $\beta>7/8$ in the open critical strip. The quaternion quotient identifies the square of the class factor at the same $w$ where the sextic zeta function is evaluated. With the linked rational Dirichlet theorem supplying the quadratic base, Lean reduces Dedekind RH for this sextic to nonvanishing of the class factor throughout $1/2<\beta\le7/8$, $\gamma>31$. A certified Dottie disk excludes every candidate it contains. [Field reduction and same-input quaternion proof](../../validation/prime-cylinder/SexticContributionAudit.lean#L14) · [Height, strip and Dottie exclusions](../../validation/prime-cylinder/SexticContributionAudit.lean#L37)

Suppose the sextic zeta function vanishes at a point $w$ to the right of the critical line in the strip. Choose any $0<\eta<\beta-1/2$ and fix any $\delta>0$. The earlier area theorem gives $M(X,X^{1+\delta})>X^\eta$ for every sufficiently large $X$. Applying the ordered-count upper bound to those same windows gives

$$
\min\{D_{\rm rise},D_{\rm fall}\}>
\frac{X^{1/2+\eta}}{4(\log X+2)}.
$$

The real part of that particular zero determines how large an exponent we may choose. Conversely, for a proposed $w$, one admissible $\eta$ and one fixed $\delta$ suffice. If either movement is at or below the displayed threshold on arbitrarily late windows, the sextic zeta function is nonzero at $w$. The count threshold is independent of $\gamma$. Once the same windows satisfy it for one exponent $\eta$, they exclude every zero in $1/2+\eta<\Re w<1$, simultaneously at all heights. The smaller movement may switch direction between windows. [Bound from the specified field zero](../../validation/prime-cylinder/SexticContributionAudit.lean#L49) · [Exclusion from recurrent small movements](../../validation/prime-cylinder/SexticContributionAudit.lean#L84) · [Underlying two-sided prime-area theorem](../../validation/dottie-score/dedekind-mixed-theta/Discriminant23PrimeArea.lean)

I also searched the compiled cylinder, Dottie, gcd, cutoff and height results for three statements and their negations. The Lean goals were `CofinalExcursions P`, `CofinalSexticVolumes` and `DedekindZetaRH Discriminant23GaloisField`. Lean’s `exact?` recovered the strict join bound at 829 and the implication from the cofinal count bound to Dedekind RH as controls. The same search left all six unconditional goals open. The zero test above has its own kernel-checked proof. [Exact queries and Lean output](../../verification/mellin-root-peeling/ordered-contribution-search.txt)

## Carrying the count through the moving box

Remove selected primes from the box at every cutoff. If their cumulative unweighted count stays between $L$ and $H$, Lean bounds the change in the **whole** smaller volume by

$$
4(H-L)\frac{\log X+2}{\sqrt X},\qquad 1<X\le Y.
$$

Both edges of the box matter. A prime enters just after cutoff $p$ and leaves just after $2p$. The proof compares the two count prefixes that determine each slice, restores the logarithms by summation by parts and integrates the difference over the whole window. The bound is independent of $Y$. [Log-weight prefix and integral](../../validation/prime-cylinder/SexticPrefixVolume.lean) · [Actual removal and range estimate](../../validation/prime-cylinder/SexticPrimeNTuples.lean)

A group of two cycles and one green starts and ends at zero. Its count stays between $-2$ and $2$. For any number of chronologically separated such trios, at most one is unfinished at a given prime cutoff. Removing all of them changes the smaller volume by at most $16(\log X+2)/\sqrt X$. If their spans overlap, the same proof multiplies this bound by the maximum number simultaneously unfinished. To remove actual primes once, assign each prime to a single trio. [Ordered trio counts and three consecutive block joins](../../validation/prime-cylinder/SexticQuaternionTriples.lean) · [Whole-window trio bound](../../validation/prime-cylinder/SexticTrioWindow.lean)

## Spire rotations between green primes

On each block starting with a green prime $g$, choose a height shift $h_g$ with $h_g^2\le g$. The block before the first green has shift zero. Projecting the recovered spire rotation onto the phase of its own prime changes $M(X,Y)$ by at most $64\pi^2(\log X+2)/\sqrt X$ for $X\ge4\pi$. This allows a new shift after every green and a new schedule on every window. For separated trios, the combined comparison replaces $64\pi^2$ by $64\pi^2+16$. [Mellin root marks](../../lean/SuperZeta/MellinAdaptiveMarks.lean) · [Per-green shifts](../../validation/prime-cylinder/SexticGreenRotations.lean) · [Combined estimate](../../validation/prime-cylinder/SexticTrioWindow.lean)

For each $0<\kappa<1/2$ the entire joined volume stays below $X^\kappa$ on every sufficiently late integer window $[X,Y]$ with $Y-X\le X^{3/4}$, uniformly over the allowed shifts. The actual join across 821, 829 and 853 has smaller volume strictly between zero and $5/8$. On the wider windows $[X,X^{1+\delta}]$, the sum of the smaller volumes of the short green blocks contributes at most $4\delta(1+\delta)(\log X)^2$. Here a block $[a,b]$ in log coordinates is short when $\lceil e^b\rceil-\lceil e^a\rceil\le2e^{a/2}$. The identity retains the signed net across **every** block when computing the join. [Integer windows and the 829 join](../../validation/prime-cylinder/SexticJoinedWindows.lean) · [All green ranks and the short-block sum](../../validation/prime-cylinder/GreenBlockVolume.lean)

## Replay the proofs

The spire reconstruction uses the repository’s Lean 4.19.0 pin. The field application uses its pinned Lean 4.35.0-rc3 compiler and Mathlib revision. The replay transcripts record source hashes and axiom reports. [Spire replay](../../verification/mellin-root-peeling/green-block-spire-audit.txt) · [Prime-group and green-block replay](../../verification/mellin-root-peeling/green-block-field-audit.txt) · [Log cancellation and excursion replay](../../verification/mellin-root-peeling/green-excursions-field-audit.txt)

For the field replay, run the following from the repository root with the compiled field import directories listed in `FIELD_IMPORTS`. For the second command, put the absolute path to the first command’s output directory at the head of a copy of that list, `EXCURSION_IMPORTS`. All three stages start in empty directories, compile the selected sources, check every printed axiom report and replay the selected modules with LeanChecker. [Field replay driver](../../validation/prime-cylinder/replay.py) · [Field setup](axial-trace-and-mellin-rotation.md#reproducibility)

~~~sh
python validation/prime-cylinder/replay.py green-blocks --lean LEAN --mathlib MATHLIB --imports FIELD_IMPORTS --stage green-stage
python validation/prime-cylinder/replay.py excursions --lean LEAN --mathlib MATHLIB --imports EXCURSION_IMPORTS --stage excursion-stage
python validation/prime-cylinder/replay.py contributions --lean LEAN --mathlib MATHLIB --imports CONTRIBUTION_IMPORTS --stage contribution-stage
~~~

For the third command, prepend the absolute path of `excursion-stage` to `EXCURSION_IMPORTS` and save that list as `CONTRIBUTION_IMPORTS`. The final stage first rebuilds the complex character model and its moment bounds from the published sources. Older field caches contain earlier definitions with the same module names. It then checks the combined field, Dottie and prime-count theorems, and prints axiom reports for the five earlier results used in the audit alongside the five combined statements. [Combined field and excursion replay](../../verification/mellin-root-peeling/green-contributions-field-audit.txt)
