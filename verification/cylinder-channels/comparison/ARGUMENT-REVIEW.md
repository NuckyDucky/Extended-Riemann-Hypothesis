# What the signed determinant proves in CylinderERH

I traced [`CylinderERH.supplied_erh`](source/CylinderERH.lean#L70-L94) back to the prime estimate and checked the conclusion against `FormalTargets.ExtendedRiemannHypothesis`. The expanded statement in `entire` agrees with the supplied definition. For every number field $F$ in Lean's `Type` there is an entire $Z$ agreeing with $(s-1)\zeta_F(s)$ for $\Re s>1$. Every zero of $Z$ with $\Re s>0$ has $\Re s=1/2$.

[`upper_of_small`](source/CylinderERH.lean#L61-L68) assumes a bound for one painting. [`estimate`](source/CylinderERH.lean#L42-L59) proves a stronger one. It fixes one prime $q$ before the scale parameters. For each parameter choice, every sufficiently late regular scale admits a dilation $t$ that works for **all** paintings. The final theorem has no remaining estimate or RH hypothesis.

## Why a missed disk would violate the bound

For an embedding of $k$ in a Galois extension $K$ of $\mathbb Q$, let $D$ consist of the nonidentity automorphisms fixing $k$. Write $r_g(z)$ for the residue at $z$ of the prime series for the arithmetic Frobenius $g$. For $\Re z>1/2$ the [relative residue identity](source/RelativeLayer.lean#L20-L84) gives

$$
\sum_{g\in D}r_g(z)
=\frac{\mathrm{ord}_z\zeta_K}{[K : \mathbb Q]}
-\frac{\mathrm{ord}_z\zeta_k}{[k : \mathbb Q]}.
$$

In the open right half of the strip, RH for $k$ makes the second term zero. A zero of $\zeta_K$ therefore gives a nonzero residue at the same point for some $g\in D$. At every real $x$ with $1/2<x<1$, analyticity makes the first term nonnegative. This includes a possible **real zero of $\zeta_K$**. Conjugation makes the residues real there and the [Gaussian multiplier](source/PositiveSelection.lean#L262-L279) is positive. If one coefficient is nonzero and their sum is nonnegative, at least one is positive. [The selector](source/PositiveSelection.lean#L23-L69) uses that sign.

At the [rational start](source/RelativeSelect.lean#L59-L78) the full residue sum vanishes on this interval by ordinary real zeta nonvanishing. [RH for $\mathbb Q$](source/RelativeERH.lean#L24-L53) then follows by comparison and reflection. [`PaintedTower.lower`](source/PaintedTower.lean#L44-L54) applies the relative argument to obtain RH for the degree-eight field.

A [failed disk](source/RelativeDisk.lean#L43-L102) means that **no** finite witness passes there. Given a lower-field pass, this forces a nonzero layer sum. The [Gaussian selection](source/RelativeSelect.lean#L19-L34) and [rounding](source/CommutatorSelect.lean#L28-L46) produce excess at arbitrarily late scales for the chosen $q$. The parameters may depend on the obstruction. This supplies the actual scales needed for the contradiction, even if other choices of parameters admit no late scales.

## What the cylinder retains

The compositum and its commutator fixed field have degrees 24 and 8 over $\mathbb Q$. The [two turns](source/RelativeTwoTurns.lean#L50-L96) are inverses with [equal Frobenius mass](source/FrobeniusTurns.lean#L74-L85). The [painted matrix row](source/PaintedMatrixTurn.lean#L24-L56) recovers the indicator $I_p$ of a turn at $p\equiv1\pmod{12}$. For $p>23$, this is the [difference of the two complete-splitting indicators](source/RelativeTurnMass.lean#L28-L68), twice the mass of either turn.

At a regular scale set $m=b^J$ and $X=m^2b^{100}$. The [sample](source/PaintedDetCap.lean#L23-L42) $S$ consists of primes $p$ with $tp/X$ in the core band. Every sampled prime satisfies [$m^2b^{98}\le p$](source/RelativePaintedBand.lean#L22-L41) and [$p\le m^2b^{102}$](source/DeterminantScale.lean#L20-L43). Thus $n=24((m^2b^{102})!)^2$ clears the denominators for every admissible dilation. The [exact cost](source/DeterminantPaintedExact.lean#L21-L55) of the oriented matrix $T$ is

$$
\frac{\log\det T}{n}
=\sum_{p\in S} I_p\,\frac{p-1}{2p^2}\log p.
$$

Each retained prime's direction is readable from the [axis killed modulo $p$](source/PaintedOrientedCap.lean#L45-L63). The [determinant](source/OrientedPrimeTable.lean#L54-L92) multiplies the two prime products together, so its value is independent of the tags and their chronological order. [`reverse`](source/CylinderERH.lean#L27-L40) summarizes the [obstruction](source/PaintedDetCap.lean#L52-L66) at one scale. Excess for $g^{-1}$ occurs exactly when every dilation fails the strict test against $\log(q)/24+b/m$. Equality fails the test. A missed disk would therefore force failure arbitrarily late, contradicting `estimate` at the same parameters.

## Where the proof closes

[`prime_input`](source/PaintedTower.lean#L44-L56) applies [the comparison](source/CylinderComparison.lean#L19-L37) before any RH conclusion for the compositum. At the same prices and sufficiently late scale, an excess would cap every admissible gain at $4+1/8$, while the [digit construction](source/CylinderFloor.lean#L69-L103) yields a gain above that [ceiling](source/CylinderCeiling.lean#L119-L169). The comparison and selector use substantial [OpenAI math inputs](README.md#attribution), including Frobenius and Hecke analysis, Gaussian estimates, digit circuits, prices and extraction.

The [spire decoder](source/SpireTower.lean#L20-L47) recovers a painted label from its encoded phase. The spectrum calibrates that readout. [The rank test](source/DeterminantCopies.lean#L80-L109) converts the prime bound into an equivalent matrix bound by divisibility and Hadamard's inequality. One can also apply [`field_of_cap`](source/RelativeGrid.lean#L60-L84) directly to `prime_input`, lower-field RH and Frobenius analyticity. That shorter implication dispenses with encoding and orientation.

[`upper_of_det`](source/PaintedTower.lean#L58-L82) rules out every missed disk and obtains [accurate passing records](source/FixedDottieCheckedGrid.lean#L43-L60) for every finite square. [Cofinal coverage](source/FixedDottieCriterion.lean#L43-L60) uses the band through $7/8$, Hu's Hecke nonvanishing theorem above $7/8$, conjugation and reflection. [The tower](source/PaintedTower.lean#L84-L90) repeats the relative comparison in larger Galois fields containing the [embedded compositum](source/RelativeUpperEmbedding.lean#L43-L57), then descends to arbitrary fields. The final regularization uses AxiomMath's $31/32$ result on $\Re s\ge1$ away from $1$ and the nonzero Dedekind residue at $1$.

The [compiled dependency trace](evidence/connected.json) reaches 434,037 declarations in 5,951 modules, including `exact_cost`. It reports only `propext`, `Classical.choice` and `Quot.sound` and no hits on its list of excluded final theorems. The [module reports](evidence/lean-reports.txt) record the axiom checks and module replays separately. This is a source and dependency review of this assembly. It makes no claim of priority or independence from the imported mathematics.
